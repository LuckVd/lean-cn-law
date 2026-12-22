"""Selection checks belong to the advisory bridge, not the shared parser."""

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

from build_norm_verify import (REGISTRATIONS, ROOT, load_national_index, normalize_include_relpath,
                               registered_sources, registration_candidates, render, render_argument,
                               resolve_discovered, with_validity_snapshots, national_validity_anchors)
from legal_numeric_parse import parse_at
from norm_verify_advisory import anchor, parse_diagnostic_span


def repository_contracts():
    from generation.build_norm_verify import comparison_contracts
    return comparison_contracts(json.loads(REGISTRATIONS.read_text(encoding="utf-8")))


def parsed_article_units(body):
    from parsers import parse_single_markdown
    from generation.build_norm_verify import independently_pinned_units
    articles = parse_single_markdown("fixture", pathlib.Path("fixture.md"), "fixture.md",
                                     source_bytes=body.encode("utf-8"))
    return independently_pinned_units({}, 1, 0, parsed_articles=articles)


def excerpt_mappings(excerpts):
    from generation.build_norm_verify import text_mapping_inventory
    return text_mapping_inventory([
        dict(law="fixture", edition="v1", article=1, suffix=0, paragraph=path,
             quotation=quote, module="Fixture.A", declaration=f"Fixture.rule_{i}",
             directModel=True, registration="registered", mappedText=[dict(terms=words)])
        for i, (path, quote, words) in enumerate(excerpts)])


def article_mappings(units, terms):
    return excerpt_mappings((path, units[path], [term]) for path, term in terms.items())


# Independent legacy expectations for the migration and wrong-binding regressions.
STATE_NATURE_OWNER = "CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»"
STATE_NATURE_CHECK = "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature"
# Historical projection type names are still used when matching the reviewed baseline.
STATE_NAMESPACE = "CnLaw.Semantics.Constitution.StateInstitutions."
GENERAL_PRINCIPLE_NAMESPACE = "CnLaw.Semantics.Constitution.GeneralPrinciple."
SENTENCE_REPLACEMENTS = {
    GENERAL_PRINCIPLE_NAMESPACE + history + "History": (STATE_NATURE_CHECK + "." + reviewed,
                                            "List " + STATE_NAMESPACE + legacy)
    for history, reviewed, legacy in [
        ("stateNature", "nature", "StatePrinciple"),
        ("fundamentalSystem", "system", "StatePrinciple"),
        ("partyLeadership", "party", "StatePrinciple"),
        ("prohibitUndermine", "ban", "FundamentalSystemSubject"),
    ]
}


ETHNIC_OWNER = "CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»"
RULE_OWNER = "CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»"
RULE_CHECK = "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw"
ECONOMY_OWNER = "CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»"
ECONOMY_CHECK = "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEconomy"
COLLECTIVE_OWNER = "CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»"
COLLECTIVE_CHECK = "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCollective"
LAND_OWNER = "CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»"
LAND_CHECK = "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand"
SOVEREIGNTY_OWNER = "CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»"
_OLD_ACTION = "CnLaw.Semantics.Shared.ActionVocabulary.Action"
_MATTER = STATE_NAMESPACE + "PublicManagementMatter"
SOVEREIGNTY_REPLACEMENTS = {
    ("1", "List CnLaw.Objects.ObjectId"): "List " + STATE_NAMESPACE + "StatePrinciple",
    ("2", "List (CnLaw.Organization.OrgRef × CnLaw.Objects.ObjectId)"):
        f"List (CnLaw.Organization.OrgRef × {_OLD_ACTION})",
    ("3", f"List (CnLaw.Objects.ObjectId × {_MATTER})"):
        f"List\n  ({_OLD_ACTION} ×\n    {_MATTER})",
}


SOVEREIGNTY_CHECK = "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionSovereignty"
SOVEREIGNTY_ASPECTS = {
    SOVEREIGNTY_CHECK + "." + aspect: (GENERAL_PRINCIPLE_NAMESPACE + history + "History", paragraph, old_type)
    for aspect, history, paragraph, old_type in [
        ("holder", "popularSovereignty", "1", "List CnLaw.Objects.ObjectId"),
        ("organs", "powerOrgans", "2", "List CnLaw.Organization.OrgRef"),
        ("exercise", "powerOrgans", "2", "List (CnLaw.Organization.OrgRef × CnLaw.Objects.ObjectId)"),
        ("matters", "publicManagement", "3", f"List (CnLaw.Objects.ObjectId × {_MATTER})"),
    ]
}


ORGANIZATION_OWNER = "CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»"
ORGANIZATION_CHECK = "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization"
_RETAINED_MODEL = ORGANIZATION_CHECK + ".accountability"
ORGANIZATION_ASPECTS = {
    ORGANIZATION_CHECK + "." + aspect: (history, paragraph, "List " + old_type)
    for aspect, history, paragraph, old_type in [
        ("centralism", GENERAL_PRINCIPLE_NAMESPACE + "democraticCentralismHistory", "1", STATE_NAMESPACE + "StatePrinciple"),
        ("actors", GENERAL_PRINCIPLE_NAMESPACE + "representativeOriginHistory", "2", "CnLaw.Organization.OrgRef"),
        ("modes", GENERAL_PRINCIPLE_NAMESPACE + "representativeOriginHistory", "2", STATE_NAMESPACE + "RepresentativeOrganRelation"),
        ("classes", _RETAINED_MODEL, "3", "CnLaw.Organization.OrgType"),
        ("duties", _RETAINED_MODEL, "3", STATE_NAMESPACE + "RepresentativeOrganRelation"),
        ("division", GENERAL_PRINCIPLE_NAMESPACE + "centralLocalDivisionHistory", "4", STATE_NAMESPACE + "StatePrinciple"),
    ]
}


class NormVerifyAdvisoryTest(unittest.TestCase):
    def test_comparison_contracts_follow_the_registered_snapshot(self):
        from generation import build_norm_verify as v
        adapter = "CnLaw.Semantics.Example.Tests.Check"
        owner = "CnLaw.Semantics.Example.Scope"
        reviewer = dict(adapter=adapter, checks=["rule"], report="binding")
        source = dict(law="fixture", edition="v9", comparisons=[reviewer])
        with tempfile.TemporaryDirectory() as tmp, patch.object(v, "ROOT", pathlib.Path(tmp)):
            file = v.ROOT / "CnLaw/Semantics/Example/Tests/Check.lean"
            file.parent.mkdir(parents=True)
            file.touch()
            checks, reports = v.comparison_contracts(dict(sources=[source]))
            self.assertEqual(checks, {adapter + ".rule": ("fixture", "v9")})
            self.assertEqual(reports, {adapter: "binding"})
            for change in ({}, {"report": "guess"}, {"adapter": owner}, {"aspects": {"x": {}}}):
                with self.assertRaises(ValueError):
                    v.comparison_contracts(dict(sources=[
                        dict(source, comparisons=[reviewer, dict(reviewer, **change)])]))

    def test_discovery_scopes_adapter_imports_and_readers_to_one_request(self):
        from generation import build_norm_verify as v
        with tempfile.TemporaryDirectory() as folder, patch.object(v, "ROOT", pathlib.Path(folder)):
            folder = v.ROOT / "CnLaw/Semantics/Sample/Tests"
            folder.mkdir(parents=True)
            adapter = "CnLaw.Semantics.Sample.Tests.Compare"
            (folder / "Compare.lean").touch()
            calls = []
            def scan(modules, readers):
                calls.append((modules, readers))
                return ""

            for key in ("first", "second"):
                source = dict(law=key, edition="v1", comparisons=[dict(adapter=adapter, checks=[key])])
                with self.assertRaisesRegex(ValueError, "Missing or repeated compiled comparison"):
                    v.discover_bindings(dict(groups=[], sources=[source]), scan=scan)
            with contextlib.redirect_stdout(io.StringIO()):
                v.discover_bindings(dict(groups=[], sources=[]), scan=scan)
            self.assertEqual(calls, [((adapter,), (adapter + ".first",)),
                                     ((adapter,), (adapter + ".second",)), ((), ())])

    def test_compiled_reader_requires_exact_unique_source_and_model(self):
        from generation import build_norm_verify as v
        name = "Fixture.Tests.Reader.current"
        source = dict(module="Fixture.Article", registration="registered", law="fixture", edition="v4",
                      article=37, suffix=2, paragraph="1", quotation="unchanged")
        candidate = dict(source, directModel=True, models=["Scope.history"], mappedText=[{"kind": "ordered"}])
        row = dict(source, declaration=name, reader="Scope.history")
        reviewers = {name: ("fixture", "v4")}
        for change in ({"module": "Fixture.Other"}, {"paragraph": "2"}, {"suffix": 0},
                       {"quotation": "different"}, {"reader": "Scope.other"}, {"edition": "v3"}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                v.attach_reviews([candidate.copy()], [dict(row, **change)], reviewers=reviewers)
        with self.assertRaises(ValueError):
            v.attach_reviews([candidate.copy(), candidate.copy()], [row], reviewers=reviewers)
        with self.assertRaises(ValueError):
            v.attach_reviews([candidate.copy()], [row, row], reviewers=reviewers)
        v.attach_reviews([candidate], [row], reviewers=reviewers)
        self.assertEqual(v.reviewed_sentence(candidate), name)
        self.assertIsNone(v.reviewed_sentence(dict(candidate, paragraph="2")))

    def test_registered_sentence_checker_alone_triggers_required_discovery(self):
        from generation import build_norm_verify as v

        class DiscoveryReached(Exception):
            pass

        def discover(*args, **kwargs):
            raise DiscoveryReached

        modules = {**repository_contracts()[1], "CnLawNormVerify.Future": None}
        with patch("verification.check_semantics_conformance.changed_modules", return_value=[]), \
                patch.object(v.subprocess, "check_output") as diff, \
                patch.object(v, "baseline_projection_inventory", return_value=[]), \
                patch.object(v, "with_validity_snapshots", return_value={}), \
                patch.object(v, "registered_sources", return_value={}), \
                patch.object(v, "comparison_contracts", return_value=({}, modules)):
            for module in sorted(modules):
                with self.subTest(module=module), self.assertRaises(DiscoveryReached):
                    diff.return_value = (module.replace(".", "/") + ".lean\0").encode()
                    v.verify_required_projections({}, "base", discover=discover)
            reviewer = "CnLaw.Semantics.Fixture.Tests.Reviewer"
            registration = {"groups": [{"discover_reviewers": [reviewer], "imports": [reviewer]}]}
            diff.return_value = (reviewer.replace(".", "/") + ".lean\0").encode()
            with self.assertRaises(DiscoveryReached):
                v.verify_required_projections(registration, "base", discover=discover)
            with self.assertRaisesRegex(ValueError, "must be owned"):
                v.registered_reviewer_modules({"groups": [{"discover_reviewers": [reviewer], "imports": []}]})
            diff.return_value = b"README.md\0"
            with contextlib.redirect_stdout(io.StringIO()) as output:
                v.verify_required_projections({}, "base", discover=discover)
            self.assertIn("skipped", output.getvalue())

    def test_combined_gates_share_only_exact_imports_and_only_within_one_run(self):
        from generation import build_norm_verify as verifier

        calls = []
        def gate(registrations, base, *, discover):
            self.assertEqual(base, "base")
            for imports in (("A",), ("A",), ("B",)):
                calls.append(discover.keywords["scan"](imports))

        args = ["build_norm_verify.py", "--required-base", "base", "--require-complete-base", "base"]
        with patch.object(sys, "argv", args), \
                patch.object(verifier, "scan_compiled_bindings", side_effect=lambda modules: modules[0]) as scan, \
                patch.object(verifier, "verify_required_projections", side_effect=gate), \
                patch.object(verifier, "verify_complete_articles") as complete:
            def second_gate(registrations, base, *, discover):
                calls.append(discover.keywords["scan"](("B",)))
            complete.side_effect = second_gate
            verifier.main()
            verifier.main()
            self.assertEqual(calls, ["A", "A", "B", "B"] * 2)
            self.assertEqual(scan.call_count, 4)
            complete.side_effect = SystemExit("incomplete articles")
            with self.assertRaisesRegex(SystemExit, "incomplete articles"):
                verifier.main()
            with patch.object(sys, "argv", args[:-1] + ["different"]), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit):
                    verifier.main()

    def test_repeated_excerpt_cannot_gain_coverage_from_two_longer_quotes(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        unit = "甲机关；乙机关。"
        units = parsed_article_units("第一条 "+unit+"\n"+unit)
        for left, right, expected in (("甲", "乙", 8), ("甲机关", "乙", 10), ("甲机关", "乙机关", 12)):
            with self.subTest(left=left, right=right):
                excerpts = [("1", "甲机关；", [left]), ("1", "乙机关。", [right]),
                            ("1", "机关", ["机关"]), ("2", unit, [unit])]
                mappings = excerpt_mappings(excerpts)
                records = [dict(path=p, quote=q, verified=True) for p, q, _ in excerpts]
                result = full_article_conclusion(units, mappings, records, mappings)
                self.assertEqual((result["mapped"], result["extracted"]), (expected, expected))
                self.assertEqual(result["status"], "complete" if expected == 12 else "partial")
                self.assertEqual(result["ambiguousSourceSpans"],
                                 [dict(start=1, end=3, text="机关"), dict(start=5, end=7, text="机关")])
                row = dict(result, law="fixture", edition="v1", article=1, suffix=0, owners=["Fixture.A"])
                self.assertEqual(complete_article_errors([], [row], {"Fixture.A"}), [])

    def test_subitem_addresses_excluded_but_body_numbers_remain_material(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        for label in ("1.", "1．", "1、", "（1）"):
            for quantity in ("", "1份"):
                with self.subTest(label=label, quantity=quantity):
                    item = f"（一）公开：\n{label}核对{quantity}。"
                    units = parsed_article_units(f"第一条 甲：\n{item}\n乙：\n{item}")
                    mappings = excerpt_mappings([("1", units["1"], ["甲"]), ("2", units["2"], ["乙"]),
                                                 ("1.1", item, ["公开", "核对"]), ("2.1", item, ["公开", "核对"])])
                    records = [dict(path=p, quote=item, verified=True) for p in ("1.1", "2.1")]
                    result = full_article_conclusion(units, mappings, records, mappings[2:])
                    row = dict(result, law="fixture", edition="v1", article=1, suffix=0, owners=["Fixture.A"])
                    errors = complete_article_errors([], [row], {"Fixture.A"})
                    if quantity:
                        error, = errors
                        self.assertEqual([g["text"] for g in error["sourceGaps"]], ["1份", "1份"])
                    else:
                        self.assertEqual(errors, [])
                        self.assertEqual(result["material"], 10)

    def test_duplicate_subitem_numbers_are_not_trusted_addresses(self):
        from generation.build_norm_verify import full_article_conclusion
        units = parsed_article_units("第一条 甲：\n（一）公开：\n1.核对。\n1.报送。")
        result = full_article_conclusion(units, [], [], [])
        self.assertEqual(result["material"], 9)

    def test_repeated_numbered_items_use_structural_offsets(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        for second in ("公开", "报送"):
            units = parsed_article_units("第一条 甲：\n（一）公开。\n乙：\n（一）"+second+"。")
            mappings = article_mappings(units, {"1": "甲", "2": "乙", "1.1": "公开", "2.1": second})
            verified = [r for r in mappings if "." in r["key"][4]]
            for parent_records in (False, True):
                with self.subTest(second=second, parent_records=parent_records):
                    records = [dict(path=p.split(".")[0] if parent_records else p,
                                    quote=units[p], verified=True) for p in ("1.1", "2.1")]
                    result = full_article_conclusion(units, mappings, records, verified)
                    self.assertEqual((result["material"], result["mapped"], result["extracted"]), (6, 6, 4))
                    # The child projections do not verify the two introductions.
                    self.assertEqual(result["status"], "partial")
                    self.assertEqual(result["unmappedSourceSpans"], [])
                    self.assertEqual(result["ambiguousSourceSpans"], [])
                    self.assertFalse(result["unresolvedMappingLocation"])
                    row = dict(result, law="fixture", edition="v1", article=1, suffix=0, owners=["Fixture.A"])
                    self.assertEqual(complete_article_errors([], [row], {"Fixture.A"}), [])

    def test_item_address_exclusion_preserves_unmapped_body_numerals(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        units = parsed_article_units("第一条 甲：\n（一）公开一结果。\n乙：\n（一）公开一结果。")
        mappings = article_mappings(units, {"1": "甲", "2": "乙", "1.1": "公开", "2.1": "公开"})
        records = [dict(path=p, quote=units[p], verified=True) for p in ("1.1", "2.1")]
        result = full_article_conclusion(units, mappings, records, mappings[2:])
        gaps = [dict(start=8, end=11, text="一结果"), dict(start=21, end=24, text="一结果")]
        self.assertEqual(result["material"], 12)
        self.assertEqual(result["unmappedSourceSpans"], gaps)
        row = dict(result, law="fixture", edition="v1", article=1, suffix=0, owners=["Fixture.A"])
        error, = complete_article_errors([], [row], {"Fixture.A"})
        self.assertEqual(error["sourceGaps"], gaps)

    def test_mapping_candidates_stay_in_the_registered_paragraph(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        for first, term, possible, mapped in (
            ("机关。", "机关", [], 4),
            ("机关机关机关。", "机关机关", [dict(start=0, end=6, text="机关机关机关")], 2),
        ):
            with self.subTest(first=first):
                units = parsed_article_units("第一条 "+first+"\n通知机关。")
                mappings = article_mappings(units, {"1": term, "2": "通知"})
                records = [dict(path=p, quote=units[p], verified=False) for p in ("1", "2")]
                result = full_article_conclusion(units, mappings, records, [])
                self.assertEqual(result["mapped"], mapped)
                self.assertEqual(result["ambiguousSourceSpans"], possible)
                self.assertFalse(result["unresolvedMappingLocation"])
                row = dict(result, law="fixture", edition="v1", article=1, suffix=0, owners=["Fixture.A"])
                error, = complete_article_errors([], [row], {"Fixture.A"})
                self.assertEqual(error["sourceGaps"],
                                 [dict(start=len(first)+3, end=len(first)+5, text="机关")])
        # A model explicitly bound to path 0 can have candidates across paragraphs.
        units = parsed_article_units("第一条 机关。\n通知机关。")
        mappings = article_mappings(units, {"0": "机关", "2": "通知"})
        records = [dict(path=p, quote=units[p], verified=False) for p in ("1", "2")]
        result = full_article_conclusion(units, mappings, records, [])
        self.assertEqual(result["ambiguousSourceSpans"],
                         [dict(start=0, end=2, text="机关"), dict(start=6, end=8, text="机关")])
        row = dict(result, law="fixture", edition="v1", article=1, suffix=0, owners=["Fixture.A"])
        self.assertEqual(complete_article_errors([], [row], {"Fixture.A"}), [])

    def test_multiline_repeated_items_keep_original_coordinates(self):
        from generation.build_norm_verify import full_article_conclusion
        items = "（一）公开。\n1. 核对。\n（二）报送。"
        units = parsed_article_units("第一条 甲：\n"+items+"\n乙：\n"+items)
        terms = {"1": "甲", "2": "乙"}
        terms.update((p, units[p][3:]) for p in ("1.1", "1.2", "2.1", "2.2"))
        mappings = article_mappings(units, terms)
        verified = [r for r in mappings if "." in r["key"][4]]
        for joined in (False, True):
            with self.subTest(joined=joined):
                records = [dict(path=p, quote=units[p].replace("\n", "") if joined else units[p],
                                verified=True) for p in ("1.1", "1.2", "2.1", "2.2")]
                result = full_article_conclusion(units, mappings, records, verified)
                self.assertEqual((result["material"], result["mapped"], result["extracted"]), (14, 14, 12))
                self.assertEqual(result["status"], "partial")
                self.assertEqual(result["unmappedSourceSpans"], [])
                self.assertEqual(result["ambiguousSourceSpans"], [])

    def test_structural_offsets_follow_numeric_paragraph_order(self):
        from generation.build_norm_verify import full_article_conclusion
        units = parsed_article_units("第一条 "+"\n".join(f"款{i}。" for i in range(1, 13)))
        mappings = article_mappings(units, {str(i): units[str(i)] for i in range(1, 13)})
        records = [dict(path=str(i), quote=units[str(i)], verified=True) for i in range(1, 13)]
        result = full_article_conclusion(units, mappings, records, mappings)
        self.assertEqual(result["status"], "complete")
        self.assertEqual((result["material"], result["mapped"], result["extracted"]), (27, 27, 27))
        reordered = dict(reversed(list(units.items())))
        self.assertEqual(full_article_conclusion(reordered, mappings, records, mappings), result)

    def test_incomplete_paragraph_structure_never_credits_coverage(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        units = parsed_article_units("第一条 甲甲。\n甲甲。\n应当公开结果。")
        mappings = article_mappings(units, {p: units[p] for p in ("1", "2", "3")})
        records = [dict(path=p, quote=units[p], verified=True) for p in ("1", "2", "3")]
        variants = [
            {p: text for p, text in units.items() if p != "2"},
            dict(units, **{"1": "甲"}),
            dict(units, **{"4": "并不存在。"}),
        ]
        for broken in variants:
            with self.subTest(units=broken):
                result = full_article_conclusion(broken, mappings, records, mappings)
                self.assertEqual((result["mapped"], result["extracted"]), (0, 0))
                self.assertEqual(result["status"], "partial")
                self.assertTrue(result["unresolvedMappingLocation"])
                self.assertEqual(result["ambiguousSourceSpans"], [])
                row = dict(result, law="fixture", edition="v1", article=1, suffix=0, owners=["Fixture.A"])
                self.assertEqual(complete_article_errors([], [row], {"Fixture.A"}), [])
                error, = complete_article_errors([dict(row, status="complete")], [row], {"Fixture.A"})
                self.assertEqual(error["reason"], "confirmed coverage regressed")

    def test_untrusted_child_addresses_never_strip_or_credit_text(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        units = parsed_article_units("第一条 甲：\n（一）公开。")
        quote = units["1.1"]
        missing_parent = {p: text for p, text in units.items() if p != "1"}
        missing_child = {p: text for p, text in units.items() if p != "1.1"}
        duplicate = parsed_article_units("第一条 甲：\n（一）公开。\n（一）报送。")
        duplicate_text = parsed_article_units("第一条 甲：\n（一）公开。\n（一）公开。")
        first_line = parsed_article_units("第一条 （一）公开。")
        self.assertNotIn("1.1", first_line)
        first_line["1.1"] = first_line["1"]
        cases = [
            (missing_parent, "1.1", quote, 4),
            (missing_child, "1.1", quote, 4),
            (dict(units, **{"1.1": quote[:4]}), "1.1", quote[:4], 4),
            (dict(missing_child, **{"1.2": quote}), "1.2", quote, 4),
            (duplicate, "1.1", duplicate["1.1"], 7),
            (duplicate_text, "1.1", duplicate_text["1.1"], 7),
            (first_line, "1.1", first_line["1.1"], 3),
        ]
        for broken, path, child, material in cases:
            with self.subTest(units=broken, path=path):
                mappings = article_mappings({path: child}, {path: child})
                records = [dict(path="1", quote=child, verified=True)]
                result = full_article_conclusion(broken, mappings, records, mappings)
                self.assertEqual((result["material"], result["mapped"], result["extracted"]), (material, 0, 0))
                self.assertEqual(result["status"], "partial")
                self.assertTrue(result["unresolvedMappingLocation"])
                row = dict(result, law="fixture", edition="v1", article=1, suffix=0, owners=["Fixture.A"])
                self.assertEqual(complete_article_errors([], [row], {"Fixture.A"}), [])

    def test_repeated_excerpt_does_not_hide_gap_in_another_paragraph(self):
        from generation.build_norm_verify import (
            complete_article_errors, full_article_conclusion, text_mapping_inventory,
        )
        units = {"1": "机关决定，机关执行。", "2": "应当公开结果。"}
        units["0"] = units["1"] + "\n" + units["2"]
        records = [dict(path=i, quote=units[i], verified=False) for i in ("1", "2")]

        def binding(path, quotation, term):
            return dict(law="fixture", edition="v1", article=1, suffix=0,
                        paragraph=path, quotation=quotation, module="Fixture.A",
                        declaration=term, directModel=True, registration="registered",
                        mappedText=[dict(terms=[term])])

        bindings = [binding("1", units["1"], units["1"]), binding("2", units["2"], "应当")]
        for repeated in (False, True):
            with self.subTest(repeated=repeated):
                extra = [binding("1", "机关", "机关")] if repeated else []
                mappings = text_mapping_inventory(bindings + extra)
                verdict = full_article_conclusion(units, mappings, records, [])
                row = dict(verdict, law="fixture", edition="v1", article=1, suffix=0,
                           owners=["Fixture.A"])
                errors = complete_article_errors([], [row], {"Fixture.A"})
                self.assertEqual(len(errors), 1)
                self.assertEqual(errors[0]["reason"], "definite source mapping gap")
                gap = dict(start=13, end=17, text="公开结果")
                self.assertEqual(errors[0]["sourceGaps"], [gap])
                self.assertEqual(verdict["unmappedSourceSpans"], [gap])
                self.assertEqual((verdict["mapped"], verdict["extracted"]), (10, 0))
                self.assertFalse(verdict["unresolvedMappingLocation"])
                self.assertEqual(verdict["ambiguousSourceSpans"],
                    [dict(start=0, end=2, text="机关"), dict(start=5, end=7, text="机关")]
                    if repeated else [])

    def test_repeated_mapping_candidates_are_local_and_never_credited(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        cases = [
            ("甲甲甲。", "甲甲", [[0, 2]], [],
             [dict(start=0, end=3, text="甲甲甲")], []),
            ("甲乙甲乙丙。", "甲乙", [[0, 1]], [],
             [dict(start=0, end=1, text="甲"), dict(start=2, end=3, text="甲")],
             [dict(start=1, end=2, text="乙"), dict(start=3, end=5, text="乙丙")]),
            # Both the quotation and the ambiguous term overlap themselves.
            ("甲甲甲甲。", "甲甲甲", [], [dict(term="甲甲", starts=[0, 1])],
             [dict(start=0, end=4, text="甲甲甲甲")], []),
        ]
        for quote, excerpt, spans, ambiguous, possible, gaps in cases:
            for verified in (False, True):
                with self.subTest(quote=quote, verified=verified):
                    mapping = dict(key=["fixture", "v1", 1, 0, "1", excerpt],
                                   spans=spans, ambiguous=ambiguous)
                    result = full_article_conclusion({"0": quote, "1": quote}, [mapping],
                        [dict(path="1", quote=quote, verified=verified)], [mapping])
                    self.assertEqual(result["status"], "partial")
                    self.assertEqual((result["mapped"], result["extracted"]), (0, 0))
                    self.assertEqual(result["unmappedSourceSpans"],
                                     [dict(start=0, end=len(quote)-1, text=quote[:-1])])
                    self.assertEqual(result["ambiguousSourceSpans"], possible)
                    self.assertFalse(result["unresolvedMappingLocation"])
                    self.assertEqual(result["definiteOmissions"], [])
                    row = dict(result, law="fixture", edition="v1", article=1, suffix=0,
                               owners=["Fixture.A"])
                    errors = complete_article_errors([], [row], {"Fixture.A"})
                    if gaps:
                        self.assertEqual(len(errors), 1)
                        self.assertEqual(errors[0]["reason"], "definite source mapping gap")
                        self.assertEqual(errors[0]["sourceGaps"], gaps)
                    else:
                        self.assertEqual(errors, [])

    def test_repeated_units_do_not_hide_another_unit_gap(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        units = parsed_article_units("第一条 甲甲。\n甲甲。\n应当公开结果。")
        for second_mapped in (False, True):
            with self.subTest(second_mapped=second_mapped):
                terms = {"1": "甲甲", "3": "应当"}
                if second_mapped:
                    terms["2"] = "甲甲"
                mappings = article_mappings(units, terms)
                records = [dict(path=p, quote=units[p], verified=False) for p in ("1", "2", "3")]
                result = full_article_conclusion(units, mappings, records, [])
                self.assertEqual((result["mapped"], result["extracted"]), (6 if second_mapped else 4, 0))
                self.assertEqual(result["ambiguousSourceSpans"], [])
                self.assertFalse(result["unresolvedMappingLocation"])
                row = dict(result, law="fixture", edition="v1", article=1, suffix=0,
                           owners=["Fixture.A"])
                error, = complete_article_errors([], [row], {"Fixture.A"})
                if second_mapped:
                    self.assertEqual(error["sourceGaps"], [dict(start=10, end=14, text="公开结果")])
                else:
                    self.assertEqual(error["reason"], "definite omission")
                    self.assertEqual([o["path"] for o in error["omissions"]], ["2"])

    def test_unlocatable_mapping_stays_conservative_with_bounded_candidates(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        units = parsed_article_units("第一条 甲甲甲。\n乙。")
        bounded = dict(key=["fixture", "v1", 1, 0, "1", "甲甲"], spans=[[0, 2]])
        records = [dict(path=path, quote=units[path], verified=False) for path in ("1", "2")]
        for path, quote in (("missing", "乙。"), ("1", "丙。")):
            for ambiguous_only in (False, True):
                with self.subTest(path=path, ambiguous_only=ambiguous_only):
                    unknown = dict(key=["fixture", "v1", 1, 0, path, quote],
                        spans=[] if ambiguous_only else [[0, len(quote)]],
                        ambiguous=[dict(term=quote, starts=[0])] if ambiguous_only else [])
                    result = full_article_conclusion(units, [bounded, unknown], records, [])
                    self.assertTrue(result["unresolvedMappingLocation"])
                    self.assertEqual(result["ambiguousSourceSpans"],
                                     [dict(start=0, end=3, text="甲甲甲")])
                    self.assertEqual((result["mapped"], result["extracted"]), (0, 0))
                    self.assertEqual(result["definiteOmissions"], [])
                    row = dict(result, law="fixture", edition="v1", article=1, suffix=0,
                               owners=["Fixture.A"])
                    self.assertEqual(complete_article_errors([], [row], {"Fixture.A"}), [])
                    error, = complete_article_errors([dict(row, status="complete")], [row], {"Fixture.A"})
                    self.assertEqual(error["reason"], "confirmed coverage regressed")

    def test_repeated_excerpt_does_not_hide_wholly_unmapped_record(self):
        from generation.build_norm_verify import complete_article_errors, full_article_conclusion
        units = {"0": "甲甲甲。\n乙。", "1": "甲甲甲。", "2": "乙。"}
        mappings = [dict(key=["fixture", "v1", 1, 0, "1", "甲甲"], spans=[[0, 2]])]
        records = [dict(path=path, quote=units[path], verified=False) for path in ("1", "2")]
        result = full_article_conclusion(units, mappings, records, [])
        omission = dict(path="2", quote="乙。", reason="whole actual record lacks mapped material")
        self.assertEqual(result["definiteOmissions"], [omission])
        row = dict(result, law="fixture", edition="v1", article=1, suffix=0, owners=["Fixture.A"])
        error, = complete_article_errors([], [row], {"Fixture.A"})
        self.assertEqual(error["reason"], "definite omission")
        self.assertEqual(error["omissions"], [omission])

    def test_mapped_text_coverage_uses_unique_offsets_and_union(self):
        from generation.build_norm_verify import mapped_text_coverage, missing_text_mapping_spans
        quote = "甲及乙；乙。"
        coverage = mapped_text_coverage(quote, ["甲","及乙","乙","未出现"])
        self.assertEqual(coverage["covered"], 4)
        self.assertEqual(coverage["total"], len(quote))
        self.assertEqual(coverage["spans"], [[0, 3],[4,5]])
        self.assertEqual(coverage["ambiguous"], [])
        self.assertEqual(coverage["outsidePrimaryQuote"], ["未出现"])
        self.assertEqual(coverage["gaps"], [{"start":3,"end":4,"text":"；"},{"start":5,"end":6,"text":"。"}])
        old = {"owners":["Fixture.A"],"key":["fixture","v1",1,0,"1",quote],"spans":[[0,3]]}
        new = dict(old,spans=[[0,1]])
        self.assertEqual(len(missing_text_mapping_spans([old],[new],{"Fixture.A"})[0]["lost"]),2)
        self.assertEqual(missing_text_mapping_spans([old],[dict(old,spans=[[0,5]])],{"Fixture.A"}),[])
        self.assertEqual(missing_text_mapping_spans([old],[new],{"Fixture.Other"}),[])

    def test_clause_coverage_flags_omitted_sentence_but_not_connector_alone(self):
        from generation.build_norm_verify import (mapped_text_coverage, clause_mapping_coverage,
                                                    newly_unmapped_clauses)
        quote = "甲决定事项；乙负责监督。丙可以申请。"
        def row(terms):
            coverage = mapped_text_coverage(quote,terms)
            return {"key":["fixture","v1",1,0,"1",quote],"owners":["Fixture.A"],
                    **coverage,**clause_mapping_coverage(quote,coverage)}
        complete = row(["甲决定事项","乙负责监督","丙可以申请"])
        partial = row(["甲决定事项"])
        self.assertEqual([r["text"] for r in partial["unmappedClauses"]],["乙负责监督","丙可以申请"])
        self.assertEqual(len(newly_unmapped_clauses([complete],[partial],{"Fixture.A"})),2)
        self.assertEqual(newly_unmapped_clauses([partial],[partial],{"Fixture.A"}),[])
        self.assertEqual(newly_unmapped_clauses([complete],[partial],{"Fixture.B"}),[])
        quote2 = "甲或者乙，但丙除外。"
        c = mapped_text_coverage(quote2,["甲","乙"])
        report = clause_mapping_coverage(quote2,c)
        self.assertEqual(report["unmappedClauses"],[])
        self.assertTrue(any(r["text"]=="丙" and not r["mapped"] for r in report["subclauses"]))
        self.assertTrue(any("除外" in r["text"] for r in c["gaps"]))

    def test_ordered_review_preserves_offsets_without_crediting_raw_tokens(self):
        from generation.build_norm_verify import text_mapping_inventory, missing_text_mapping_spans
        anchor = ("fixture","v1",1,0,"1")
        def sentence(pieces):
            return dict(zip(("law","edition","article","suffix","paragraph"),anchor),
                        directModel=True, registration="registered", module="Owner", declaration="rule",
                        quotation="".join(t for t,_ in pieces),
                        mappedText=[{"kind":"ordered","terms":[],"pieces":pieces}])
        a = sentence([["甲",True],["甲",False],["。",False]])
        b = sentence([["乙",True],["。",False]])
        parent = "甲甲。乙。"
        def inventory(*rows):
            return text_mapping_inventory(rows, paragraphs={anchor:parent})
        def full(rows):
            return next(r for r in rows if r["key"][-1] == parent)
        old = inventory(a,b)
        from generation.build_norm_verify import resolve_discovered
        realized = dict(b, kind="realized_positions", directModel=False)
        self.assertEqual(inventory(a, realized), old)
        self.assertEqual(resolve_discovered([realized], {}, {"groups": []}), {})
        self.assertEqual(full(old)["spans"], [[0,1],[3,4]])
        self.assertEqual(full(old)["directCoverage"]["spans"], [])
        from generation.build_norm_verify import full_article_conclusion
        report = full_article_conclusion({"0":"乙。","1":"乙。"},text_mapping_inventory([b]),
                                          [{"path":"1","quote":"乙。","verified":False}],[])
        self.assertEqual((report["mapped"],report["extracted"],report["status"]), (1,0,"partial"))
        for other in (dict(b,edition="v2"),dict(b,paragraph="2"),sentence([["乙",False],["。",False]])):
            lost = missing_text_mapping_spans([full(old)], inventory(a,other), {"Owner"})
            self.assertEqual(lost[0]["lost"], [{"offset":3,"char":"乙"}])
        for quote in ("错。","乙。多"):
            with self.assertRaises(ValueError):
                inventory(dict(b,quotation=quote))
        repeat = text_mapping_inventory([b], paragraphs={anchor:"乙。乙。"})
        self.assertEqual(next(r for r in repeat if r["key"][-1]=="乙。乙。")["spans"],[])

    def test_ordered_coverage_projects_only_bound_offsets_to_same_version_numbered_items(self):
        from generation.build_norm_verify import text_mapping_inventory
        anchor = ("fixture", "v1", 62, 0, "1")
        first = "（一）选举甲；"
        second = "（二）罢免乙。"
        pieces = [["引导句：（一）", False], ["选举", True], ["甲；" + second, False]]
        quote = "".join(text for text, _ in pieces)
        binding = {"kind": "realized_positions", "registration": "registered",
                   "law": "fixture", "edition": "v1", "article": 62, "suffix": 0,
                   "paragraph": "1", "quotation": quote, "module": "Fixture", "declaration": "Fixture.rule",
                   "mappedText": [{"kind": "ordered", "terms": [], "pieces": pieces}]}
        pinned = "引导句：\n" + first + "\n" + second
        items = {anchor: {"1.1": first, "1.2": second}}

        def item_rows(candidate, paragraph=pinned):
            return {row["key"][4]: row for row in text_mapping_inventory(
                [candidate], paragraphs={anchor: paragraph}, numbered_items=items
            ) if row["key"][4] != "1"}

        rows = item_rows(binding)
        self.assertEqual(set(rows), {"1.1"})
        self.assertEqual(rows["1.1"]["key"][-1], first)
        self.assertEqual(rows["1.1"]["spans"], [[3, 5]])
        inventory = text_mapping_inventory([binding], paragraphs={anchor: pinned}, numbered_items=items)
        parent = next(row for row in inventory if row["key"][-1] == pinned)
        start = pinned.index("选举")
        self.assertEqual(parent["directCoverage"]["spans"], [[start, start + 2]])
        self.assertEqual(item_rows(dict(binding, edition="v2")), {})
        self.assertEqual(item_rows(binding, pinned.replace("罢免", "征召")), {})
        duplicate = quote + first
        duplicate_binding = dict(binding, quotation=duplicate,
            mappedText=[{"kind": "ordered", "terms": [], "pieces": pieces + [[first, False]]}])
        self.assertEqual(item_rows(duplicate_binding, duplicate), {})

    def test_nested_excerpt_coverage_requires_unique_same_anchor_and_preserves_regression(self):
        from generation.build_norm_verify import (text_mapping_inventory,
                                                   missing_text_mapping_spans, newly_unmapped_clauses)
        def binding(quote, words, edition="v1", module="Fixture.A"):
            return {"directModel":True,"registration":"registered","law":"fixture",
                    "edition":edition,"article":1,"suffix":0,"paragraph":"1",
                    "quotation":quote,"module":module,"declaration":module+".rule",
                    "mappedText":[{"terms":words}]}
        full = binding("甲决定；乙监督。",["甲决定"])
        sub = binding("乙监督。",["乙监督"],module="Fixture.B")
        row = lambda rows: next(r for r in rows if r["key"][-1] == full["quotation"])
        partial = text_mapping_inventory([full])
        complete = text_mapping_inventory([full,sub])
        self.assertEqual(row(complete)["unmappedClauses"],[])
        self.assertEqual(row(complete)["owners"],["Fixture.A","Fixture.B"])
        self.assertEqual(len(row(partial)["unmappedClauses"]),1)
        self.assertEqual(len(newly_unmapped_clauses(complete,partial,{"Fixture.A"})),1)
        self.assertTrue(missing_text_mapping_spans(complete,partial,{"Fixture.B"}))
        wrong_edition = dict(sub,edition="v2")
        self.assertEqual(row(text_mapping_inventory([full,wrong_edition]))["unmappedClauses"],
                         row(partial)["unmappedClauses"])
        repeated = binding("甲决定；乙监督。乙监督。",["甲决定"])
        repeated_row = next(r for r in text_mapping_inventory([repeated,sub])
                            if r["key"][-1] == repeated["quotation"])
        self.assertEqual(len(repeated_row["unmappedClauses"]),2)

    def test_text_gap_has_review_target_and_exact_quotation_offsets(self):
        from generation.build_norm_verify import report_text_mappings
        binding = {"directModel":True,"registration":"registered","law":"fixture","edition":"v1",
                   "article":1,"suffix":0,"paragraph":"1","quotation":"甲决定；乙监督。",
                   "module":"Fixture.A","declaration":"Fixture.rule",
                   "mappedText":[{"terms":["甲决定"]}]}
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            report_text_mappings([binding],{"Fixture.A"},"revision-a")
        data = json.loads(next(l.removeprefix("TEXT REVIEW ") for l in output.getvalue().splitlines()
                               if l.startswith("TEXT REVIEW ")))
        self.assertEqual(data["reviewTarget"]["revision"],"revision-a")
        self.assertEqual(data["reviewTarget"]["provision"]["article"]["base"],1)
        self.assertIn("verificationFinding", data["reviewTarget"]["subject"])
        gap = data["unmappedClauses"][0]
        self.assertEqual(data["quotation"][gap["start"]:gap["end"]],"乙监督")
        self.assertEqual(data["models"],["Fixture.rule"])

    def test_numbered_intro_requires_exact_verified_heading_and_every_child_record(self):
        from generation.build_norm_verify import full_article_conclusion
        intro = "甲有下列职权："
        one, two = "（一）决定事项；", "（二）监督事项。"
        whole = "\n".join([intro,one,two])
        units = {"0":whole,"1":whole,"1.1":one,"1.2":two}
        def mapping(path,quote,start=0):
            return {"key":["fixture","v1",1,0,path,quote],"spans":[[start,len(quote)]]}
        parent, first, second = mapping("1",intro),mapping("1.1",one,3),mapping("1.2",two,3)
        mappings = [parent,first,second]
        records = [{"path":"1","quote":one,"verified":True},{"path":"1","quote":two,"verified":True}]
        self.assertEqual(full_article_conclusion(units,mappings,records,mappings)["status"],"partial")
        self.assertEqual(full_article_conclusion(units,mappings,records,mappings,[parent])["status"],"complete")
        missing = [records[0],dict(records[1],verified=False)]
        self.assertEqual(full_article_conclusion(units,mappings,missing,mappings,[parent])["status"],"partial")
        self.assertEqual(full_article_conclusion(units,mappings,records,mappings,[mapping("1","决定事项；")])["status"],"partial")
        # Numerals inside an actual normative phrase remain material.
        altered = whole.replace("决定事项","决定一事项")
        wrong = dict(units,**{"0":altered,"1":altered,"1.1":one.replace("决定事项","决定一事项")})
        self.assertEqual(full_article_conclusion(wrong,mappings,records,mappings,[parent])["status"],"partial")

    def test_full_article_conclusion_requires_independent_full_source_and_verified_records(self):
        from generation.build_norm_verify import full_article_conclusion
        units = {"0":"甲或乙。\n丙。","1":"甲或乙。","2":"丙。"}
        def mapping(path,quote,spans):
            return {"key":["fixture","v1",1,0,path,quote],"spans":spans}
        mappings = [mapping("1","甲或乙。",[[0,3]]),mapping("2","丙。",[[0,1]])]
        records = [{"path":"1","quote":"甲或乙。","verified":True},{"path":"2","quote":"丙。","verified":True}]
        self.assertEqual(full_article_conclusion(units,mappings,records,mappings)["status"],"complete")
        self.assertEqual(full_article_conclusion({},mappings,records,mappings)["status"],"sourceUnavailable")
        self.assertEqual(full_article_conclusion(units,mappings,records[:1],mappings)["status"],"partial")
        self.assertEqual(full_article_conclusion(units,mappings,[dict(records[0],verified=False),records[1]],mappings)["status"],"partial")
        missing_connective = [mapping("1","甲或乙。",[[0,1],[2,3]]),mappings[1]]
        self.assertEqual(full_article_conclusion(units,missing_connective,records,mappings)["status"],"partial")
        wrong_path = [mapping("2","甲或乙。",[[0,3]]),mappings[1]]
        self.assertEqual(full_article_conclusion(units,wrong_path,records,mappings)["status"],"partial")
        self.assertEqual(full_article_conclusion(units,[],[],[])["status"],"partial")
        # A verified record's quotation cannot lend credit to an independently
        # modeled but structurally unchecked phrase.
        self.assertEqual(full_article_conclusion(units,mappings,records,mappings[:1])["status"],"partial")


    def test_ordered_terms_are_reviewed_by_offset_without_granting_coverage(self):
        from generation.build_norm_verify import text_mapping_inventory, full_article_conclusion
        quote = "甲保障乙保障丙保障。"
        pairs = [["甲", True], ["保障", True], ["乙", True], ["保障", False],
                 ["丙", True], ["保障", True], ["。", False]]
        model = dict(law="fixture", edition="v1", article=7, suffix=0, paragraph="1", quotation=quote,
                     registration="registered", module="A", declaration="tree", kind="realized_positions",
                     mappedText=[dict(kind="ordered", terms=[], pieces=pairs)])
        mappings = text_mapping_inventory([model, model], include_terms=True)
        def result(text):
            record = dict(path="1", quote=quote, verified=False, structured=dict(who="甲", what=text))
            return full_article_conclusion({"0":quote,"1":quote}, mappings, [record], [])
        present, missing = result("保障乙丙"), result("乙丙")
        self.assertFalse(present["normExtractionReview"])
        self.assertEqual([(r["sourceTerm"], r["start"]) for r in missing["normExtractionReview"]],
                         [("保障", 1), ("保障", 7)])
        for row in (present, missing):
            self.assertEqual((row["mapped"], row["extracted"], row["status"]), (7, 0, "partial"))

    def test_extraction_review_distinguishes_structured_omission_from_projection_gap(self):
        from generation.build_norm_verify import full_article_conclusion
        quote = "甲应当办理事项，依法核查条件。"
        term = "依法核查条件"
        start = quote.index(term)
        units = {"0": quote, "1": quote}
        key = ["fixture", "v1", 1, 0, "1", quote]
        mappings = [{"key": key, "spans": [[0, len(quote)]], "mappedTerms": [term]}]
        verified = [{"key": key, "spans": [[0, start]]}]
        structured = {"kind": "duty", "who": "甲", "what": "办理事项", "cond": [],
                      "exc": [], "when": "", "amt": "", "scope": "", "refs": []}
        record = {"path": "1", "quote": quote, "verified": True, "structured": structured}
        result = full_article_conclusion(units, mappings, [record], verified)
        self.assertEqual(result["status"], "partial")
        self.assertEqual(result["definiteOmissions"], [])
        finding, = result["normExtractionReview"]
        self.assertEqual(finding["category"], "normExtractionOmissionCandidate")
        self.assertEqual(finding["sourceTerm"], term)
        self.assertEqual(finding["status"], "requiresIndependentReview")
        self.assertEqual(finding["structuredFields"], structured)
        from generation.build_norm_verify import complete_article_errors
        article = dict(result, law="fixture", edition="v1", article=1, suffix=0, owners=["Fixture"])
        self.assertEqual(complete_article_errors([], [article], {"Fixture"}), [])
        self.assertNotEqual(complete_article_errors([dict(article,status="complete")], [article], {"Fixture"}), [])
        present = dict(record, structured=dict(structured, cond=[term]))
        result = full_article_conclusion(units, mappings, [present], verified)
        self.assertEqual(result["normExtractionReview"], [])
        self.assertEqual(result["mappedTermsPresentButUnchecked"], 1)
        paraphrase = dict(record, structured=dict(structured, cond=["遵循法定条件审查"]))
        result = full_article_conclusion(units, mappings, [paraphrase], verified)
        self.assertEqual(result["normExtractionReview"][0]["status"], "requiresIndependentReview")
        # Do not classify unmodeled text, absent structured records, wrong
        # locations or duplicate records as a particular extraction omission.
        for rs, ms in (([record], []), ([dict(record, structured=None)], mappings),
                       ([dict(record, path="2")], mappings), ([record, record], mappings)):
            self.assertEqual(full_article_conclusion(units, ms, rs, verified)["normExtractionReview"], [])

    def test_article_summary_never_counts_partial_old_or_duplicate_rows(self):
        from generation.build_norm_verify import summarize_article_conclusions
        catalog = [{"law_id":"fixture","sha256":"new","module":"Fixture.S"}]
        ok = {"law":"fixture","edition":"current","article":1,"suffix":0,"status":"complete",
              "snapshotSha256":"new","currentSnapshot":True}
        with patch("semantic_coverage._live_articles",return_value={"1","2","body"}):
            result = summarize_article_conclusions([ok,ok,dict(ok,article=2,status="partial"),
                dict(ok,article=2,snapshotSha256="old"),dict(ok,article=2,currentSnapshot=False)],catalog)
        self.assertEqual(result,{"covered":1,"total":2,"observedConclusions":5})

    def test_complete_official_article_excludes_next_section_heading(self):
        from generation.build_norm_verify import independently_pinned_units
        registrations = json.loads(REGISTRATIONS.read_text(encoding="utf-8"))
        source = next(s for s in registered_sources(registrations).values()
                      if s["law"] == "cn_01_001" and s.get("complete_text"))
        # The raw official file has the next printed heading immediately after art. 94.
        units = independently_pinned_units(source,94,0)
        self.assertEqual(set(units),{"0","1"})
        self.assertTrue(units["0"].endswith("负责。"))
        self.assertNotIn("第五节",units["0"])

    def test_complete_article_gate_blocks_partial_readable_and_confirmed_regression(self):
        from generation.build_norm_verify import complete_article_errors
        row = {"law":"fixture","edition":"v1","article":1,"suffix":0,"owners":["Fixture.A"],
               "status":"complete","material":10,"mapped":10,"extracted":10,"readableRecords":True}
        self.assertEqual(complete_article_errors([row],[row],{"Fixture.A"}),[])
        partial = dict(row,status="partial",mapped=9)
        self.assertEqual(complete_article_errors([], [partial], {"Fixture.A"}),[])
        definite = dict(partial,definiteOmissions=[{"path":"1","quote":"unmapped"}])
        self.assertEqual(complete_article_errors([], [definite], {"Fixture.A"})[0]["reason"],"definite omission")
        unknown = dict(row,status="sourceUnavailable",readableRecords=False)
        self.assertEqual(complete_article_errors([], [unknown], {"Fixture.A"}),[])
        self.assertEqual(complete_article_errors([row],[unknown],{"Fixture.A"})[0]["reason"],"confirmed coverage regressed")
        self.assertEqual(complete_article_errors([row],[],{"Fixture.A"})[0]["reason"],"confirmed coverage regressed")
        self.assertEqual(complete_article_errors([row],[],{"Fixture.B"}),[])
        # An infrastructure-only recheck must preserve completed articles,
        # not newly require an untouched old partial article.
        self.assertEqual(complete_article_errors([], [definite], {"Fixture.A"},set()),[])
        self.assertEqual(complete_article_errors([row], [partial], {"Fixture.A"},set())[0]["reason"],
                         "confirmed coverage regressed")

    def test_verified_printed_line_join_retains_exact_original_coordinates(self):
        from generation.build_norm_verify import full_article_conclusion
        quote = "甲，\n乙。"
        key = ["fixture","v1",1,0,"1",quote]
        mapping = dict(key=key,spans=[[0,len(quote)]],ambiguous=[])
        record = dict(path="1",quote="甲，乙。",verified=True)
        result = full_article_conclusion({"0":quote,"1":quote},[mapping],[record],[mapping])
        self.assertEqual(result["status"],"complete")
        self.assertEqual(result["extracted"],2)
        for other in [dict(record,verified=False),dict(record,quote="甲乙。")]:
            self.assertNotEqual(full_article_conclusion({"0":quote,"1":quote},[mapping],[other],[mapping])["status"],"complete")
        spaced = "甲， 乙。"
        mapping = dict(mapping,key=[*key[:-1],spaced])
        self.assertNotEqual(full_article_conclusion({"0":spaced,"1":spaced},[mapping],[record],[mapping])["status"],"complete")

    def test_incremental_source_gap_blocks_but_norm_defect_does_not_fake_coverage(self):
        from generation.build_norm_verify import complete_article_errors
        row = dict(law="fixture",edition="v1",article=1,suffix=0,owners=["Fixture.A"],
                   status="partial",material=10,mapped=7,extracted=7,readableRecords=True,
                   unmappedSourceSpans=[dict(start=7,end=10,text="necessary")],
                   ambiguousSourceSpans=[],unresolvedMappingLocation=False)
        self.assertEqual(complete_article_errors([], [row], {"Fixture.A"})[0]["reason"],
                         "definite source mapping gap")
        # An actual extraction omission does not excuse missing model mapping.
        self.assertTrue(complete_article_errors([], [dict(row,normExtractionReview=[{"status":"requiresIndependentReview"}])],{"Fixture.A"}))
        # All source words are mapped, but an extraction defect prevents
        # corroboration: report partial without pretending it is a model gap.
        defect = dict(row,mapped=10,unmappedSourceSpans=[])
        self.assertEqual(complete_article_errors([], [defect], {"Fixture.A"}),[])
        ambiguous = dict(row,ambiguousSourceSpans=[dict(start=7,end=10,text="necessary")])
        self.assertEqual(complete_article_errors([], [ambiguous], {"Fixture.A"}),[])
        partly_clear = dict(row,ambiguousSourceSpans=[dict(start=7,end=8,text="n")])
        self.assertEqual(complete_article_errors([], [partly_clear], {"Fixture.A"})[0]["sourceGaps"],
                         [dict(start=8,end=10,text="ec")])
        self.assertEqual(complete_article_errors([], [row], {"Fixture.A"}, set()),[])

    def test_article_gap_distinguishes_definite_omission_from_ambiguous_repeat(self):
        from generation.build_norm_verify import full_article_conclusion
        def mapping(quote,spans,ambiguous=()):
            return {"key":["fixture","v1",1,0,"1",quote],"spans":spans,
                    "ambiguous":list(ambiguous)}
        quote = "甲；乙。"
        result = full_article_conclusion({"0":quote,"1":quote},
            [mapping(quote,[[0,1]])],
            [{"path":"1","quote":"甲；","verified":True},{"path":"1","quote":"乙。","verified":False}],[])
        self.assertEqual([r["quote"] for r in result["definiteOmissions"]],["乙。"])
        quote = "甲；甲。"
        ambiguous = full_article_conclusion({"0":quote,"1":quote},
            [mapping(quote,[],[{"term":"甲","starts":[0,2]}])],
            [{"path":"1","quote":"甲；","verified":False},{"path":"1","quote":"甲。","verified":False}],[])
        self.assertEqual(ambiguous["status"],"partial")
        self.assertEqual(ambiguous["definiteOmissions"],[])
        self.assertEqual(len(ambiguous["ambiguousSourceSpans"]),2)

    def test_nested_role_terms_disambiguate_without_crediting_repeated_independent_sites(self):
        from generation.build_norm_verify import mapped_text_coverage
        one = mapped_text_coverage("主任、副主任",["主任","副主任"])
        self.assertEqual(one["spans"],[[0,2],[3,6]])
        self.assertEqual(one["ambiguous"],[])
        repeated = mapped_text_coverage("主任、副主任、主任",["主任","副主任"])
        self.assertEqual(repeated["spans"],[[3,6]])
        self.assertEqual(repeated["ambiguous"],[{"term":"主任","starts":[0,7]}])
        # Longer term must be registered; don't infer it from the printed word.
        self.assertTrue(mapped_text_coverage("主任、副主任",["主任"])["ambiguous"])

    def test_projection_inventory_detects_removal_without_hardcoded_law(self):
        from generation.build_norm_verify import missing_projection_inventory
        a = {"owner":"Fixture.A", "key":["fixture","v1",1,0,"1","text","T","enumeration"]}
        b = dict(a, owner="Fixture.B")
        renamed = dict(a, owner="Fixture.Renamed")
        self.assertEqual(missing_projection_inventory([a], [renamed], {"Fixture.A"}), [])
        self.assertEqual(len(missing_projection_inventory([a,b], [b], {"Fixture.A"})), 1)
        self.assertEqual(missing_projection_inventory([a], [], {"Fixture.Unchanged"}), [])
        wrong = dict(a,key=["fixture","v2",1,0,"1","text","T","enumeration"])
        self.assertEqual(len(missing_projection_inventory([a], [wrong], {"Fixture.A"})), 1)

    def test_registered_projection_migration_consumes_one_exact_predecessor(self):
        from generation.build_norm_verify import missing_projection_inventory

        source = ["fixture", "v1", 11, 0, "1", "wording"]
        previous = {"owner": "Legacy", "key": source + ["Old", "enumeration"]}
        current = {"owner": "Fixture.Reviewer", "key": source + ["New", "enumeration"]}
        migration = {"owner": "Fixture.Reviewer", "key_prefix": source[:4],
                     "current_type": "New", "current_kind": "enumeration",
                     "previous_types": ["Old"], "paragraph": "1", "quotation": "wording"}

        def missing(old, new):
            return missing_projection_inventory(old, new, {"Legacy"}, migrations=[migration])

        self.assertFalse(missing([previous], [current]))
        for field, wrong in ((1, "v0"), (2, 12), (4, "1.1"), (5, "different wording")):
            key = current["key"].copy()
            key[field] = wrong
            self.assertTrue(missing([previous], [dict(current, key=key)]))
        self.assertTrue(missing([previous, previous], [current]))
        self.assertTrue(missing([previous], [dict(current, owner="Other")]))

    def test_article_coverage_selects_primary_changed_articles_and_exact_snapshot(self):
        from generation.build_norm_verify import render_article_coverage
        a = {"declaration": "Fixture.rule", "module":"CnLaw.Semantics.Shared.Fixture",
             "directModel":True, "registration":"registered", "law":"fixture", "edition":"v1",
             "article":1, "suffix":0, "supporting":[{"law":"fixture","edition":"v1","article":99}]}
        same = dict(a, declaration="Fixture.second", module="CnLaw.Semantics.Shared.Other")
        other = dict(a, declaration="Fixture.other", edition="v2")
        source = {"declaration":"Fixture.snapshot", "law":"fixture", "edition":"v1",
                  "effective":"2000-01-01","sha256":"1"*64,"items":"Fixture.N.items",
                  "statute":"Fixture.S.statute","fingerprint":"Fixture.S.sha256"}
        driver, modules, count = render_article_coverage([a,same,other], {}, {"Fixture.snapshot":source},
                                                        {a["module"]}, "code-revision")
        self.assertEqual(count,1)
        self.assertIn("RecordCoverageRow.reviewTarget?", driver)
        self.assertIn("code-revision", driver)
        self.assertIn("private def reportCase1 : IO Unit := do", driver)
        self.assertIn("def main : IO Unit := do\n  reportCase1", driver)
        self.assertIn("Fixture.rule.reading.source", driver)
        self.assertIn("Fixture.second.reading.source", driver)
        self.assertNotIn("Fixture.other.reading.source", driver)
        self.assertNotIn("99", driver)
        self.assertIn("CnLaw.Semantics.Shared.Other", modules)
        check = {"function":"Fixture.Reviewer.regressions",
                 "comparisonImport":"Fixture.Comparator",
                 "arguments":[{"declaration":n} for n in ("Fixture.rule","Fixture.reviewed","Fixture.snapshot")]}
        driver, modules, _ = render_article_coverage(
            [a,same,other], {"Fixture":[check]}, {"Fixture.snapshot":source}, {a["module"]})
        self.assertIn("Fixture.Comparator", modules)
        self.assertIn("Fixture.Comparator.checkedEvidence Fixture.rule Fixture.reviewed Fixture.snapshot", driver)
        self.assertNotIn("Fixture.Comparator.checkedEvidence Fixture.second", driver)
        self.assertNotIn("Fixture.Comparator.checkedEvidence Fixture.other", driver)

    def test_coverage_specializes_compiled_retained_reader_without_awarding_a_verdict(self):
        from generation.build_norm_verify import render_article_coverage
        row = dict(kind="realized_positions", registration="registered", law="fixture",
                   edition="v2", article=1, suffix=0, module="Fixture.Owner", sentence="Fixture.line",
                   declaration="Fixture.article.reviewProjection", retainedReader="Fixture.line.modelInEdition",
                   selectionIndex=1, selectionEditions=["v1", "v2"])
        source = dict(declaration="Fixture.snapshot", law="fixture", edition="v2", effective="2000-01-01",
                      sha256="1"*64, items="Fixture.N.items", statute="Fixture.S.statute", fingerprint="Fixture.S.sha256")
        def report(*rows):
            return render_article_coverage(rows, {}, {"Fixture.snapshot":source}, {row["module"]})
        driver, _, count = report(row, dict(row, edition="v1", selectionIndex=0))
        self.assertEqual(count, 1)
        self.assertIn("quotationEvidence ((CnLawNormVerify.CheckedSentence.selectRetained Fixture.line.modelInEdition 1).reading.source)", driver)
        self.assertNotIn("selectRetained Fixture.line.modelInEdition 0", driver)
        self.assertNotIn("checkedEvidence", driver)
        self.assertNotIn("reviewProjection.reading", driver)
        self.assertEqual(report({k:v for k,v in row.items() if k != "retainedReader"})[2], 0)
        for bad in (dict(row, retainedReader="Other.line.modelInEdition"),
                    dict(row, selectionIndex=True), dict(row, selectionIndex=-1),
                    dict(row, selectionIndex=0), dict(row, selectionIndex=2),
                    dict(row, selectionEditions=["v2", "v2"]), dict(row, selectionEditions=[])):
            with self.assertRaises(ValueError):
                report(bad)
        with self.assertRaises(ValueError):
            report(row, row)

    def test_printed_selection_keeps_pre_insertion_holes_and_rejects_cross_wiring(self):
        from generation import build_norm_verify as v
        ns = "CnLaw.Semantics.Constitution.RuleOfLaw."
        row = dict(kind="realized_positions", registration="registered", law="cn_01_001",
                   edition="2018-03-11", article=5, suffix=0, module=RULE_OWNER,
                   paragraph="1", quotation="fixture", sentence=ns+"ruleOfLawState",
                   declaration=ns+"article5.reviewProjection", retainedReader=ns+"ruleOfLawState.modelAt",
                   selectionWindow=ns+"article5.retainedEditions", selectionIndex=5,
                   selectionEditions=[None, None, None, "1999-03-15", "2004-03-14", "2018-03-11"],
                   mappedText=[{"kind":"ordered"}])
        v.attach_reviews([row], [dict(row, declaration=RULE_CHECK + ".governance", reader=ns + "ruleOfLawState")], reviewers=repository_contracts()[0])
        check = v.sentence_projection(row, "Fixture.snapshot")
        self.assertEqual(check["arguments"][1]["declaration"], RULE_CHECK + ".governance")
        self.assertIn("article5.retainedEditions 5)", v.coverage_model(row))
        retained_row = dict(row, retainedReader=ns+"ruleOfLawState.modelInEdition",
                            selectionIndex=2, selectionEditions=row["selectionEditions"][3:])
        del retained_row["selectionWindow"]
        retained_check = v.sentence_projection(retained_row, "Fixture.snapshot")
        self.assertEqual(retained_check["projectionKey"], check["projectionKey"])
        self.assertIn("ruleOfLawState.modelInEdition 2)", v.coverage_model(retained_row))
        source = dict(declaration="Fixture.snapshot", law=row["law"], edition=row["edition"],
                      comparisons=[dict(adapter=RULE_CHECK, checks=["governance"], report="binding")],
                      effective="2018-03-11", sha256="1"*64, items="Fixture.N.items",
                      statute="Fixture.S.statute", fingerprint="Fixture.S.sha256")
        driver, _, _ = v.render_article_coverage([row], {"Fixture":[check]}, {"Fixture.snapshot":source},
                                                 {row["module"]})
        self.assertIn("article5.reviewProjection.sentences.filter", driver)
        self.assertIn('("sentenceComparisons",Lean.toJson sentenceComparisons)', driver)
        for verdict in ("agrees", "differs", "unavailable"):
            self.assertIn(f'| .{verdict} => "{verdict}"', driver)
        for change in [dict(selectionIndex=0), dict(selectionIndex=4), dict(selectionIndex=6),
                       dict(selectionWindow=ns+"article6.retainedEditions"), dict(sentence=ns+"unity"),
                       dict(selectionEditions=["2018-03-11"]*6)]:
            with self.assertRaises(ValueError):
                v.model_argument(dict(row, **change))
        for change in [dict(edition="2004-03-14"), dict(article=6), dict(module=ETHNIC_OWNER),
                       dict(retainedReader=ns+"accountability.modelAt"), dict(mappedText=[])]:
            self.assertIsNone(v.sentence_projection(dict(row, **change), "Fixture.snapshot"))

    def test_article_two_node_identities_preserve_one_exact_enumeration_each(self):
        from generation import build_norm_verify as v
        owner = SOVEREIGNTY_OWNER
        def missing(old, new):
            return len(v.missing_projection_inventory(old, new, {owner}))
        for (paragraph, new_type), old_type in SOVEREIGNTY_REPLACEMENTS.items():
            prefix = ["cn_01_001", "2018-03-11", 2, 0, paragraph, "fixture"]
            old = dict(owner=owner, key=prefix + [old_type, "enumeration"])
            new = dict(owner=owner, key=prefix + [new_type, "enumeration"])
            self.assertEqual(missing([old], [new]), 0)
            self.assertEqual(missing([old, old], [new]), 1)
            self.assertEqual(missing([old, new], [new]), 1)
            self.assertEqual(missing([new], [old]), 1)
            self.assertEqual(missing([old], [dict(new, owner="Other")]), 1)
            for i in range(8):
                changed = new["key"].copy()
                changed[i] = "other"
                self.assertEqual(missing([old], [dict(new, key=changed)]), 1)
        organs = dict(owner=owner, key=prefix[:4] + ["2", "fixture", "List CnLaw.Organization.OrgRef", "enumeration"])
        exercise = dict(owner=owner, key=organs["key"][:6] +
                        [f"List (CnLaw.Organization.OrgRef × {_OLD_ACTION})", "enumeration"])
        self.assertEqual(missing([organs, exercise], [organs, organs]), 1)

    def test_retained_comparison_needs_one_realized_tree_and_its_own_reader(self):
        from generation import build_norm_verify as v
        owner = ORGANIZATION_OWNER
        anchor = dict(law="cn_01_001", edition="2018-03-11", article=3, suffix=0,
                      title="宪法", paragraph="3", registration="registered", quotation="fixture")
        tree = dict(anchor, module=owner, sentence=GENERAL_PRINCIPLE_NAMESPACE + "stateOrganAccountability",
                    mappedText=[dict(kind="ordered")])
        model = dict(anchor, module=ORGANIZATION_CHECK, directModel=True,
                     declaration=ORGANIZATION_CHECK + ".accountability")
        rows = [dict(anchor, module=owner, reader=tree["sentence"], retained=model["declaration"],
                     declaration=n, terms=["fixture"])
                for n, (_, paragraph, _) in ORGANIZATION_ASPECTS.items() if paragraph == "3"]
        self.assertEqual(len(rows), 2)
        for positions in ([], [tree, tree], [dict(tree, sentence="other")], [dict(tree, edition="old")],
                          [dict(tree, quotation="other")], [dict(tree, paragraph="2")]):
            with self.assertRaises(ValueError):
                v.attach_reviews([dict(model, mappedText=[])], rows, positions, reviewers=repository_contracts()[0])
        with self.assertRaises(ValueError):
            v.attach_reviews([], rows, [tree], reviewers=repository_contracts()[0])
        reader = dict(model, mappedText=[])
        v.attach_reviews([reader], rows, [tree], reviewers=repository_contracts()[0])
        self.assertEqual(reader["checkedAspects"], [r["declaration"] for r in rows])
        self.assertEqual(tree["mappedText"], [dict(kind="ordered")])

    def test_six_organization_aspects_replace_only_their_exact_prior_keys(self):
        from generation import build_norm_verify as v
        owner = ORGANIZATION_OWNER
        before, after = [], []
        for name, (_, paragraph, old) in ORGANIZATION_ASPECTS.items():
            prefix = ["cn_01_001", "2018-03-11", 3, 0, paragraph, "fixture"]
            before.append(dict(owner=owner, key=prefix + [old, "enumeration"]))
            after.append(dict(owner=owner, key=prefix + [name, "typedAspect"]))
        self.assertEqual(len(before), 6)
        self.assertFalse(v.missing_projection_inventory(before, after, {owner}))
        for i in range(6):
            self.assertTrue(v.missing_projection_inventory(before, after[:i] + after[i+1:], {owner}))
            self.assertTrue(v.missing_projection_inventory(before + [before[i]], after, {owner}))

    def test_checked_aspects_require_one_edition_binding_and_preserve_distinct_keys(self):
        from generation import build_norm_verify as v
        owner = SOVEREIGNTY_OWNER
        history = GENERAL_PRINCIPLE_NAMESPACE + "powerOrgansHistory"
        prefix = ["cn_01_001", "2018-03-11", 2, 0, "2", "fixture"]
        model = dict(zip(("law", "edition", "article", "suffix", "paragraph", "quotation"), prefix),
                     module=owner, directModel=True, registration="registered", models=[history],
                     mappedText=[{"kind":"ordered"}])
        names = [name for name, (h, _, _) in SOVEREIGNTY_ASPECTS.items() if h == history]
        self.assertEqual(len(names), 2)
        rows = [dict(model, reader=history, declaration=name, terms=["fixture"]) for name in names]
        for models in ([], [model, model], [dict(model, edition="old")], [dict(model, models=[])],
                       [dict(model, mappedText=[])], [dict(model, quotation="other")]):
            with self.assertRaises(ValueError):
                v.attach_reviews(models, rows, reviewers=repository_contracts()[0])
        v.attach_reviews([model], rows, reviewers=repository_contracts()[0])
        self.assertEqual(model["checkedAspects"], names)
        before = [dict(owner=owner, key=prefix + [SOVEREIGNTY_ASPECTS[n][2], "enumeration"]) for n in names]
        after = [dict(owner=owner, key=prefix + [n, "typedAspect"]) for n in names]
        self.assertFalse(v.missing_projection_inventory(before, after, {owner}))
        self.assertEqual(len(v.missing_projection_inventory(before, after[:1] * 2, {owner})), 1)
        self.assertEqual(len(v.missing_projection_inventory(before + after, after, {owner})), 2)

    def test_typed_sentence_replaces_only_one_exact_reviewed_aspect(self):
        from generation import build_norm_verify as v
        for history, (reviewed, legacy) in SENTENCE_REPLACEMENTS.items():
            model = dict(module=STATE_NATURE_OWNER, directModel=True, registration="registered",
                         law="cn_01_001", edition="2018-03-11", article=1, suffix=0,
                         paragraph="1", quotation="fixture", declaration="Fixture.rule",
                         models=[history], mappedText=[{"kind":"ordered"}])
            v.attach_reviews([model], [dict(model, declaration=reviewed, reader=history)], reviewers=repository_contracts()[0])
            check = v.sentence_projection(model, "Fixture.snapshot")
            current = v.projection_inventory(check)
            old = {"owner":"Legacy", "key":current["key"][:6]+[legacy, "enumeration"]}
            def missing(before, now):
                return v.missing_projection_inventory(before, now, {"Legacy",STATE_NATURE_OWNER})
            self.assertEqual(missing([old],[current]),[])
            self.assertEqual(len(missing([old,old],[current])),1)
            self.assertEqual(len(missing([old,current],[current])),1)
            self.assertEqual(len(missing([current],[old])),1)
            self.assertEqual(len(missing([old],[dict(current,owner="Unknown")])),1)
            for i in range(8):
                key = current["key"].copy()
                key[i] = "other"
                self.assertEqual(len(missing([old],[dict(current,key=key)])),1)
            for change in [dict(article=2),dict(suffix=1),dict(edition="2004-03-14"),dict(models=[]),dict(models=[history,history]),
                           dict(models=["other"]),dict(mappedText=[]),dict(mappedText=model["mappedText"]*2)]:
                self.assertIsNone(v.sentence_projection(dict(model,**change),"Fixture.snapshot"))
            driver = v.render_required_projections([check], {"Fixture.snapshot":dict(
                declaration="Fixture.snapshot", law="fixture", edition="v1", effective="2000-01-01",
                comparisons=[dict(adapter=STATE_NATURE_CHECK, checks=[reviewed.rsplit(".", 1)[1]])],
                sha256="1"*64, items="Fixture.N.items", statute="Fixture.S.statute",fingerprint="Fixture.S.sha256")})
            self.assertIn("import " + STATE_NATURE_CHECK,driver)
            self.assertIn(reviewed,driver)
            self.assertIn("Fixture.rule",driver)

    def test_only_selected_guarantee_receives_a_typed_projection(self):
        from generation import build_norm_verify as v
        owner = "CnLaw.Semantics.Constitution.StateOwnershipEconomy."
        sentence = owner + "protectEconomy"
        model = dict(module=ECONOMY_OWNER, kind="realized_positions", registration="registered",
                     law="cn_01_001", edition="2018-03-11", article=7, suffix=0,
                     paragraph="1", quotation="fixture", declaration=owner + "article7.reviewProjection",
                     sentence=sentence, retainedReader=sentence + ".modelInEdition", selectionIndex=5,
                     selectionEditions=["v1", "v2", "v3", "v4", "2004-03-14", "2018-03-11"],
                     mappedText=[{"kind": "ordered"}])
        v.attach_reviews([model], [dict(model, declaration=ECONOMY_CHECK + ".guarantee", reader=sentence)], reviewers=repository_contracts()[0])
        check = v.sentence_projection(model, "Fixture.snapshot")
        self.assertEqual(check["arguments"][1]["declaration"], ECONOMY_CHECK + ".guarantee")
        self.assertIn(check["function"], v.required_projection_functions(repository_contracts()[1]))
        first = owner + "economicRole"
        self.assertIsNone(v.sentence_projection(dict(model, sentence=first,
                          retainedReader=first + ".modelInEdition"), "Fixture.snapshot"))
        self.assertIsNone(v.sentence_projection(dict(model, edition="2004-03-14",
                          selectionIndex=4), "Fixture.snapshot"))
        with self.assertRaises(ValueError):
            v.sentence_projection(dict(model, selectionIndex=4), "Fixture.snapshot")

    def test_land_ownership_is_specific_to_one_reviewed_history(self):
        from generation import build_norm_verify as v
        ns = "CnLaw.Semantics.Constitution.Land."
        binding = dict(module=LAND_OWNER, directModel=True, registration="registered",
                       law="cn_01_001", edition="2018-03-11", article=10, suffix=0,
                       paragraph="1", quotation="fixture", declaration="Fixture.rule",
                       models=[ns + "urbanLandHistory"], mappedText=[{"kind": "ordered"}])
        v.attach_reviews([binding], [dict(binding, declaration=LAND_CHECK + ".current", reader=ns + "urbanLandHistory")], reviewers=repository_contracts()[0])
        check = v.sentence_projection(binding, "Fixture.snapshot")
        self.assertEqual(check["arguments"][1]["declaration"], LAND_CHECK + ".current")
        self.assertIn(check["function"], v.required_projection_functions(repository_contracts()[1]))
        source = dict(declaration="Fixture.snapshot", law=binding["law"], edition=binding["edition"],
                      comparisons=[dict(adapter=LAND_CHECK, checks=["current"], report="projection")],
                      effective="2018-03-11", sha256="1"*64, items="Fixture.N.items",
                      statute="Fixture.S.statute", fingerprint="Fixture.S.sha256")
        driver, _, count = v.render_article_coverage(
            [binding], {"Fixture": [check]}, {"Fixture.snapshot": source}, {binding["module"]})
        self.assertEqual(count, 1)
        self.assertIn(LAND_CHECK + ".checkedEvidence", driver)
        self.assertEqual(driver.count(LAND_CHECK + ".results Fixture.snapshot"), 1)
        self.assertIn(LAND_CHECK + ".projection.sentences.filter", driver)
        for change in (dict(edition="2004-03-14"), dict(models=binding["models"] * 2),
                       dict(models=[ns + "collectiveLandHistory"]), dict(mappedText=[])):
            self.assertIsNone(v.sentence_projection(dict(binding, **change), "Fixture.snapshot"))

    def test_collective_comparisons_do_not_promote_the_operating_system(self):
        from generation import build_norm_verify as v
        ns = "CnLaw.Semantics.Constitution.CollectiveEconomy."
        binding = dict(module=COLLECTIVE_OWNER, directModel=True, registration="registered",
                       law="cn_01_001", edition="2018-03-11", article=8, suffix=0,
                       paragraph="1", quotation="fixture", declaration="Fixture.rule",
                       mappedText=[{"kind": "ordered"}])
        for name, target in (("boundedRuralRights", "rights"), ("urbanCooperatives", "urban"),
                             ("protectAndSupport", "protection")):
            row = dict(binding, models=[ns + name + "History"])
            v.attach_reviews([row], [dict(row, declaration=COLLECTIVE_CHECK + "." + target, reader=ns + name + "History")], reviewers=repository_contracts()[0])
            check = v.sentence_projection(row, "Fixture.snapshot")
            self.assertEqual(check["arguments"][1]["declaration"], COLLECTIVE_CHECK + "." + target)
            self.assertIn(check["function"], v.required_projection_functions(repository_contracts()[1]))
            for change in (dict(edition="2004-03-14"), dict(models=row["models"] * 2), dict(article=7)):
                self.assertIsNone(v.sentence_projection(dict(row, **change), "Fixture.snapshot"))
        self.assertIsNone(v.sentence_projection(
            dict(binding, models=[ns + "ruralOperatingSystemHistory"]), "Fixture.snapshot"))
        sentence = ns + "ruralCooperatives"
        row = dict(binding, kind="realized_positions", directModel=False, sentence=sentence,
                   declaration=ns + "article8.reviewProjection", retainedReader=sentence + ".modelInEdition",
                   selectionIndex=5, selectionEditions=["v1", "v2", "v3", "v4", "2004-03-14", "2018-03-11"])
        v.attach_reviews([row], [dict(row, declaration=COLLECTIVE_CHECK + ".rural", reader=sentence)], reviewers=repository_contracts()[0])
        check = v.sentence_projection(row, "Fixture.snapshot")
        self.assertEqual(check["arguments"][1]["declaration"], COLLECTIVE_CHECK + ".rural")
        with self.assertRaises(ValueError):
            v.sentence_projection(dict(row, selectionIndex=4), "Fixture.snapshot")

    def test_new_sentence_checks_are_scoped_without_legacy_substitutions(self):
        from generation import build_norm_verify as v
        ns = "CnLaw.Semantics.Constitution.EthnicRelations."
        adapter = "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations."
        table = {ns + key: adapter + value for key, value in [
            ("ethnicEqualityHistory", "equality"), ("protectionAndRelations.modelInEdition", "protection"),
            ("minorityDevelopmentHistory", "assistance"), ("autonomousAreasInStateHistory", "areas"),
            ("culturalFreedomsHistory", "freedoms")]}
        self.assertEqual(len(table), 5)
        for history, reviewed in table.items():
            model = dict(module=ETHNIC_OWNER, directModel=True, registration="registered",
                         law="cn_01_001", edition="2018-03-11", article=4, suffix=0,
                         paragraph="3", quotation="fixture", declaration="Fixture.rule",
                         models=[history], mappedText=[{"kind": "ordered"}])
            review = dict(model, declaration=reviewed, reader=history.removesuffix(".modelInEdition"))
            if history.endswith(".modelInEdition"):
                with self.assertRaises(ValueError):
                    v.attach_reviews([model], [review], reviewers=repository_contracts()[0])
                self.assertIsNone(v.sentence_projection(model, "Fixture.snapshot"))
                model = dict(model, kind="realized_positions", directModel=False, models=[],
                             sentence=history.rsplit(".", 1)[0], retainedReader=history, selectionIndex=5,
                             selectionEditions=["v1", "v2", "v3", "v4", "2004-03-14", "2018-03-11"])
                v.attach_reviews([model], [review], reviewers=repository_contracts()[0])
                check = v.sentence_projection(model, "Fixture.snapshot")
                self.assertEqual(check["arguments"][0], {"retained_reader":history, "index":5})
                self.assertEqual(check["arguments"][1]["declaration"], reviewed)
                for change in [dict(article=1), dict(edition="2004-03-14"), dict(module=STATE_NATURE_OWNER),
                               dict(retainedReader="Other.modelInEdition"), dict(mappedText=[])]:
                    self.assertIsNone(v.sentence_projection(dict(model, **change), "Fixture.snapshot"))
                for change in [dict(sentence="Other"), dict(selectionIndex=4)]:
                    with self.assertRaises(ValueError):
                        v.sentence_projection(dict(model, **change), "Fixture.snapshot")
                continue
            v.attach_reviews([model], [review], reviewers=repository_contracts()[0])
            check = v.sentence_projection(model, "Fixture.snapshot")
            self.assertIn(check["function"], v.required_projection_functions(repository_contracts()[1]))
            self.assertEqual(check["arguments"][1]["declaration"], reviewed)
            for change in [dict(article=1), dict(edition="2004-03-14"), dict(module=STATE_NATURE_OWNER),
                           dict(models=[]), dict(models=[history, history]), dict(mappedText=[])]:
                self.assertIsNone(v.sentence_projection(dict(model, **change), "Fixture.snapshot"))
            current = v.projection_inventory(check)
            old = {"owner": "Legacy", "key": current["key"][:6] + ["List Fixture", "enumeration"]}
            self.assertTrue(v.missing_projection_inventory([old], [current], {"Legacy"}))

    def test_numbered_projection_owner_matches_the_compiled_import(self):
        from generation import build_norm_verify as verifier
        owner = "CnLaw.Semantics.Fixture.«1-Chapter».«003-Article»"
        with tempfile.TemporaryDirectory() as directory, patch.object(
                verifier, "ROOT", pathlib.Path(directory)), contextlib.redirect_stdout(io.StringIO()):
            article = verifier.ROOT / "CnLaw/Semantics/Fixture/1-Chapter/003-Article.lean"
            article.parent.mkdir(parents=True)
            article.write_text("@[norm_projection] def fixture := 1", encoding="utf-8")
            tree = article.with_name("004-Tree.lean")
            tree.write_text("formalized_article tree", encoding="utf-8")
            article.with_name("Comment.lean").write_text(
                '/-\nformalized_article pretend\n@[norm_projection]\n-/\n'
                'def label := "formalized_article"\n', encoding="utf-8")
            second = verifier.ROOT / "CnLaw/Semantics/Other/Unnumbered.lean"
            second.parent.mkdir(parents=True)
            second.write_text("formalized_article unrelated where\n", encoding="utf-8")
            imports = []
            def scan(modules, readers):
                self.assertEqual(readers, ())
                imports.extend(modules)
                return ""
            local = verifier.ROOT / "CnLaw/Semantics/Fixture/Tests"
            fixture = local / "Syntax/FakeArticle.lean"
            reviewer = local / "Norm/Reviewer.lean"
            for candidate in (fixture, reviewer):
                candidate.parent.mkdir(parents=True)
                candidate.write_text("formalized_article test_only", encoding="utf-8")
            reviewer_module = "CnLaw.Semantics.Fixture.Tests.Norm.Reviewer"
            verifier.discover_bindings({"groups": [{"imports": [reviewer_module],
                                                     "discover_reviewers": [reviewer_module]}]}, scan=scan)
            from verification.check_architecture_imports import formalized_modules
            trees = formalized_modules(verifier.ROOT)
            self.assertCountEqual(trees, [owner.replace("003-Article", "004-Tree"),
                                          "CnLaw.Semantics.Other.Unnumbered"])
        self.assertNotIn(owner.rsplit(".", 1)[0] + ".Comment", imports)
        self.assertTrue(set(trees).issubset(imports))
        self.assertNotIn("CnLaw.Semantics.Fixture.Tests.Syntax.FakeArticle", imports)
        self.assertIn(reviewer_module, imports)
        self.assertIn(owner.replace("003-Article", "004-Tree"), imports)
        self.assertIn(owner, imports)
        self.assertNotIn(owner.replace("«", "").replace("»", ""), imports)
        self.assertEqual(verifier.module_import(owner), owner)
        with self.assertRaises(ValueError):
            verifier.lean_name(owner)
        for bad in ("Fixture.«unrestricted»", "Fixture.1-Name", "Fixture.X\nimport Other"):
            with self.assertRaises(ValueError):
                verifier.module_import(bad)

    def test_required_projection_selection_is_incremental_and_not_a_legal_verdict(self):
        from generation.build_norm_verify import select_required_projections, render_required_projections
        a = {"function": "CnLawNormVerify.enumerationProjectionRegressions",
             "ownerImport": "CnLaw.Semantics.Shared.FixtureA",
             "arguments": [{"declaration": "Fixture.rule"}, {"declaration": "Fixture.projection"},
                           {"declaration": "Fixture.snapshot"}]}
        b = dict(a, ownerImport="CnLaw.Semantics.Shared.FixtureB")
        history = dict(a, function="CnLawNormVerify.historicalQuotationRegressions")
        selected = select_required_projections({"Fixture.Group": [a, b, history]},
                                               {a["ownerImport"]}, adapters=())
        self.assertEqual(selected, [a])
        self.assertEqual(select_required_projections({"Fixture.Group": [a]}, set(), adapters=()), [])
        source = {"declaration": "Fixture.snapshot", "law": "fixture", "edition": "v1",
                  "effective": "2000-01-01", "sha256": "1" * 64,
                  "items": "Fixture.N.items", "statute": "Fixture.S.statute",
                  "fingerprint": "Fixture.S.sha256"}
        driver = render_required_projections(selected, {"Fixture.snapshot": source})
        self.assertIn("import Fixture.N", driver)
        self.assertIn("snapshotMatchesSource Fixture.snapshot", driver)
        self.assertIn("#guard (fun results : List Bool => !results.isEmpty && results.all id)", driver)
        self.assertNotIn("FixtureB", driver)
        self.assertNotIn("historicalQuotationRegressions", driver)
        with self.assertRaisesRegex(ValueError, "Non-deterministic"):
            render_required_projections([history], {"Fixture.snapshot": source})

    def test_historical_text_exact_edition_digest_and_unique_registration(self):
        import hashlib
        import tempfile
        from generation import build_norm_verify as generator

        with tempfile.TemporaryDirectory() as folder:
            root = pathlib.Path(folder)
            corpus = root / "corpus"
            corpus.mkdir()
            body = "第一条 测试甲。\n第二条 测试乙。\n".encode()
            (corpus / "edition.txt").write_bytes(body)
            row = {"law_id": "fixture", "edition": "v1", "kind": "consolidated_edition",
                   "local_file": "corpus/edition.txt", "sha256": hashlib.sha256(body).hexdigest()}
            manifest = corpus / "manifest.json"
            manifest.write_text(json.dumps({"archived_texts": [row]}))
            with patch.object(generator, "ROOT", root):
                generator.historical_text.cache_clear()
                self.addCleanup(generator.historical_text.cache_clear)
                self.assertEqual(generator.historical_text("fixture", "v1"),
                                 (body.decode(), "fixed official text"))
                self.assertIsNone(generator.historical_text("fixture", "v2"))
                manifest.write_text(json.dumps({"archived_texts": [row, row]}))
                generator.historical_text.cache_clear()
                self.assertIsNone(generator.historical_text("fixture", "v1"))
                manifest.write_text(json.dumps({"archived_texts": [row]}))
                (corpus / "edition.txt").write_bytes(b"wrong edition")
                generator.historical_text.cache_clear()
                with self.assertRaisesRegex(ValueError, "Checksum mismatch"):
                    generator.historical_text("fixture", "v1")

    def test_historical_article_uses_printed_position_not_current_numbering(self):
        from generation.build_norm_verify import historical_article

        text = "第一条 第一款。\n第二款。\n第二条 别条。\n第三章 标题\n第三条 末条。"
        self.assertEqual(historical_article(text, 1),
                         ("第一条 ", "第一条 第一款。\n第二款。"))
        self.assertEqual(historical_article(text, 2), ("第二条 ", "第二条 别条。"))
        with self.assertRaisesRegex(ValueError, "not uniquely located"):
            historical_article(text, 4)
        with self.assertRaisesRegex(ValueError, "not uniquely located"):
            historical_article(text + "\n第一条 重复。", 1)

    def test_standalone_witnesses_share_registration_and_reject_drift(self):
        from generation import build_norm_verify as build

        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            primary = root / "base.lean"
            primary.write_text("", encoding="utf-8")
            registration = root / "registration.json"
            witness = root / "witness.lean"
            section = "section\nnamespace Fixture.Audit\nend Fixture.Audit\nend"
            argument = {"declaration": "Fixture.Expected"}
            registration.write_text(json.dumps({"groups": [{
                "standalone_witness_file": "witness.lean",
                "witness_source_projections": {"Fixture.Audit": {"expectedSource": argument}},
            }]}), encoding="utf-8")
            prefix = "private abbrev expectedSource := Fixture.Expected\n"
            fixture = prefix + section + "\n"
            with patch.object(build, "ROOT", root), patch.object(build, "WITNESSES", primary), \
                    patch.object(build, "REGISTRATIONS", registration):
                witness.write_text(fixture, encoding="utf-8")
                self.assertEqual(build.reviewed_sections()["Fixture.Audit"], section)
                for bad, diagnostic in [
                    (fixture.replace("Fixture.Expected", "Fixture.Unrelated"), "standalone witness"),
                    (fixture + section + "\n", "Duplicate witness"),
                    (fixture + "def extra := true\n", "Unregistered witness"),
                ]:
                    witness.write_text(bad, encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, diagnostic):
                        build.reviewed_sections()

    def test_reviewed_source_projections_do_not_require_raw_source_declarations(self):
        from generation.build_norm_verify import render_witness_sources, render_argument, OUTPUT
        primary = {"model_source": "Fixture.binding"}
        support = {"supporting_model_source": {"model": "Fixture.bridge", "law": "fixture",
                    "edition": "v1", "article": 2, "suffix": 0, "path": "1.3"}}
        body = 'def x := source.quotation\n-- source\ndef y := "source"\ndef z := companion\n'
        rendered = render_witness_sources(body, {"source": primary, "companion": support}, OUTPUT)
        self.assertIn("(Fixture.binding.reading.source).quotation", rendered)
        self.assertIn("CnLaw.LegalModel.supportingSource Fixture.bridge", rendered)
        self.assertIn("-- source", rendered)
        self.assertIn('def y := "source"', rendered)
        self.assertIn('"1.3"', render_argument(support, OUTPUT))
        with self.assertRaisesRegex(ValueError, "Unused bound source projection"):
            render_witness_sources(body, {"missing": primary}, OUTPUT)

    def test_dotted_supporting_source_preserves_full_identity(self):
        from generation.build_norm_verify import render_argument, OUTPUT
        row = {"model": "Fixture.bridge", "law": "fixture", "edition": "v1",
               "article": "91.03", "suffix": 0, "path": "1"}
        self.assertIn('(.dotted 91 "03")', render_argument({"supporting_model_source": row}, OUTPUT))
        for malformed in (dict(row, suffix=3), dict(row, article="91.3.1"), dict(row, article="91.")):
            with self.assertRaises(ValueError):
                render_argument({"supporting_model_source": malformed}, OUTPUT)

    def test_reviewed_parent_scope_is_explicit_and_lexical(self):
        from generation.build_norm_verify import render_review_scope
        body = 'open NormSemanticsPilot (lookup)\n-- lookup\ndef x := lookup p snapshot\ndef y := xs.lookup key\ndef z := "lookup"\n'
        self.assertEqual(render_review_scope(body, False), body)
        rendered = render_review_scope(body, True)
        self.assertIn("open NormSemanticsPilot (lookupRecordedParent)", rendered)
        self.assertIn("def x := lookupRecordedParent p snapshot", rendered)
        self.assertIn("-- lookup", rendered)
        self.assertIn("def y := xs.lookup key", rendered)
        self.assertIn('def z := "lookup"', rendered)
        with self.assertRaisesRegex(ValueError, "does not call lookup"):
            render_review_scope('-- lookup\ndef y := xs.lookup key\n', True)

    def test_negation_boundaries(self):
        cases = [
            ("不", "满十日", "lt", "ge"),
            ("未", "满十日", "lt", "ge"),
            ("未", "达到十日", "lt", "ge"),
            ("不得", "超过十日", "le", "gt"),
            ("不", "少于十日", "ge", "lt"),
        ]
        for neg, positive, neg_op, pos_op in cases:
            with self.subTest(neg=neg, positive=positive):
                text = f"期限{neg}{positive}。"
                end = len(text) - 1
                clipped = 2 + len(neg)
                full = parse_diagnostic_span(text, 2, end)
                self.assertIsNotNone(full)
                self.assertEqual((full.op, full.span), (neg_op, (2, end)))
                self.assertIsNone(parse_diagnostic_span(text, clipped, end))
                self.assertEqual(parse_at(text, clipped, end).op, pos_op)
                with self.assertRaises(AssertionError):
                    anchor(text, positive)
                independent = f"期限：{positive}。"
                self.assertEqual(anchor(independent, positive).op, pos_op)

    def test_snapshot_registration_uses_actual_skeleton_dependency(self):
        regs = json.loads(REGISTRATIONS.read_text(encoding="utf-8"))
        source, other, *_ = regs["sources"]
        source["items"] = other["items"]
        with self.assertRaisesRegex(ValueError, "does not import the registered skeleton"):
            render(regs)

    def test_snapshot_registration_requires_owner_binding(self):
        regs = json.loads(REGISTRATIONS.read_text(encoding="utf-8"))
        source = regs["sources"][0]
        owner = next(g for g in regs["groups"] if g["module"] == source["owner"])
        owner["sources"].remove(source["declaration"])
        with self.assertRaisesRegex(ValueError, "Snapshot not registered by its owning module"):
            render(regs)

    def test_validity_snapshot_comes_from_pinned_catalogue(self):
        regs = json.loads(REGISTRATIONS.read_text(encoding="utf-8"))
        anchor = national_validity_anchors()[0]
        expanded = with_validity_snapshots(regs)
        source = next(s for s in expanded["sources"] if s["law"] == anchor["law_id"])
        self.assertEqual(source["edition"], anchor["edition"])
        self.assertNotIn(source, regs["sources"])
        self.assertIn(source["declaration"], registered_sources(expanded))
        with patch("build_norm_verify.norm_data_module", return_value=None):
            self.assertEqual(with_validity_snapshots(regs), regs)

    def test_unregistered_candidate_does_not_confirm_even_identical_key(self):
        regs = json.loads(REGISTRATIONS.read_text(encoding="utf-8"))
        index = load_national_index()
        source = next(s for s in regs["sources"] if s["law"] == "cn_01_001")
        meta = next(m for m in index if m["law_id"] == source["law"])
        claim = {"declaration": "Fixture.provisional", "registration": "pending", "law": source["law"],
                 "title": meta["title_zh"], "edition": source["edition"], "article": 34, "suffix": 0,
                 "paragraph": "1", "quotation": "fixture", "kind": "value"}
        found = registration_candidates(claim, index)
        self.assertEqual([r["law_id"] for r in found], [source["law"]])
        self.assertTrue(found[0]["norm_module"])
        with contextlib.redirect_stdout(io.StringIO()) as report:
            self.assertEqual(resolve_discovered([claim], registered_sources(regs), regs), {})
        self.assertIn("human confirmation required", report.getvalue())
        self.assertNotIn("MATCHED", report.getvalue())
        self.assertEqual(registration_candidates(dict(claim, title="未登记测试法"), index), [])
        with patch("build_norm_verify.norm_data_module", return_value=None):
            with contextlib.redirect_stdout(io.StringIO()) as report:
                self.assertEqual(resolve_discovered([dict(claim, registration="registered")], registered_sources(regs), regs), {})
            self.assertIn("Norm unavailable", report.getvalue())

    def test_same_source_requires_distinct_explicit_model_associations(self):
        regs = json.loads(REGISTRATIONS.read_text(encoding="utf-8"))
        anchor = {"registration": "pending", "law": "fixture", "title": "测试法",
                  "edition": "2000-01-01", "article": 1, "suffix": 0,
                  "paragraph": "1", "quotation": "fixture", "kind": "value"}
        first = dict(anchor, declaration="Fixture.first", models=["Fixture.ruleA"])
        second = dict(anchor, declaration="Fixture.second", models=["Fixture.ruleB"])
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(resolve_discovered([first, second], registered_sources(regs), regs), {})
            for models in (["Fixture.ruleA"], ["Fixture.ruleA", "Fixture.ruleB"], []):
                with self.subTest(models=models), self.assertRaisesRegex(ValueError, "Duplicate or overlapping"):
                    resolve_discovered([first, dict(second, models=models)], registered_sources(regs), regs)
            # Two different typed aspects may legitimately derive from one
            # legal model; same typed aspect still rejects overlap.
            a = dict(first, meaningType="List Seat")
            b = dict(second, meaningType="List NumberSpecified", models=["Fixture.ruleA"])
            self.assertEqual(resolve_discovered([a, b], registered_sources(regs), regs), {})
            with self.assertRaisesRegex(ValueError, "Duplicate or overlapping"):
                resolve_discovered([a, dict(b, meaningType="List Seat")], registered_sources(regs), regs)

    def test_confirmed_split_reselects_exact_current_owners_without_inheriting_verdict(self):
        from generation.build_norm_verify import relocated_owners, complete_article_errors
        anchor = dict(law="law", edition="v1", article=3, suffix=0)
        row = dict(anchor, status="complete", owners=["Old"])
        model = dict(anchor, registration="registered", directModel=True, module="New")
        self.assertEqual(relocated_owners([row], [model], {"Old"}), {"New"})
        for change in (dict(article=4), dict(suffix=1), dict(law="x"), dict(edition="v2"),
                       dict(registration="pending"), dict(directModel=False)):
            self.assertFalse(relocated_owners([row], [dict(model, **change)], {"Old"}))
        self.assertFalse(relocated_owners([dict(row, status="partial")], [model], {"Old"}))
        self.assertFalse(relocated_owners([row], [model], {"Other"}))
        self.assertTrue(complete_article_errors([row], [], {"Old"}))
        partial = dict(row, status="partial", owners=["New"])
        self.assertTrue(complete_article_errors([row], [partial], {"Old"}))

        self.assertTrue(complete_article_errors([row], [partial], {"New"}))
        self.assertFalse(complete_article_errors([row], [partial], {"Other"}))
        deferred = dict(partial, deferralCoversRegression=True)
        self.assertFalse(complete_article_errors([row], [deferred], {"New"}))
        for change in (dict(article=4), dict(suffix=1), dict(law="x"), dict(edition="v2")):
            self.assertFalse(complete_article_errors([row], [dict(partial, **change)], {"New"}))
        projection = dict(owner="New", key=["law", "v1", 3, 0, "1", "quote", "type", "enumeration"])
        self.assertTrue(complete_article_errors([row], [], {"New"}, baseline_projections=[projection]))
        self.assertFalse(complete_article_errors([row], [], {"Other"}, baseline_projections=[projection]))
        self.assertFalse(complete_article_errors([dict(row, suffix=1)], [], {"New"},
                                                 baseline_projections=[projection]))

    def test_parser_change_rechecks_confirmed_article_owners(self):
        import subprocess
        import tempfile
        from generation import build_norm_verify as verifier

        confirmed = "CnLaw.Semantics.Confirmed"
        partial = "CnLaw.Semantics.Partial"
        model_path = "CnLaw/Semantics/Partial.lean"
        previous = {"articles": [
            {"status": "complete", "owners": [confirmed]},
            {"status": "partial", "owners": [partial]},
        ]}
        baseline = subprocess.CompletedProcess([], 0, stdout=json.dumps(previous))
        cases = [
            (["README.md"], [], []),
            (["scripts/build_site.py"], [], []),
            (["scripts/parsers.py"], [], [confirmed]),
            (["scripts/generation/build_norm_verify.py"], [], [confirmed]),
            ([model_path], [partial], [partial]),
            ([model_path], [], [partial]),
            (["scripts/parsers.py", model_path], [partial], [confirmed, partial]),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for module in (confirmed, partial):
                path = root.joinpath(*module.split(".")).with_suffix(".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("-- fixture\n", encoding="utf-8")
            for paths, changed, expected in cases:
                with self.subTest(paths=paths, changed=changed), \
                        patch.object(verifier, "ROOT", root), \
                        patch("verification.check_semantics_conformance.changed_modules", return_value=changed), \
                        patch.object(verifier.subprocess, "check_output", return_value=("\0".join(paths)+"\0").encode()), \
                        patch.object(verifier.subprocess, "run", return_value=baseline), \
                        patch.object(verifier, "with_validity_snapshots", return_value={}), \
                        patch.object(verifier, "registered_sources", return_value={}), \
                        patch.object(verifier, "discover_bindings", side_effect=StopIteration) as discover, \
                        contextlib.redirect_stdout(io.StringIO()):
                    if expected:
                        with self.assertRaises(StopIteration):
                            verifier.verify_complete_articles({}, "base")
                        discover.assert_called_once_with({}, extra_modules=expected)
                    else:
                        verifier.verify_complete_articles({}, "base")
                        discover.assert_not_called()

    def test_parser_recheck_preserves_partial_scope_and_blocks_regression(self):
        import subprocess
        import tempfile
        from generation import build_norm_verify as verifier

        owner = "CnLaw.Semantics.Confirmed"
        complete = dict(law="fixture", edition="v1", article=1, suffix=0, owners=[owner],
                        status="complete", material=10, mapped=10, extracted=10, readableRecords=True)
        partial = dict(complete, article=2, status="partial", mapped=7, extracted=7,
                       definiteOmissions=[{"path": "1", "quote": "unmapped"}])
        baseline = subprocess.CompletedProcess([], 0, stdout=json.dumps({"articles": [complete, partial]}))
        # Rechecking this owner also reports its old partial article. Only the
        # previously confirmed article becomes a regression obligation.
        for current, regressed in (([complete, partial], False),
                                   ([dict(complete, status="partial"), partial], True),
                                   ([partial], True)):
            with self.subTest(current=current), tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp)
                path = root.joinpath(*owner.split(".")).with_suffix(".lean")
                path.parent.mkdir(parents=True)
                path.write_text("-- fixture\n", encoding="utf-8")

                def report(_bindings, _discovered, _sources, _base, output, **kwargs):
                    self.assertEqual(kwargs["selected_modules"], {owner})
                    output.write_text(json.dumps({"articles": current}), encoding="utf-8")

                with patch.object(verifier, "ROOT", root), \
                        patch("verification.check_semantics_conformance.changed_modules", return_value=[]), \
                        patch.object(verifier.subprocess, "check_output", return_value=b"scripts/parsers.py\0"), \
                        patch.object(verifier.subprocess, "run", return_value=baseline), \
                        patch.object(verifier, "with_validity_snapshots", return_value={}), \
                        patch.object(verifier, "registered_sources", return_value={}), \
                        patch.object(verifier, "discover_bindings", return_value=[]) as discover, \
                        patch.object(verifier, "resolve_discovered", return_value={}), \
                        patch("verification.normverify_deferrals.approved_deferrals", return_value={}), \
                        patch.object(verifier, "report_article_coverage", side_effect=report) as coverage, \
                        contextlib.redirect_stdout(io.StringIO()) as output:
                    if regressed:
                        with self.assertRaisesRegex(SystemExit, "1 definite gaps/regressions"):
                            verifier.verify_complete_articles({}, "base")
                        self.assertIn('"reason": "confirmed coverage regressed"', output.getvalue())
                    else:
                        verifier.verify_complete_articles({}, "base")
                        self.assertNotIn("ERROR", output.getvalue())
                    discover.assert_called_once_with({}, extra_modules=[owner])
                    coverage.assert_called_once()

    def test_render_argument_uses_posix_separators_and_rejects_literal_backslashes(self):
        import os
        import tempfile
        from generation import build_norm_verify as verifier

        output = ROOT / "CnLaw/Generated/Constitution/NormVerify.lean"
        rendered = render_argument({"text": "corpus/civil_code_general.md"}, output)
        self.assertEqual(rendered, '(include_str "../../../corpus/civil_code_general.md")')
        self.assertNotIn("\\\\", rendered)

        # Verify Windows backslash separators normalize via PureWindowsPath on any host.
        self.assertEqual(
            normalize_include_relpath(r"..\..\..\corpus\civil_code_general.md", path_cls=pathlib.PureWindowsPath),
            "../../../corpus/civil_code_general.md",
        )
        with patch.object(verifier.os.path, "relpath", return_value=r"..\..\..\corpus\civil_code_general.md"), \
                patch.object(verifier, "Path", pathlib.PureWindowsPath):
            simulated = render_argument({"text": "corpus/civil_code_general.md"}, output)
        self.assertEqual(simulated, '(include_str "../../../corpus/civil_code_general.md")')
        self.assertNotIn("\\\\", simulated)

        # A literal backslash inside a POSIX filename component must never be rewritten
        # into a directory separator pointing at a different file.
        with self.assertRaisesRegex(ValueError, "literal backslash"):
            normalize_include_relpath(r"../../../corpus/foo\bar.md", path_cls=pathlib.PurePosixPath)
        with patch.object(verifier.os.path, "relpath", return_value=r"../../../corpus/foo\bar.md"), \
                patch.object(verifier, "Path", pathlib.PurePosixPath):
            with self.assertRaisesRegex(ValueError, "literal backslash"):
                render_argument({"text": "corpus/civil_code_general.md"}, output)

        if os.name == "posix":
            with tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp).resolve()
                (root / "corpus/foo").mkdir(parents=True)
                (root / "corpus/foo/bar.md").write_text("nested\n", encoding="utf-8")
                (root / "corpus" / r"foo\bar.md").write_text("literal\n", encoding="utf-8")
                out = root / "CnLaw/Generated/Constitution/NormVerify.lean"
                with patch.object(verifier, "ROOT", root):
                    self.assertEqual(
                        render_argument({"text": "corpus/foo/bar.md"}, out),
                        '(include_str "../../../corpus/foo/bar.md")',
                    )
                    with self.assertRaisesRegex(ValueError, "literal backslash"):
                        render_argument({"text": r"corpus/foo\bar.md"}, out)
                    (root / "corpus" / r"foo\bar").mkdir()
                    with self.assertRaisesRegex(ValueError, "literal backslash"):
                        render_argument({"text": r"corpus/foo\bar/../foo/bar.md"}, out)

    def test_render_argument_keeps_validated_target_across_symlink_and_parent(self):
        import os
        import tempfile
        from generation import build_norm_verify as verifier

        if os.name != "posix":
            self.skipTest("POSIX directory symlink semantics")
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp).resolve()
            corpus = root / "corpus"
            (corpus / "sub/nest").mkdir(parents=True)
            (corpus / "alias").symlink_to("sub/nest", target_is_directory=True)
            (corpus / "sub/x.md").write_text("validated\n", encoding="utf-8")
            (corpus / "x.md").write_text("decoy\n", encoding="utf-8")
            (root / "outside.md").write_text("outside\n", encoding="utf-8")
            out = root / "CnLaw/Generated/Constitution/NormVerify.lean"
            with patch.object(verifier, "ROOT", root):
                for source in ("corpus/alias/../x.md", "corpus/sub/nest/../x.md"):
                    with self.subTest(source=source):
                        self.assertEqual(
                            render_argument({"text": source}, out),
                            '(include_str "../../../corpus/sub/x.md")',
                        )
                for source in ("corpus/alias/../../../outside.md", "corpus/missing/../x.md"):
                    with self.subTest(source=source), self.assertRaisesRegex(ValueError, "invalid corpus"):
                        render_argument({"text": source}, out)

    def test_text_mapping_inventory_is_invariant_under_binding_order(self):
        from generation.build_norm_verify import text_mapping_inventory

        bindings = [
            {
                "directModel": True,
                "registration": "registered",
                "law": "cn_01_001",
                "edition": "2018-03-11",
                "article": 128,
                "suffix": 0,
                "paragraph": "1",
                "quotation": "中华人民共和国人民法院是国家的审判机关。",
                "module": "CnLaw.Semantics.Constitutional.Court.Demo",
                "declaration": "CnLaw.Semantics.Constitutional.Court.Demo.m1",
                "mappedText": [{"terms": ["人民法院"]}],
            },
            {
                "directModel": True,
                "registration": "registered",
                "law": "cn_01_001",
                "edition": "2018-03-11",
                "article": 2,
                "suffix": 0,
                "paragraph": "1",
                "quotation": "中华人民共和国的一切权力属于人民。",
                "module": "CnLaw.Semantics.Constitution.Art2",
                "declaration": "CnLaw.Semantics.Constitution.Art2.m2",
                "mappedText": [{"terms": ["人民"]}],
            },
            {
                "directModel": True,
                "registration": "registered",
                "law": "cn_01_001",
                "edition": "2018-03-11",
                "article": 128,
                "suffix": 0,
                "paragraph": "1",
                "quotation": "人民法院",
                "module": "CnLaw.Semantics.Administrative.Agency.Demo",
                "declaration": "CnLaw.Semantics.Administrative.Agency.Demo.m3",
                "mappedText": [{"terms": ["人民法院"]}],
            },
        ]
        forward = text_mapping_inventory(bindings, include_terms=True)
        reversed_order = text_mapping_inventory(list(reversed(bindings)), include_terms=True)
        rotated = text_mapping_inventory([bindings[2], bindings[0], bindings[1]], include_terms=True)
        self.assertEqual(forward, reversed_order)
        self.assertEqual(forward, rotated)
        self.assertEqual(
            [tuple(row["key"]) for row in forward],
            sorted(tuple(row["key"]) for row in forward),
        )
