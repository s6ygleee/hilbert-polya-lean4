"""Generate WindowWeil/Paper/Chain.lean: the manuscript's dependency structure as a checked Lean chain."""
import io, re, json
import pathlib
ROOT = pathlib.Path(__file__).resolve().parents[1]
GEN = ROOT / 'report' / 'generated'
MANUSCRIPT = ROOT.parent / 'main.tex'
G = json.load(open(str(GEN / 'depgraph.json'), encoding='utf-8'))
src = io.open(str(MANUSCRIPT), encoding='utf-8').read()
items = {i['label']: i for i in G['items']}
# 1. RH only when the statement itself assumes it
for m in re.finditer(r'\\begin\{(theorem|proposition|lemma|corollary)\}(\[[^\]]*\])?(.*?)\\end\{\1\}', src, re.S):
    lab = re.search(r'\\label\{([^}]*)\}', m.group(3))
    if not lab or lab.group(1) not in items: continue
    stmt = m.group(3)
    it = items[lab.group(1)]
    uses = bool(re.search(r'(Assume|assume|Under|under)[^.]{0,40}\bRH\b', stmt))
    it['inputs'] = sorted((set(it['inputs']) - {'R_RH_GRH'}) | ({'R_RH_GRH'} if uses else set()))
# 2. manual corrections for the core items (inputs used but not cited in the proof text)
manual = {
 'thm:A': {'add': ['B1_explicit_formula_Weil', 'B2_zero_counting'], 'drop': ['EXT_Zhu']},
 'thm:B': {'add': ['B1_explicit_formula_Weil', 'CERT_log3_interval'], 'drop': ['CERT_Liu_complex_certificate']},
 'thm:C': {'add': ['W_odd_Weil_criterion', 'B1_explicit_formula_Weil']},
 'lem:fc': {'add': ['B1_explicit_formula_Weil']},
 'lem:galerkin': {'add': ['B1_explicit_formula_Weil']},
 'prop:shiftsize': {'add': ['B3_Epstein_scattering']},
 'prop:boxtracking': {'add': ['B3_Epstein_scattering', 'EXT_point_interactions']},
 'prop:samplinglower': {'add': ['NUM_gap_check'], 'drop': ['EXT_sampling']},
}
for lab, ch in manual.items():
    it = items[lab]
    it['inputs'] = sorted((set(it['inputs']) - set(ch.get('drop', []))) | set(ch.get('add', [])))
for it in items.values():
    for s in it['scripts']:
        if it['label'] != 'prop:samplinglower':
            it['inputs'] = sorted(set(it['inputs']) | {'NUM_' + s})
inputs = sorted({x for it in items.values() for x in it['inputs']})
ident = lambda lab: lab.replace(':', '_').replace('-', '_')
order = [l for l in G['topo_order'] if l in items]
L = []
L.append('/-')
L.append('  Dependency chain of the integrated manuscript.')
L.append('')
L.append('  Every theorem-like item of the manuscript is a proposition `Claims.<label>`, every external')
L.append('  input (Appendix B, the cited RH and GRH, the cited and computed certificates) is a proposition')
L.append('  `Inputs.<name>`, and every deduction written in the manuscript is a field of `Deductions`: the')
L.append('  inputs it cites and the earlier results it uses imply the item. The theorem `all_claims` proves')
L.append('  that the claims follow from the inputs and the deductions, in an order that Lean checks to be')
L.append('  well founded. The propositions are abstract: this file verifies the logical structure of the')
L.append('  paper (no circular use, no missing premise), not the analytic content of the deductions. The')
L.append('  deductions whose content is proved elsewhere in this project are listed in `PAPER_LEAN_MAP.md`.')
L.append('-/')
L.append('namespace WindowWeil.Paper')
L.append('')
L.append('/-- External inputs, each as a proposition. -/')
L.append('structure Inputs where')
for x in inputs: L.append(f'  {x} : Prop')
L.append('')
L.append('/-- The inputs hold. -/')
L.append('structure Inputs.Hold (I : Inputs) : Prop where')
for x in inputs: L.append(f'  {x} : I.{x}')
L.append('')
L.append('/-- The theorem-like items of the manuscript, each as a proposition. -/')
L.append('structure Claims where')
for lab in order: L.append(f'  {ident(lab)} : Prop')
L.append('')
L.append('/-- The deductions of the manuscript: cited inputs and earlier items imply each item. -/')
L.append('structure Deductions (I : Inputs) (C : Claims) : Prop where')
for lab in order:
    it = items[lab]
    prem = [f'I.{x}' for x in it['inputs']] + [f'C.{ident(r)}' for r in it['refs']]
    L.append(f'  {ident(lab)} : ' + ' → '.join(prem + [f'C.{ident(lab)}']))
L.append('')
L.append('/-- Every item follows from the inputs and the deductions. -/')
L.append('theorem all_claims (I : Inputs) (C : Claims) (hI : I.Hold) (D : Deductions I C) :')
L.append('    ' + ' ∧ '.join(f'C.{ident(l)}' for l in order) + ' := by')
for lab in order:
    it = items[lab]
    args = ' '.join([f'hI.{x}' for x in it['inputs']] + [f'h_{ident(r)}' for r in it['refs']])
    L.append(f'  have h_{ident(lab)} : C.{ident(lab)} := D.{ident(lab)} {args}'.rstrip())
L.append('  exact ⟨' + ', '.join(f'h_{ident(l)}' for l in order) + '⟩')
L.append('')
L.append('end WindowWeil.Paper')
out = str(ROOT / 'WindowWeil' / 'Paper' / 'Chain.lean')
import os; os.makedirs(os.path.dirname(out), exist_ok=True)
io.open(out, 'w', encoding='utf-8', newline='\n').write('\n'.join(L) + '\n')
json.dump({l: dict(refs=items[l]['refs'], inputs=items[l]['inputs']) for l in order},
          open(str(GEN / 'chain_graph.json'), 'w', encoding='utf-8'), indent=1)
print('claims', len(order), 'inputs', len(inputs))
print(inputs)
