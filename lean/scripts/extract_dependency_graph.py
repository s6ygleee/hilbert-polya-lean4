"""Extract the dependency graph of the manuscript's theorem-like items.

For each labeled theorem/proposition/lemma/corollary (and its proof), collect
 - references to other labeled results,
 - citations that are external inputs (Appendix B),
 - numerical scripts used (\texttt{*.py}).
Writes depgraph.json.
"""
import io, re, json
import pathlib
ROOT = pathlib.Path(__file__).resolve().parents[1]
GEN = ROOT / 'report' / 'generated'
MANUSCRIPT = ROOT.parent / 'main.tex'
src = io.open(str(MANUSCRIPT), encoding='utf-8').read()
ENV = r'(theorem|proposition|lemma|corollary)'
INPUT_OF = {  # citation key -> external input name
 'Weil': 'B1_explicit_formula_Weil', 'Bombieri': 'B1_explicit_formula_Weil', 'Yoshida': 'W_odd_Weil_criterion',
 'Trudgian': 'B2_zero_counting', 'Trudgian14': 'B2_zero_counting',
 'ChowlaSelberg': 'B3_Epstein_scattering', 'FaddeevPavlov': 'B3_Epstein_scattering', 'LaxPhillips': 'B3_Epstein_scattering',
 'CRS': 'B4_similar_sublattices', 'BSZ': 'B4_similar_sublattices',
 'deBranges': 'B5_deBranges_Krein', 'DymMcKean': 'B5_deBranges_Krein', 'Lagarias': 'B5_deBranges_Krein',
 'Kato': 'B6_Kato_typeB', 'CCarch': 'B7_archimedean_positivity', 'Connes99': 'B8_quotient_construction',
 'RodgersTao': 'B9_deBruijnNewman_LeeYang', 'LeeYang52': 'B9_deBruijnNewman_LeeYang',
 'Alpoge': 'R_RH_GRH', 'TorusNode': 'B11_model_statements', 'TorusLean': 'B11_model_statements',
 'Slepian': 'B12_time_band_limiting', 'Littlewood1912': 'B13_reciprocal_zeta_RH', 'Titchmarsh': 'B13_reciprocal_zeta_RH',
 'Liu': 'CERT_Liu_complex_certificate', 'Zhu': 'EXT_Zhu', 'ColinDeVerdiere82': 'EXT_point_interactions',
 'Grochenig92': 'EXT_sampling', 'Gonek89': 'EXT_Gonek', 'BuiFloreaMilinovich24': 'EXT_BFM',
 'Davenport': 'EXT_Davenport', 'CC': 'EXT_Connes_Consani', 'CCM': 'EXT_Connes_Consani', 'BombieriGarrett': 'EXT_Bombieri_Garrett',
}
items = []
for m in re.finditer(r'\\begin\{' + ENV + r'\}(\[[^\]]*\])?(.*?)\\end\{\1\}', src, re.S):
    body = m.group(3)
    lab = re.search(r'\\label\{([^}]*)\}', body)
    if not lab: continue
    label = lab.group(1)
    end = m.end()
    pm = re.match(r'\s*\\begin\{proof\}(.*?)\\end\{proof\}', src[end:], re.S)
    if pm:
        proof = pm.group(1)
    else:
        nxt = src.find(chr(92) + 'section{', end)
        proof = src[end:nxt if nxt > 0 else end + 20000]
    text = body + proof
    refs = sorted({r for r in re.findall(r'\\ref\{([^}]*)\}', text) if r.split(':')[0] in ('thm', 'prop', 'lem', 'cor', 'def') and r != label})
    cites = sorted({k.strip() for c in re.findall(r'\\cite[tp]?(?:\[[^\]]*\])?\{([^}]*)\}', text) for k in c.split(',')})
    inputs = sorted({INPUT_OF[c] for c in cites if c in INPUT_OF})
    other = sorted(c for c in cites if c not in INPUT_OF)
    scripts = sorted(set(re.findall(r'\\texttt\{([A-Za-z0-9_\\]+)\.py\}', text)))
    rh = bool(re.search(r'cited RH|Assume RH|Under RH|assume RH|under the cited RH|Assume the cited RH', text))
    if rh: inputs = sorted(set(inputs) | {'R_RH_GRH'})
    items.append(dict(label=label, kind=m.group(1), has_proof=True, refs=refs, inputs=inputs, other_cites=other,
                      scripts=[s.replace('\\_', '_') for s in scripts]))
labels = {i['label'] for i in items}
for i in items:
    i['dangling_refs'] = [r for r in i['refs'] if r not in labels]
    i['refs'] = [r for r in i['refs'] if r in labels]
# cycle check
graph = {i['label']: i['refs'] for i in items}
state, order, cycles = {}, [], []
def visit(u, stack):
    if state.get(u) == 2: return
    if state.get(u) == 1: cycles.append(stack[stack.index(u):] + [u]); return
    state[u] = 1
    for v in graph.get(u, []): visit(v, stack + [v])
    state[u] = 2; order.append(u)
for u in graph: visit(u, [u])
json.dump(dict(items=items, topo_order=order, cycles=cycles), open(str(GEN / 'depgraph.json'), 'w', encoding='utf-8'), indent=1)
print('items', len(items), 'with proof', sum(i['has_proof'] for i in items), 'cycles', len(cycles))
for c in cycles[:10]: print('CYCLE', ' -> '.join(c))
print('no proof:', [i['label'] for i in items if not i['has_proof']][:40])
print('dangling:', [(i['label'], i['dangling_refs']) for i in items if i['dangling_refs']][:10])
