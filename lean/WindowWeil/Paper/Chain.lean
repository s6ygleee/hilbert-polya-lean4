/-
  Dependency chain of the integrated manuscript.

  Every theorem-like item of the manuscript is a proposition `Claims.<label>`, every external
  input (Appendix B, the cited RH and GRH, the cited and computed certificates) is a proposition
  `Inputs.<name>`, and every deduction written in the manuscript is a field of `Deductions`: the
  inputs it cites and the earlier results it uses imply the item. The theorem `all_claims` proves
  that the claims follow from the inputs and the deductions, in an order that Lean checks to be
  well founded. The propositions are abstract: this file verifies the logical structure of the
  paper (no circular use, no missing premise), not the analytic content of the deductions. The
  deductions whose content is proved elsewhere in this project are listed in `PAPER_LEAN_MAP.md`.
-/
namespace WindowWeil.Paper

/-- External inputs, each as a proposition. -/
structure Inputs where
  B11_model_statements : Prop
  B12_time_band_limiting : Prop
  B13_reciprocal_zeta_RH : Prop
  B1_explicit_formula_Weil : Prop
  B2_zero_counting : Prop
  B3_Epstein_scattering : Prop
  B4_similar_sublattices : Prop
  B5_deBranges_Krein : Prop
  B6_Kato_typeB : Prop
  B7_archimedean_positivity : Prop
  B8_quotient_construction : Prop
  CERT_Liu_complex_certificate : Prop
  CERT_log3_interval : Prop
  EXT_Davenport : Prop
  EXT_Zhu : Prop
  EXT_point_interactions : Prop
  NUM_gap_check : Prop
  R_RH_GRH : Prop
  W_odd_Weil_criterion : Prop

/-- The inputs hold. -/
structure Inputs.Hold (I : Inputs) : Prop where
  B11_model_statements : I.B11_model_statements
  B12_time_band_limiting : I.B12_time_band_limiting
  B13_reciprocal_zeta_RH : I.B13_reciprocal_zeta_RH
  B1_explicit_formula_Weil : I.B1_explicit_formula_Weil
  B2_zero_counting : I.B2_zero_counting
  B3_Epstein_scattering : I.B3_Epstein_scattering
  B4_similar_sublattices : I.B4_similar_sublattices
  B5_deBranges_Krein : I.B5_deBranges_Krein
  B6_Kato_typeB : I.B6_Kato_typeB
  B7_archimedean_positivity : I.B7_archimedean_positivity
  B8_quotient_construction : I.B8_quotient_construction
  CERT_Liu_complex_certificate : I.CERT_Liu_complex_certificate
  CERT_log3_interval : I.CERT_log3_interval
  EXT_Davenport : I.EXT_Davenport
  EXT_Zhu : I.EXT_Zhu
  EXT_point_interactions : I.EXT_point_interactions
  NUM_gap_check : I.NUM_gap_check
  R_RH_GRH : I.R_RH_GRH
  W_odd_Weil_criterion : I.W_odd_Weil_criterion

/-- The theorem-like items of the manuscript, each as a proposition. -/
structure Claims where
  prop_epstein : Prop
  prop_lattice : Prop
  cor_latticeprojection : Prop
  lem_splitcount : Prop
  lem_splitdirichletcoeff : Prop
  prop_split : Prop
  prop_level3 : Prop
  cor_level3balance : Prop
  prop_orbits : Prop
  prop_mirror : Prop
  prop_beta : Prop
  prop_rotation : Prop
  prop_marking : Prop
  prop_scalefree : Prop
  lem_HPcore : Prop
  prop_arithshift : Prop
  prop_primenolower : Prop
  thm_windowclosure : Prop
  thm_cofinalcore : Prop
  lem_finiteinterp : Prop
  thm_HP : Prop
  prop_density : Prop
  cor_HPfull : Prop
  prop_mult : Prop
  thm_A : Prop
  prop_inequiv : Prop
  cor_leeyang : Prop
  thm_B : Prop
  prop_LY : Prop
  prop_absorbL2nogo : Prop
  prop_absorbclosed : Prop
  prop_riggedzeroreq : Prop
  prop_absorb : Prop
  prop_E : Prop
  lem_galerkin : Prop
  lem_fc : Prop
  lem_resonantfc : Prop
  cor_resonant10 : Prop
  thm_C : Prop
  prop_D : Prop
  prop_wall : Prop
  prop_windowstate : Prop
  prop_width : Prop
  thm_width : Prop
  thm_transfer : Prop
  thm_admiss : Prop
  cor_rh : Prop
  prop_shape : Prop
  prop_gamow : Prop
  prop_jump : Prop
  prop_shapejump : Prop
  prop_resonancetracking : Prop
  prop_shiftsize : Prop
  lem_LW : Prop
  prop_contactall : Prop
  prop_boxtracking : Prop
  thm_completion : Prop
  prop_bwflow : Prop
  prop_bwdual : Prop
  prop_rqaug : Prop
  prop_jumpOS : Prop
  prop_relativeunique : Prop
  prop_rigidity : Prop
  prop_samplinglower : Prop
  thm_effectiveFeshbach : Prop
  prop_string : Prop
  prop_compactshift : Prop
  prop_firstseg : Prop
  prop_short : Prop
  thm_condtransfer : Prop
  prop_nogap : Prop
  prop_HP : Prop
  prop_count : Prop

/-- The deductions of the manuscript: cited inputs and earlier items imply each item. -/
structure Deductions (I : Inputs) (C : Claims) : Prop where
  prop_epstein : I.B3_Epstein_scattering → I.R_RH_GRH → C.prop_epstein
  prop_lattice : I.B1_explicit_formula_Weil → I.R_RH_GRH → C.prop_lattice
  cor_latticeprojection : C.prop_lattice → C.cor_latticeprojection
  lem_splitcount : C.lem_splitcount
  lem_splitdirichletcoeff : C.lem_splitdirichletcoeff
  prop_split : C.lem_splitcount → C.lem_splitdirichletcoeff → C.prop_lattice → C.prop_split
  prop_level3 : C.prop_level3
  cor_level3balance : I.EXT_Davenport → C.cor_level3balance
  prop_orbits : I.B4_similar_sublattices → C.prop_level3 → C.prop_orbits
  prop_mirror : C.prop_mirror
  prop_beta : I.B11_model_statements → C.prop_mirror → C.prop_beta
  prop_rotation : C.prop_beta → C.prop_mirror → C.prop_rotation
  prop_marking : C.prop_marking
  prop_scalefree : C.prop_beta → C.prop_scalefree
  lem_HPcore : C.lem_HPcore
  prop_arithshift : C.prop_arithshift
  prop_primenolower : C.prop_arithshift → C.prop_primenolower
  thm_windowclosure : C.prop_arithshift → C.thm_windowclosure
  thm_cofinalcore : C.thm_cofinalcore
  lem_finiteinterp : C.lem_finiteinterp
  thm_HP : C.lem_HPcore → C.lem_finiteinterp → C.thm_HP
  prop_density : I.R_RH_GRH → C.thm_HP → C.prop_density
  cor_HPfull : C.prop_mirror → C.prop_orbits → C.thm_HP → C.cor_HPfull
  prop_mult : I.R_RH_GRH → C.thm_HP → C.prop_mult
  thm_A : I.B1_explicit_formula_Weil → I.B2_zero_counting → C.thm_A
  prop_inequiv : I.R_RH_GRH → C.lem_HPcore → C.thm_A → C.thm_HP → C.prop_inequiv
  cor_leeyang : I.R_RH_GRH → C.thm_HP → C.cor_leeyang
  thm_B : I.B1_explicit_formula_Weil → I.CERT_log3_interval → I.W_odd_Weil_criterion → C.thm_B
  prop_LY : C.thm_B → C.prop_LY
  prop_absorbL2nogo : C.prop_absorbL2nogo
  prop_absorbclosed : C.prop_absorbL2nogo → C.prop_absorbclosed
  prop_riggedzeroreq : C.prop_riggedzeroreq
  prop_absorb : I.B8_quotient_construction → I.R_RH_GRH → C.prop_absorb
  prop_E : C.prop_E
  lem_galerkin : I.B1_explicit_formula_Weil → C.lem_galerkin
  lem_fc : I.B1_explicit_formula_Weil → C.lem_fc
  lem_resonantfc : C.lem_resonantfc
  cor_resonant10 : C.cor_resonant10
  thm_C : I.B1_explicit_formula_Weil → I.CERT_Liu_complex_certificate → I.W_odd_Weil_criterion → C.lem_fc → C.lem_galerkin → C.thm_B → C.thm_C
  prop_D : C.prop_D
  prop_wall : C.prop_wall
  prop_windowstate : I.B5_deBranges_Krein → I.R_RH_GRH → C.prop_density → C.prop_windowstate
  prop_width : I.R_RH_GRH → C.prop_width
  thm_width : C.prop_windowstate → C.thm_A → C.thm_width
  thm_transfer : C.thm_transfer
  thm_admiss : I.R_RH_GRH → C.thm_transfer → C.thm_admiss
  cor_rh : I.EXT_Zhu → I.R_RH_GRH → C.thm_A → C.thm_C → C.thm_admiss → C.cor_rh
  prop_shape : C.prop_epstein → C.prop_shape
  prop_gamow : C.prop_gamow
  prop_jump : C.prop_density → C.prop_jump
  prop_shapejump : I.R_RH_GRH → C.prop_jump → C.prop_shapejump
  prop_resonancetracking : C.prop_shape → C.prop_resonancetracking
  prop_shiftsize : I.B3_Epstein_scattering → I.R_RH_GRH → C.prop_shiftsize
  lem_LW : C.lem_LW
  prop_contactall : I.EXT_point_interactions → C.lem_LW → C.prop_shiftsize → C.prop_contactall
  prop_boxtracking : I.B13_reciprocal_zeta_RH → I.B3_Epstein_scattering → I.EXT_point_interactions → I.R_RH_GRH → C.lem_LW → C.prop_boxtracking
  thm_completion : I.R_RH_GRH → C.prop_beta → C.prop_density → C.prop_marking → C.prop_mirror → C.prop_riggedzeroreq → C.thm_HP → C.thm_completion
  prop_bwflow : C.prop_bwflow
  prop_bwdual : C.prop_bwdual
  prop_rqaug : I.R_RH_GRH → C.prop_absorb → C.prop_density → C.prop_rqaug
  prop_jumpOS : I.R_RH_GRH → C.prop_jumpOS
  prop_relativeunique : C.prop_beta → C.prop_jumpOS → C.prop_mirror → C.prop_relativeunique
  prop_rigidity : I.R_RH_GRH → C.prop_jump → C.prop_rigidity
  prop_samplinglower : I.B12_time_band_limiting → I.B2_zero_counting → I.NUM_gap_check → I.R_RH_GRH → C.prop_samplinglower
  thm_effectiveFeshbach : C.thm_effectiveFeshbach
  prop_string : I.B5_deBranges_Krein → C.prop_mirror → C.thm_HP → C.prop_string
  prop_compactshift : C.prop_compactshift
  prop_firstseg : I.B6_Kato_typeB → I.B7_archimedean_positivity → C.prop_string → C.thm_B → C.prop_firstseg
  prop_short : C.prop_short
  thm_condtransfer : C.thm_transfer → C.thm_condtransfer
  prop_nogap : C.thm_A → C.thm_transfer → C.prop_nogap
  prop_HP : C.prop_HP
  prop_count : C.prop_count

/-- Every item follows from the inputs and the deductions. -/
theorem all_claims (I : Inputs) (C : Claims) (hI : I.Hold) (D : Deductions I C) :
    C.prop_epstein ∧ C.prop_lattice ∧ C.cor_latticeprojection ∧ C.lem_splitcount ∧ C.lem_splitdirichletcoeff ∧ C.prop_split ∧ C.prop_level3 ∧ C.cor_level3balance ∧ C.prop_orbits ∧ C.prop_mirror ∧ C.prop_beta ∧ C.prop_rotation ∧ C.prop_marking ∧ C.prop_scalefree ∧ C.lem_HPcore ∧ C.prop_arithshift ∧ C.prop_primenolower ∧ C.thm_windowclosure ∧ C.thm_cofinalcore ∧ C.lem_finiteinterp ∧ C.thm_HP ∧ C.prop_density ∧ C.cor_HPfull ∧ C.prop_mult ∧ C.thm_A ∧ C.prop_inequiv ∧ C.cor_leeyang ∧ C.thm_B ∧ C.prop_LY ∧ C.prop_absorbL2nogo ∧ C.prop_absorbclosed ∧ C.prop_riggedzeroreq ∧ C.prop_absorb ∧ C.prop_E ∧ C.lem_galerkin ∧ C.lem_fc ∧ C.lem_resonantfc ∧ C.cor_resonant10 ∧ C.thm_C ∧ C.prop_D ∧ C.prop_wall ∧ C.prop_windowstate ∧ C.prop_width ∧ C.thm_width ∧ C.thm_transfer ∧ C.thm_admiss ∧ C.cor_rh ∧ C.prop_shape ∧ C.prop_gamow ∧ C.prop_jump ∧ C.prop_shapejump ∧ C.prop_resonancetracking ∧ C.prop_shiftsize ∧ C.lem_LW ∧ C.prop_contactall ∧ C.prop_boxtracking ∧ C.thm_completion ∧ C.prop_bwflow ∧ C.prop_bwdual ∧ C.prop_rqaug ∧ C.prop_jumpOS ∧ C.prop_relativeunique ∧ C.prop_rigidity ∧ C.prop_samplinglower ∧ C.thm_effectiveFeshbach ∧ C.prop_string ∧ C.prop_compactshift ∧ C.prop_firstseg ∧ C.prop_short ∧ C.thm_condtransfer ∧ C.prop_nogap ∧ C.prop_HP ∧ C.prop_count := by
  have h_prop_epstein : C.prop_epstein := D.prop_epstein hI.B3_Epstein_scattering hI.R_RH_GRH
  have h_prop_lattice : C.prop_lattice := D.prop_lattice hI.B1_explicit_formula_Weil hI.R_RH_GRH
  have h_cor_latticeprojection : C.cor_latticeprojection := D.cor_latticeprojection h_prop_lattice
  have h_lem_splitcount : C.lem_splitcount := D.lem_splitcount
  have h_lem_splitdirichletcoeff : C.lem_splitdirichletcoeff := D.lem_splitdirichletcoeff
  have h_prop_split : C.prop_split := D.prop_split h_lem_splitcount h_lem_splitdirichletcoeff h_prop_lattice
  have h_prop_level3 : C.prop_level3 := D.prop_level3
  have h_cor_level3balance : C.cor_level3balance := D.cor_level3balance hI.EXT_Davenport
  have h_prop_orbits : C.prop_orbits := D.prop_orbits hI.B4_similar_sublattices h_prop_level3
  have h_prop_mirror : C.prop_mirror := D.prop_mirror
  have h_prop_beta : C.prop_beta := D.prop_beta hI.B11_model_statements h_prop_mirror
  have h_prop_rotation : C.prop_rotation := D.prop_rotation h_prop_beta h_prop_mirror
  have h_prop_marking : C.prop_marking := D.prop_marking
  have h_prop_scalefree : C.prop_scalefree := D.prop_scalefree h_prop_beta
  have h_lem_HPcore : C.lem_HPcore := D.lem_HPcore
  have h_prop_arithshift : C.prop_arithshift := D.prop_arithshift
  have h_prop_primenolower : C.prop_primenolower := D.prop_primenolower h_prop_arithshift
  have h_thm_windowclosure : C.thm_windowclosure := D.thm_windowclosure h_prop_arithshift
  have h_thm_cofinalcore : C.thm_cofinalcore := D.thm_cofinalcore
  have h_lem_finiteinterp : C.lem_finiteinterp := D.lem_finiteinterp
  have h_thm_HP : C.thm_HP := D.thm_HP h_lem_HPcore h_lem_finiteinterp
  have h_prop_density : C.prop_density := D.prop_density hI.R_RH_GRH h_thm_HP
  have h_cor_HPfull : C.cor_HPfull := D.cor_HPfull h_prop_mirror h_prop_orbits h_thm_HP
  have h_prop_mult : C.prop_mult := D.prop_mult hI.R_RH_GRH h_thm_HP
  have h_thm_A : C.thm_A := D.thm_A hI.B1_explicit_formula_Weil hI.B2_zero_counting
  have h_prop_inequiv : C.prop_inequiv := D.prop_inequiv hI.R_RH_GRH h_lem_HPcore h_thm_A h_thm_HP
  have h_cor_leeyang : C.cor_leeyang := D.cor_leeyang hI.R_RH_GRH h_thm_HP
  have h_thm_B : C.thm_B := D.thm_B hI.B1_explicit_formula_Weil hI.CERT_log3_interval hI.W_odd_Weil_criterion
  have h_prop_LY : C.prop_LY := D.prop_LY h_thm_B
  have h_prop_absorbL2nogo : C.prop_absorbL2nogo := D.prop_absorbL2nogo
  have h_prop_absorbclosed : C.prop_absorbclosed := D.prop_absorbclosed h_prop_absorbL2nogo
  have h_prop_riggedzeroreq : C.prop_riggedzeroreq := D.prop_riggedzeroreq
  have h_prop_absorb : C.prop_absorb := D.prop_absorb hI.B8_quotient_construction hI.R_RH_GRH
  have h_prop_E : C.prop_E := D.prop_E
  have h_lem_galerkin : C.lem_galerkin := D.lem_galerkin hI.B1_explicit_formula_Weil
  have h_lem_fc : C.lem_fc := D.lem_fc hI.B1_explicit_formula_Weil
  have h_lem_resonantfc : C.lem_resonantfc := D.lem_resonantfc
  have h_cor_resonant10 : C.cor_resonant10 := D.cor_resonant10
  have h_thm_C : C.thm_C := D.thm_C hI.B1_explicit_formula_Weil hI.CERT_Liu_complex_certificate hI.W_odd_Weil_criterion h_lem_fc h_lem_galerkin h_thm_B
  have h_prop_D : C.prop_D := D.prop_D
  have h_prop_wall : C.prop_wall := D.prop_wall
  have h_prop_windowstate : C.prop_windowstate := D.prop_windowstate hI.B5_deBranges_Krein hI.R_RH_GRH h_prop_density
  have h_prop_width : C.prop_width := D.prop_width hI.R_RH_GRH
  have h_thm_width : C.thm_width := D.thm_width h_prop_windowstate h_thm_A
  have h_thm_transfer : C.thm_transfer := D.thm_transfer
  have h_thm_admiss : C.thm_admiss := D.thm_admiss hI.R_RH_GRH h_thm_transfer
  have h_cor_rh : C.cor_rh := D.cor_rh hI.EXT_Zhu hI.R_RH_GRH h_thm_A h_thm_C h_thm_admiss
  have h_prop_shape : C.prop_shape := D.prop_shape h_prop_epstein
  have h_prop_gamow : C.prop_gamow := D.prop_gamow
  have h_prop_jump : C.prop_jump := D.prop_jump h_prop_density
  have h_prop_shapejump : C.prop_shapejump := D.prop_shapejump hI.R_RH_GRH h_prop_jump
  have h_prop_resonancetracking : C.prop_resonancetracking := D.prop_resonancetracking h_prop_shape
  have h_prop_shiftsize : C.prop_shiftsize := D.prop_shiftsize hI.B3_Epstein_scattering hI.R_RH_GRH
  have h_lem_LW : C.lem_LW := D.lem_LW
  have h_prop_contactall : C.prop_contactall := D.prop_contactall hI.EXT_point_interactions h_lem_LW h_prop_shiftsize
  have h_prop_boxtracking : C.prop_boxtracking := D.prop_boxtracking hI.B13_reciprocal_zeta_RH hI.B3_Epstein_scattering hI.EXT_point_interactions hI.R_RH_GRH h_lem_LW
  have h_thm_completion : C.thm_completion := D.thm_completion hI.R_RH_GRH h_prop_beta h_prop_density h_prop_marking h_prop_mirror h_prop_riggedzeroreq h_thm_HP
  have h_prop_bwflow : C.prop_bwflow := D.prop_bwflow
  have h_prop_bwdual : C.prop_bwdual := D.prop_bwdual
  have h_prop_rqaug : C.prop_rqaug := D.prop_rqaug hI.R_RH_GRH h_prop_absorb h_prop_density
  have h_prop_jumpOS : C.prop_jumpOS := D.prop_jumpOS hI.R_RH_GRH
  have h_prop_relativeunique : C.prop_relativeunique := D.prop_relativeunique h_prop_beta h_prop_jumpOS h_prop_mirror
  have h_prop_rigidity : C.prop_rigidity := D.prop_rigidity hI.R_RH_GRH h_prop_jump
  have h_prop_samplinglower : C.prop_samplinglower := D.prop_samplinglower hI.B12_time_band_limiting hI.B2_zero_counting hI.NUM_gap_check hI.R_RH_GRH
  have h_thm_effectiveFeshbach : C.thm_effectiveFeshbach := D.thm_effectiveFeshbach
  have h_prop_string : C.prop_string := D.prop_string hI.B5_deBranges_Krein h_prop_mirror h_thm_HP
  have h_prop_compactshift : C.prop_compactshift := D.prop_compactshift
  have h_prop_firstseg : C.prop_firstseg := D.prop_firstseg hI.B6_Kato_typeB hI.B7_archimedean_positivity h_prop_string h_thm_B
  have h_prop_short : C.prop_short := D.prop_short
  have h_thm_condtransfer : C.thm_condtransfer := D.thm_condtransfer h_thm_transfer
  have h_prop_nogap : C.prop_nogap := D.prop_nogap h_thm_A h_thm_transfer
  have h_prop_HP : C.prop_HP := D.prop_HP
  have h_prop_count : C.prop_count := D.prop_count
  exact ⟨h_prop_epstein, h_prop_lattice, h_cor_latticeprojection, h_lem_splitcount, h_lem_splitdirichletcoeff, h_prop_split, h_prop_level3, h_cor_level3balance, h_prop_orbits, h_prop_mirror, h_prop_beta, h_prop_rotation, h_prop_marking, h_prop_scalefree, h_lem_HPcore, h_prop_arithshift, h_prop_primenolower, h_thm_windowclosure, h_thm_cofinalcore, h_lem_finiteinterp, h_thm_HP, h_prop_density, h_cor_HPfull, h_prop_mult, h_thm_A, h_prop_inequiv, h_cor_leeyang, h_thm_B, h_prop_LY, h_prop_absorbL2nogo, h_prop_absorbclosed, h_prop_riggedzeroreq, h_prop_absorb, h_prop_E, h_lem_galerkin, h_lem_fc, h_lem_resonantfc, h_cor_resonant10, h_thm_C, h_prop_D, h_prop_wall, h_prop_windowstate, h_prop_width, h_thm_width, h_thm_transfer, h_thm_admiss, h_cor_rh, h_prop_shape, h_prop_gamow, h_prop_jump, h_prop_shapejump, h_prop_resonancetracking, h_prop_shiftsize, h_lem_LW, h_prop_contactall, h_prop_boxtracking, h_thm_completion, h_prop_bwflow, h_prop_bwdual, h_prop_rqaug, h_prop_jumpOS, h_prop_relativeunique, h_prop_rigidity, h_prop_samplinglower, h_thm_effectiveFeshbach, h_prop_string, h_prop_compactshift, h_prop_firstseg, h_prop_short, h_thm_condtransfer, h_prop_nogap, h_prop_HP, h_prop_count⟩

end WindowWeil.Paper
