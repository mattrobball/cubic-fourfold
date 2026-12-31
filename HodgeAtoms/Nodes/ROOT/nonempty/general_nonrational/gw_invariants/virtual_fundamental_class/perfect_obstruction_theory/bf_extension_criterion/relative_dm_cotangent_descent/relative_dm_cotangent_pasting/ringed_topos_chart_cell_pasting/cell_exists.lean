module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf

universe w

variable {C C' Cm E E' Em : Type w} [SmallCategory C] [SmallCategory C']
  [SmallCategory Cm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E}
  {M' : GrothendieckTopology E'} {Mm : GrothendieckTopology Em}
  {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
  {Bm : Sheaf Jm CommRingCat.{w}} {TA : Sheaf M CommRingCat.{w}}
  {TB : Sheaf M' CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
  {F : RingedToposMorphism TA RA} {F' : RingedToposMorphism TB RB}
  {Fm : RingedToposMorphism Tm Bm}
  {p : RingedToposMorphism RA RB} {q : RingedToposMorphism TA TB}
  {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
  {q₁ : RingedToposMorphism TA Tm} {q₂ : RingedToposMorphism Tm TB}

set_option backward.isDefEq.respectTransparency false in
/-- Whisker the two inner cells and transport across the vertical factorizations. -/
theorem ringedToposChartCellPastes_exists
    (d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm))
    (d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F'))
    (σP : RingedToposMorphism.Iso p (p₁.comp p₂))
    (σQ : RingedToposMorphism.Iso q (q₁.comp q₂)) :
    ∃ δ : RingedToposMorphism.Iso (F.comp p) (q.comp F'),
      RingedToposChartCellPastes δ d₁ d₂ σP σQ := by
  let a := RingedToposMorphism.associator F p₁ p₂
  let b := RingedToposMorphism.associator q₁ Fm p₂
  let c := RingedToposMorphism.associator q₁ q₂ F'
  refine ⟨(ringedToposCompWhiskerSecondIso F σP).trans <|
    (ringedToposIsoSymm a).trans <|
    (ringedToposCompWhiskerFirstIso d₁ p₂).trans <|
    b.trans <|
    (ringedToposCompWhiskerSecondIso q₁ d₂).trans <|
    (ringedToposIsoSymm c).trans <|
    ringedToposCompWhiskerFirstIso (ringedToposIsoSymm σQ) F', ?_⟩
  have proj {X Y : Type w} [SmallCategory X] [SmallCategory Y]
      {JX : GrothendieckTopology X} {JY : GrothendieckTopology Y}
      {g h : GeometricMorphism JX JY} (e : g.L ≅ h.L) :
      (RingedToposMorphism.geometricIsoFromInverseImage e).alpha = e :=
    (RingedToposMorphism.geometricIsoFromInverseImage_projections e).1
  have ha : a.toGeometricIso.alpha =
      Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L :=
    proj (g := ((F.comp p₁).comp p₂).geometric) (h := (F.comp (p₁.comp p₂)).geometric) _
  have hb : b.toGeometricIso.alpha =
      Functor.associator q₁.geometric.L Fm.geometric.L p₂.geometric.L :=
    proj (g := ((q₁.comp Fm).comp p₂).geometric) (h := (q₁.comp (Fm.comp p₂)).geometric) _
  have hc : c.toGeometricIso.alpha =
      Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L :=
    proj (g := ((q₁.comp q₂).comp F').geometric) (h := (q₁.comp (q₂.comp F')).geometric) _
  rw [ringedToposChartCellPastes_iff]
  simp only [RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha, ha, hb, hc,
    ringedToposCompWhiskerFirstIso_alpha, ringedToposCompWhiskerSecondIso_alpha]

end HodgeAtoms.Stack
