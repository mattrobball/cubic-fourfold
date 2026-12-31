module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting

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

/-- Unfold the pasting condition into the equation of inverse-image isomorphisms. -/
theorem ringedToposChartCellPastes_iff
    (δ : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
    (d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm))
    (d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F'))
    (σP : RingedToposMorphism.Iso p (p₁.comp p₂))
    (σQ : RingedToposMorphism.Iso q (q₁.comp q₂)) :
    RingedToposChartCellPastes δ d₁ d₂ σP σQ ↔
    δ.toGeometricIso.alpha =
    Functor.isoWhiskerLeft F.geometric.L σP.toGeometricIso.alpha ≪≫
      (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L).symm ≪≫
      Functor.isoWhiskerRight d₁.toGeometricIso.alpha p₂.geometric.L ≪≫
      Functor.associator q₁.geometric.L Fm.geometric.L p₂.geometric.L ≪≫
      Functor.isoWhiskerLeft q₁.geometric.L d₂.toGeometricIso.alpha ≪≫
      (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L).symm ≪≫
      Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm F'.geometric.L := by
  rfl

end HodgeAtoms.Stack
