module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism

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

/-- The inverse-image cell of the outer chart square agrees with the two stage cells
pasted using the source factorization and the inverse of the target factorization. -/
@[blueprint "ringed_topos_chart_cell_pasting"]
def RingedToposChartCellPastes
    (δ : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
    (d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm))
    (d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F'))
    (σP : RingedToposMorphism.Iso p (p₁.comp p₂))
    (σQ : RingedToposMorphism.Iso q (q₁.comp q₂)) : Prop :=
  δ.toGeometricIso.alpha =
    Functor.isoWhiskerLeft F.geometric.L σP.toGeometricIso.alpha ≪≫
      (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L).symm ≪≫
      Functor.isoWhiskerRight d₁.toGeometricIso.alpha p₂.geometric.L ≪≫
      Functor.associator q₁.geometric.L Fm.geometric.L p₂.geometric.L ≪≫
      Functor.isoWhiskerLeft q₁.geometric.L d₂.toGeometricIso.alpha ≪≫
      (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L).symm ≪≫
      Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm F'.geometric.L

end HodgeAtoms.Stack
