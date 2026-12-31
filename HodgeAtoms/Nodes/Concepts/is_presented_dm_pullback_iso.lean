module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D E : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} E]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
local notation "cochain" => ComplexShape.up ℤ

/-- For morphisms `f` and `g` of small ringed topoi with the same source, an isomorphism `j`
between the derived pullbacks of complexes `A` and `B` is presented when both comparisons from
derived to degreewise pullback are invertible and `j` is induced through them by an isomorphism
between the degreewise pullback complexes themselves. -/
@[blueprint "is_presented_dm_pullback_iso"]
def IsPresentedPullbackIso (f : RingedToposMorphism R T) (g : RingedToposMorphism S T)
    (A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (B : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (j : (ringedToposTotalLeftPullback R T f).obj (DerivedCategory.Q.obj A) ≅
      (ringedToposTotalLeftPullback S T g).obj (DerivedCategory.Q.obj B)) : Prop :=
  let F := modulePullback R T f
  let G := modulePullback S T g
  letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R T f).choose
  letI : G.Additive := (modulePullback_preserves_kflat_and_quasi_iso S T g).choose
  let a := (ringedToposPullbackCochainComparison R T f).app A
  let b := (ringedToposPullbackCochainComparison S T g).app B
  IsIso a ∧ IsIso b ∧
    ∃ e : (F.mapHomologicalComplex cochain).obj A ≅ (G.mapHomologicalComplex cochain).obj B,
      a ≫ DerivedCategory.Q.map e.hom = j.hom ≫ b

end CategoryTheory.Sheaf
