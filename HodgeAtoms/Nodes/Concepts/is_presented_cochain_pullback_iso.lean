module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

local notation "cochain" => ComplexShape.up ℤ

/-- For a morphism `f` of small ringed topoi, an isomorphism `j : Lf* Q(A) ≅ Q(B)` in the
derived category is presented by a cochain-level pullback isomorphism when there exists an
isomorphism `e : f* A ≅ B` of cochain complexes such that the canonical derived-to-degreewise
pullback cochain comparison at `A` followed by `Q(e)` equals `j`. -/
@[blueprint "is_presented_cochain_pullback_iso"]
def IsPresentedCochainPullbackIso (f : RingedToposMorphism R S)
    (A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (B : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (j : (ringedToposTotalLeftPullback R S f).obj (DerivedCategory.Q.obj A) ≅
      DerivedCategory.Q.obj B) : Prop :=
  let F := modulePullback R S f
  letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  ∃ e : (F.mapHomologicalComplex cochain).obj A ≅ B,
    (ringedToposPullbackCochainComparison R S f).app A ≫ DerivedCategory.Q.map e.hom = j.hom

end CategoryTheory.Sheaf
