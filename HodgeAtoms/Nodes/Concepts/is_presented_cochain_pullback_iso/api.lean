module

public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
import all HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison

public section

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

/-- Unfolding characterization of `IsPresentedCochainPullbackIso`. -/
theorem isPresentedCochainPullbackIso_iff (f : RingedToposMorphism R S)
    (A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (B : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (j : (ringedToposTotalLeftPullback R S f).obj (DerivedCategory.Q.obj A) ≅
      DerivedCategory.Q.obj B) :
    IsPresentedCochainPullbackIso f A B j ↔
      let F := modulePullback R S f
      letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
      ∃ e : (F.mapHomologicalComplex cochain).obj A ≅ B,
        (ringedToposPullbackCochainComparison R S f).app A ≫ DerivedCategory.Q.map e.hom = j.hom := by
  rfl

end CategoryTheory.Sheaf
