module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Localization.LocallySmall
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- The unbounded derived category of modules on a small ringed site has small Hom types.
One computes morphisms into a K-injective representative in the homotopy category. -/
@[blueprint "derived_sheaf_locally_small"]
theorem derivedSheafLocallySmall
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) :
    let A := SheafOfModules.{u} R
    letI := HasDerivedCategory.standard A
    LocallySmall.{u} (DerivedCategory A) := by
  let M := SheafOfModules.{u} R
  let _ := HasDerivedCategory.standard M
  let Q := DerivedCategory.Q (C := M)
  let _ : Q.EssSurj :=
    Localization.essSurj Q (HomologicalComplex.quasiIso M (ComplexShape.up ℤ))
  constructor
  intro A B
  obtain ⟨I, i, hi, hI⟩ :=
    unbounded_k_injective_replacement C J R (Q.objPreimage B)
  let _ := hi
  let _ := hI
  let eA := (DerivedCategory.quotientCompQhIso M).app (Q.objPreimage A) ≪≫
    Q.objObjPreimageIso A
  let eB := (DerivedCategory.quotientCompQhIso M).app I ≪≫
    (asIso (Q.map i)).symm ≪≫ Q.objObjPreimageIso B
  let e := Equiv.ofBijective _
    (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient M (ComplexShape.up ℤ)).obj (Q.objPreimage A)) I)
  exact small_of_injective (e.trans (eA.homCongr eB)).symm.injective

end HodgeAtoms
