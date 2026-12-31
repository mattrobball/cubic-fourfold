module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_comm

public section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R) and flat-term K-flat cochain complexes X and Y over R, the tensor comparison morphism (flatKFlatCochainPullback R S φ).obj X ⊗ (flatKFlatCochainPullback R S φ).obj Y ⟶ (flatKFlatCochainPullback R S φ).obj (X ⊗ Y) is induced by the ordinary pullback tensor comparison map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu"]
noncomputable def flatKFlatCochainPullbackMu
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (X Y : (ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))).FullSubcategory) :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    (flatKFlatCochainPullback R S φ).obj X ⊗
      (flatKFlatCochainPullback R S φ).obj Y ⟶
      (flatKFlatCochainPullback R S φ).obj (X ⊗ Y) :=
  let PcR := ObjectProperty.inverseImage
    (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
      CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
    (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
  let PcS := ObjectProperty.inverseImage
    (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
      CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
    (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
  letI : PcR.IsMonoidal := private_decl% (flat_kflat_monoidal_closure R)
  letI : PcS.IsMonoidal := private_decl% (flat_kflat_monoidal_closure S)
  ObjectProperty.homMk
    { f := flatKFlatCochainPullbackMuApp R S φ X Y
      comm' := private flatKFlatCochainPullbackMuComm R S φ X Y }

end CategoryTheory.Sheaf
