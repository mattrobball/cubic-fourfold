module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_functor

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

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R),
with J.HasSheafCompose (forget₂ CommRingCat RingCat),
HasWeakSheafify J AddCommGrpCat, J.WEqualsLocallyBijective AddCommGrpCat,
K.HasSheafCompose (forget₂ CommRingCat RingCat),
HasWeakSheafify K AddCommGrpCat, and K.WEqualsLocallyBijective AddCommGrpCat,
the degree-n component for flat-term K-flat cochain complexes X and Y is the
cochain tensor comparison map induced on each direct-sum summand p + q = n
by the ordinary pullback tensor comparison map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app"]
noncomputable def flatKFlatCochainPullbackMuApp
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (X Y : (ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))).FullSubcategory)
    (n : ℤ) :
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
    (((flatKFlatCochainPullback R S φ).obj X ⊗
      (flatKFlatCochainPullback R S φ).obj Y).obj).X n ⟶
      (((flatKFlatCochainPullback R S φ).obj (X ⊗ Y)).obj).X n :=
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
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  HomologicalComplex.mapBifunctorDesc (fun p q h =>
    Functor.LaxMonoidal.μ (modulePullback R S φ) (X.obj.X p) (Y.obj.X q) ≫
      (modulePullback R S φ).map (HomologicalComplex.ιTensorObj X.obj Y.obj p q n h))

end CategoryTheory.Sheaf
