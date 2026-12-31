module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import TauCeti.RingTheory.ReesAlgebra.Extended
import HodgeAtoms.Nodes.«def».chow.deformation_space.api
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.extended_rees_scalar_comparison
import TauCeti.AlgebraicGeometry.RelativeSpec.Basic

public section
universe u
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Opposite Ideal.extendedReesAlgebra
open scoped TensorProduct
variable {X : Scheme.{u}}

/-- Over an affine open `U`, the deformation space is the spectrum of the extended Rees algebra of
the ideal of sections over `U`, and its parameter is the parameter of that algebra. -/
theorem Scheme.IdealSheafData.exists_deformationSpace_chart (I : X.IdealSheafData)
    (U : X.affineOpens) :
    ∃ c : Spec (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra) ⟶
        (Scheme.IdealSheafData.deformationSpace I).left,
      IsPullback c
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) ↥(I.ideal U).extendedReesAlgebra)))
        ((Scheme.IdealSheafData.deformationSpace I).hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X))
        U.2.fromSpec ∧
      ∀ i, (c ≫ (Scheme.IdealSheafData.deformationSpace I).hom).appTop (AffineSpace.coord X i) =
        (Scheme.ΓSpecIso (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra)).inv
          (tInv (I.ideal U)) := by
  let W : X.AffineZariskiSite := ⟨U.1, U.2⟩
  let H := Scheme.IdealSheafData.extReesStructureMap_coequifibered I
  let d := Scheme.AffineZariskiSite.relativeGluingData H
  let J := I.ideal U
  let E := extendedReesAlgebra.invertEquiv J
  let φ : CommRingCat.of (extendedReesAlgebra J) ≅ CommRingCat.of ↥J.extendedReesAlgebra :=
    E.toRingEquiv.toCommRingCatIso
  let c0 : Spec (CommRingCat.of (extendedReesAlgebra J)) ⟶
      (Scheme.IdealSheafData.deformationSpace I).left := d.cover.f W
  have hb : (Scheme.IdealSheafData.deformationSpace I).hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X) =
      d.toBase := Scheme.IdealSheafData.deformationSpace_base I
  have h0 : IsPullback c0
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (extendedReesAlgebra J))) ≫
        U.2.isoSpec.inv) d.toBase U.1.ι :=
    (Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover H W).flip
  have hφ : CommRingCat.ofHom (algebraMap Γ(X, U.1) (extendedReesAlgebra J)) ≫ φ.hom =
      CommRingCat.ofHom (algebraMap Γ(X, U.1) ↥J.extendedReesAlgebra) :=
    CommRingCat.hom_ext (RingHom.ext fun x => E.commutes x)
  refine ⟨Spec.map φ.hom ≫ c0, ?_, ?_⟩
  · rw [hb]
    refine h0.of_iso (Scheme.Spec.mapIso φ.op).symm (Iso.refl _) U.2.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [← Spec.map_comp_assoc]
    · rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← hφ, Spec.map_comp]
      simp [← Spec.map_comp_assoc]
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc (IsAffineOpen.isoSpec U.2) U.1.ι).symm
  · intro i
    rw [AffineSpace.coord, ← AffineSpace.toSpecMvPolyIntEquiv_comp, Category.assoc, Category.assoc]
    have hp : c0 ≫ (Scheme.IdealSheafData.deformationSpace I).hom ≫
        AffineSpace.toSpecMvPoly PUnit.{u + 1} X =
          Spec.map (Scheme.IdealSheafData.extReesParam I W) :=
      Scheme.IdealSheafData.deformationSpace_chart_parameter I W
    rw [hp]
    erw [← Spec.map_comp]
    rw [AffineSpace.toSpecMvPolyIntEquiv_apply, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    refine congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of J.extendedReesAlgebra)).inv z) ?_
    let t : extendedReesAlgebra J :=
      (Scheme.IdealSheafData.extReesParam I W).hom (MvPolynomial.X i)
    change E t = tInv J
    apply Subtype.ext
    have ht : (t : LaurentPolynomial Γ(X, U.1)) = LaurentPolynomial.T 1 :=
      Scheme.IdealSheafData.extReesParam_X I W i
    simpa only [Subalgebra.val_apply, ht, LaurentPolynomial.invert_T, coe_tInv] using
      extendedReesAlgebra.invertEquiv_apply J t

/-- For a flat ring map `R ⟶ S` and an ideal `I` of `R`, the extended Rees algebra of `I S` is the
base change of the extended Rees algebra of `I`, compatibly with the parameters. -/
theorem exists_extendedRees_isPullback {R S : CommRingCat.{u}} (φ : R ⟶ S) (hφ : φ.hom.Flat)
    (I : Ideal R) (J : Ideal S) (hJ : J = I.map φ.hom) :
    ∃ k : CommRingCat.of ↥I.extendedReesAlgebra ⟶ CommRingCat.of ↥J.extendedReesAlgebra,
      IsPullback (Spec.map k) (Spec.map (CommRingCat.ofHom (algebraMap S ↥J.extendedReesAlgebra)))
        (Spec.map (CommRingCat.ofHom (algebraMap R ↥I.extendedReesAlgebra))) (Spec.map φ) ∧
      k (tInv I) = tInv J := by
  subst hJ
  let : Algebra R S := φ.hom.toAlgebra
  have hfl : Module.Flat R S := hφ
  obtain ⟨f, hft, hfs, hfi⟩ := extendedRees_scalarComparison I S
  let e := (AlgEquiv.ofBijective f ⟨hfi hfl, hfs⟩).toRingEquiv.toCommRingCatIso
  let r : CommRingCat.of ↥I.extendedReesAlgebra ⟶ CommRingCat.of (S ⊗[R] I.extendedReesAlgebra) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have hp : IsPullback (Spec.map r)
      (Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] I.extendedReesAlgebra))))
      (Spec.map (CommRingCat.ofHom (algebraMap R I.extendedReesAlgebra)))
      (Spec.map φ) :=
    (CommRingCat.isPushout_tensorProduct R S I.extendedReesAlgebra).op.map Scheme.Spec
  refine ⟨r ≫ e.hom, ?_, hft⟩
  refine hp.of_iso (Scheme.Spec.mapIso e.op).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [← Spec.map_comp]
  · have : CommRingCat.ofHom (algebraMap S (S ⊗[R] I.extendedReesAlgebra)) ≫ e.hom =
        CommRingCat.ofHom (algebraMap S ↥(I.map φ.hom).extendedReesAlgebra) :=
      CommRingCat.hom_ext (RingHom.ext fun x => f.commutes x)
    rw [← this]
    simp [← Spec.map_comp]
  · simp
  · simp

end HodgeAtoms
