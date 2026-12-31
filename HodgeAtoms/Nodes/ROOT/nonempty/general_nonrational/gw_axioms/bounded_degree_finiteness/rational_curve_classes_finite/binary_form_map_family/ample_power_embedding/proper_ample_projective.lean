module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Hironaka.Scheme.ProjectiveBundle.Defs
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.top_chart_isomorphism

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- A proper scheme over a field with an ample invertible sheaf is Grothendieck projective
(EGA II, 4.5.10). -/
@[blueprint "proper_ample_projective"]
theorem properAmpleGrothendieckProjective
    {K : Type u} [Field K] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) [IsProper f]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (hA : IsAmple Y A) :
    IsGrothendieckProjective f := by
  classical
  obtain ⟨d, -, ht⟩ := A.exists_common_power_nonvanishing_cover hA
  choose t hxt hta using ht
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨T, hcover⟩ :=
    (A.objTensorPow d).obj.exists_finset_iSup_nonvanishingLocus_eq_top t hxt
  let s (x : T) : Γ((A.objTensorPow d).obj, ⊤) := t x.1
  let c : K →+* Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom
  have hc : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = f := by
    change Y.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) = f
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have : IsProper (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)) := hc ▸ inferInstance
  obtain ⟨N, -, K', hK', t', hu, himm⟩ :=
    (A.objTensorPow d).exists_isImmersion_of_isAffineOpen s c (fun x => hta x.1) hcover
  let M := (A.objTensorPow d).objTensorPow N
  let u := (A.objTensorPow d).augmentedTensorPowSections s N t'
  let p := M.projectiveMap u c hu
  have : IsClosedImmersion p := M.isClosedImmersion_projectiveMap u c hu
  have hp : p ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule _ K) = f :=
    (M.projectiveMap_toSpecCoeff u c hu).trans hc
  let ι : Type u := T ⊕ Σ i : T, K' i
  let Z : Scheme.{u} := Spec (.of K)
  let E := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent Z).obj
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free Z ι)
  let F : Z.Modules := E.obj
  have hqcoh : F.IsQuasicoherent := E.property
  have hft : SheafOfModules.IsFiniteType.{u} F :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree _
  let : Fintype ι := Fintype.ofFinite ι
  let b : Module.Basis ι Γ(Z, ⊤) Γ(F, ⊤) :=
    TauCeti.SheafOfModules.freeBasis (R := Z.sheaf) ι (op ⊤)
  let gamma : Γ(Z, ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  let E_poly := MvPolynomial.mapEquiv ι gamma.symm
  let f_poly : MvPolynomial.homogeneousSubmodule ι K →+*ᵍ
      MvPolynomial.homogeneousSubmodule ι Γ(Z, ⊤) :=
    ⟨E_poly.toRingHom, fun h => MvPolynomial.IsHomogeneous.map h gamma.symm.toRingHom⟩
  let g_poly : MvPolynomial.homogeneousSubmodule ι Γ(Z, ⊤) →+*ᵍ
      MvPolynomial.homogeneousSubmodule ι K :=
    ⟨E_poly.symm.toRingHom, fun h => MvPolynomial.IsHomogeneous.map h gamma.toRingHom⟩
  let polyIso : Proj (MvPolynomial.homogeneousSubmodule ι K) ≅
      Proj (MvPolynomial.homogeneousSubmodule ι Γ(Z, ⊤)) :=
    Proj.mapIso g_poly f_poly E_poly.symm_apply_apply E_poly.apply_symm_apply
  let e_sym := SymmetricAlgebra.equivMvPolynomial b
  let f_sym : SymmetricAlgebra.grading Γ(Z, ⊤) Γ(F, ⊤) →+*ᵍ
      MvPolynomial.homogeneousSubmodule ι Γ(Z, ⊤) :=
    ⟨e_sym.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff Γ(Z, ⊤) Γ(F, ⊤) b _ _).2 h⟩
  let g_sym : MvPolynomial.homogeneousSubmodule ι Γ(Z, ⊤) →+*ᵍ
      SymmetricAlgebra.grading Γ(Z, ⊤) Γ(F, ⊤) :=
    ⟨e_sym.symm.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff Γ(Z, ⊤) Γ(F, ⊤) b _ _).1
        (by simpa [e_sym, ← MvPolynomial.mem_homogeneousSubmodule] using h)⟩
  let basisIso : Proj (MvPolynomial.homogeneousSubmodule ι Γ(Z, ⊤)) ≅
      affineProjectiveBundle Γ(Z, ⊤) Γ(F, ⊤) :=
    Proj.mapIso f_sym g_sym e_sym.apply_symm_apply e_sym.symm_apply_apply
  let topU : Z.affineOpens := ⟨⊤, isAffineOpen_top Z⟩
  have : IsIso (colimit.ι (projectiveBundleGluingData F).functor topU) :=
    HodgeAtoms.projectiveBundle_topChart_isIso Z F
  let topIso := asIso (colimit.ι (projectiveBundleGluingData F).functor topU)
  let seed : Proj (MvPolynomial.homogeneousSubmodule ι K) ≅ F.projectiveBundle :=
    polyIso ≪≫ basisIso ≪≫ topIso
  have hseed : seed.hom ≫ F.projectiveBundleπ =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι K) := by
    have htop_pi :
        topIso.hom ≫ F.projectiveBundleπ =
          affineProjectiveBundle.π Γ(Z, ⊤) Γ(F, ⊤) ≫
            (isAffineOpen_top Z).isoSpec.inv ≫ (⊤ : Z.Opens).ι :=
      ((projectiveBundleGluingData F).ι_toBase topU).trans
        (Category.assoc _ _ _)
    have hbasis_pi :
        basisIso.hom ≫ affineProjectiveBundle.π Γ(Z, ⊤) Γ(F, ⊤) =
          Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι Γ(Z, ⊤)) := by
      dsimp only [basisIso, affineProjectiveBundle.π]
      erw [Proj.mapIso_hom]
      rw [AlgebraicGeometry.Proj.map_toSpecZero_assoc, Proj.toSpecCoeff_def,
        ← Spec.map_comp]
      congr 1
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      apply Subtype.ext
      change e_sym (algebraMap Γ(Z, ⊤) (SymmetricAlgebra Γ(Z, ⊤) Γ(F, ⊤)) r) =
        algebraMap Γ(Z, ⊤) (MvPolynomial ι Γ(Z, ⊤)) r
      exact e_sym.commutes r
    have hspec_top :
        (isAffineOpen_top Z).isoSpec.inv ≫ (⊤ : Z.Opens).ι =
          Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
      change (isAffineOpen_top Z).fromSpec = Spec.map (Scheme.ΓSpecIso (.of K)).inv
      rw [IsAffineOpen.fromSpec_top, ← cancel_epi Z.isoSpec.hom, Iso.hom_inv_id]
      exact (toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of K)).symm
    have hpoly : polyIso.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι Γ(Z, ⊤)) ≫
        Spec.map (Scheme.ΓSpecIso (.of K)).inv =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι K) := by
      dsimp only [polyIso]
      erw [Proj.mapIso_hom]
      rw [← Category.assoc, Proj.map_toSpecCoeff_polynomial,
        Category.assoc, ← Spec.map_comp]
      rw [show (Scheme.ΓSpecIso (.of K)).inv ≫ _ = 𝟙 (CommRingCat.of K) by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        change MvPolynomial.constantCoeff
          (MvPolynomial.map (gamma.symm.symm : Γ(Z, ⊤) →+* K) (MvPolynomial.C (gamma.symm r))) = r
        rw [MvPolynomial.map_C, MvPolynomial.constantCoeff_C]
        exact gamma.apply_symm_apply r, Spec.map_id, Category.comp_id]
    calc
      seed.hom ≫ F.projectiveBundleπ
        = polyIso.hom ≫ basisIso.hom ≫ (topIso.hom ≫ F.projectiveBundleπ) :=
            (Category.assoc _ _ _).trans (congrArg (polyIso.hom ≫ ·) (Category.assoc _ _ _))
      _ = polyIso.hom ≫ (basisIso.hom ≫ affineProjectiveBundle.π Γ(Z, ⊤) Γ(F, ⊤)) ≫
            ((isAffineOpen_top Z).isoSpec.inv ≫ (⊤ : Z.Opens).ι) :=
            congrArg (polyIso.hom ≫ ·)
              ((congrArg (basisIso.hom ≫ ·) htop_pi).trans (Category.assoc _ _ _).symm)
      _ = polyIso.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι Γ(Z, ⊤)) ≫
            Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
            rw [hbasis_pi, hspec_top]
      _ = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι K) := hpoly
  refine ⟨⟨F, hqcoh, hft, p ≫ seed.hom, inferInstance, ?_⟩⟩
  rw [Category.assoc, hseed, hp]

end HodgeAtoms
