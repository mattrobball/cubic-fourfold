module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_section_zero_chart_eval
import Mathlib.RingTheory.LocalProperties.Basic

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

universe u

/-- If the pulled-back section vanishes at an `A`-point whose tautological submodule contains the coordinate vectors `x` and `y`, then the polynomial restriction to `x + T y` vanishes. -/
@[blueprint "incidence_scheme_section_restriction_section_zero_to_eval"]
theorem incidenceScheme_sectionRestriction_sectionZeroToEval
    {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]
    (hV : 2 ≤ Module.finrank 𝕜 V)
    (d : ℕ)
    (F : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 (Module.Dual 𝕜 V) d)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 V)
    (Fpoly : MvPolynomial ι 𝕜)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F) :
    letI : Module.Finite 𝕜 V := Module.finite_of_finrank_pos (by omega)
    let G := Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)
    let S := Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle 𝕜 V hV
    let hS : Scheme.Modules.isFiniteLocallyFree G S := by
      dsimp only [S, Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle]
      exact (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
        𝕜 V hV _ (fun _ => rfl)).choose_spec.1.choose
    let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf G := ⟨S, hS⟩
    let B := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower G d).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)
    let structureMap := Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)
    let inc : S ⟶ (Scheme.Modules.pullback structureMap).obj
        (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)) :=
      SheafOfModules.Submodule.ι _
    let σ : SheafOfModules.unit G.ringCatSheaf ⟶ B.obj :=
      formSection structureMap V S inc d F hF ≫
        eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj d
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)).symm
    ∀ (A : Type u) [CommRing A] [Algebra 𝕜 A] (x y : ι → A)
      (N : Module.Grassmannian A (A ⊗[𝕜] V) (Module.finrank 𝕜 V - 2)),
      (∑ i, x i ⊗ₜ[𝕜] b i) ∈ N.toSubmodule →
      (∑ i, y i ⊗ₜ[𝕜] b i) ∈ N.toSubmodule →
      (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).map σ = 0 →
        MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 A))
          (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) Fpoly = 0 := by
  intro G S hS E B structureMap inc σ A _ _ x y N hx hy hσ
  have hraw0 :
      (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).map
        (formSection structureMap V S inc d F hF) = 0 := by
    have hmapσ :
        (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).map
          (formSection structureMap V S inc d F hF ≫
            eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj d
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)).symm) = 0 := hσ
    have hcomp := (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).map_comp
      (formSection structureMap V S inc d F hF)
      (eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj d
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)).symm)
    rw [hcomp] at hmapσ
    refine (Iso.cancel_iso_hom_right _ _
      ((Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).mapIso
        (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj d
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)).symm))).1 ?_
    exact hmapσ.trans CategoryTheory.Limits.zero_comp.symm
  ext n
  rw [Polynomial.coeff_zero]
  refine eq_zero_of_localization _ ?_
  intro m hm
  haveI : m.IsMaximal := hm
  haveI : m.IsPrime := hm.isPrime
  set B := Localization.AtPrime m with hBdef
  set f : A →ₐ[𝕜] B := IsScalarTower.toAlgHom 𝕜 A B with hfdef
  obtain ⟨a, s, hsMem, hsNot⟩ :
      ∃ a : Fin (Module.finrank 𝕜 V - 2) → V,
        ∃ s ∈ N.chartLocus (fun i ↦ (1 : A) ⊗ₜ[𝕜] a i), s ∉ m := by
    by_contra hcon
    push Not at hcon
    have hle : (⨆ a : Fin (Module.finrank 𝕜 V - 2) → V,
        N.chartLocus (fun i ↦ (1 : A) ⊗ₜ[𝕜] a i)) ≤ m :=
      iSup_le fun a => hcon a
    rw [Module.Grassmannian.iSup_chartLocus_tmul_eq_top N] at hle
    exact hm.ne_top (eq_top_iff.mpr hle)
  have hunit : IsUnit (f s) :=
    IsLocalization.map_units B (⟨s, hsNot⟩ : m.primeCompl)
  have hmemB : Module.Grassmannian.map f N ∈
      Module.Grassmannian.chart B (fun i ↦ (1 : B) ⊗ₜ[𝕜] a i) := by
    rw [Module.Grassmannian.map_mem_chart_iff]
    refine Ideal.eq_top_of_isUnit_mem _ ?_ hunit
    exact Ideal.mem_map_of_mem f hsMem
  have hxB : (∑ i, f (x i) ⊗ₜ[𝕜] b i) ∈
      (Module.Grassmannian.map f N).toSubmodule := by
    rw [Module.Grassmannian.map_toSubmodule_eq_span]
    refine Submodule.subset_span ⟨∑ i, x i ⊗ₜ[𝕜] b i, hx, ?_⟩
    simp [map_sum, LinearMap.rTensor_tmul]
  have hyB : (∑ i, f (y i) ⊗ₜ[𝕜] b i) ∈
      (Module.Grassmannian.map f N).toSubmodule := by
    rw [Module.Grassmannian.map_toSubmodule_eq_span]
    refine Submodule.subset_span ⟨∑ i, y i ⊗ₜ[𝕜] b i, hy, ?_⟩
    simp [map_sum, LinearMap.rTensor_tmul]
  have hvanB :
      (Scheme.Modules.pullback
        (Module.Grassmannian.toSchemeHom (Module.Grassmannian.map f N))).map
        (formSection structureMap V S inc d F hF) = 0 := by
    have hnat := (Scheme.Modules.pullbackComp
      (Spec.map (CommRingCat.ofHom (f : A →+* B)))
      (Module.Grassmannian.toSchemeHom N)).hom.naturality
      (formSection structureMap V S inc d F hF)
    have hzero :
        ((Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N) ⋙
          Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (f : A →+* B)))).map
          (formSection structureMap V S inc d F hF)) = 0 := by
      show (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (f : A →+* B)))).map
        ((Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).map
          (formSection structureMap V S inc d F hF)) = 0
      rw [hraw0]
      exact (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (f : A →+* B)))).map_zero _ _
    have hmapEq := Module.Grassmannian.toSchemeHom_map f N
    rw [hmapEq]
    refine (Iso.cancel_iso_hom_left
      ((Scheme.Modules.pullbackComp
        (Spec.map (CommRingCat.ofHom (f : A →+* B)))
        (Module.Grassmannian.toSchemeHom N)).app _) _ _).1 ?_
    have hgoal :
        (Scheme.Modules.pullbackComp
          (Spec.map (CommRingCat.ofHom (f : A →+* B)))
          (Module.Grassmannian.toSchemeHom N)).hom.app
          (SheafOfModules.unit G.ringCatSheaf) ≫
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
              Module.Grassmannian.toSchemeHom N)).map
            (formSection structureMap V S inc d F hF) =
          (Scheme.Modules.pullbackComp
            (Spec.map (CommRingCat.ofHom (f : A →+* B)))
            (Module.Grassmannian.toSchemeHom N)).hom.app
            (SheafOfModules.unit G.ringCatSheaf) ≫ 0 := by
      rw [← hnat, hzero]
      simp only [CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
    exact hgoal
  have hchart := incidenceSection_zero_chartEval hV d F hF b Fpoly hFpoly
    (fun i => f (x i)) (fun i => f (y i)) (Module.Grassmannian.map f N)
    hmemB hxB hyB hvanB
  have hPB :
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 B))
          (fun i => Polynomial.C (f (x i)) + Polynomial.C (f (y i)) * Polynomial.X) Fpoly =
        (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 A))
          (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) Fpoly).map
          f.toRingHom := by
    have h := MvPolynomial.map_eval₂Hom (Polynomial.C.comp (algebraMap 𝕜 A))
      (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)
      (Polynomial.mapRingHom (f : A →+* B)) Fpoly
    have hcompEq : (Polynomial.mapRingHom (f : A →+* B)).comp
        (Polynomial.C.comp (algebraMap 𝕜 A)) =
        Polynomial.C.comp (algebraMap 𝕜 B) := by
      ext r
      simp [Polynomial.map_C, f.commutes r]
    have hpoint : ∀ i, Polynomial.mapRingHom (f : A →+* B)
        (Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) =
        Polynomial.C (f (x i)) + Polynomial.C (f (y i)) * Polynomial.X := by
      intro i
      simp
    rw [hcompEq] at h
    simp only [MvPolynomial.coe_eval₂Hom, hpoint] at h
    exact h.symm
  have hcoeff :
      algebraMap A B
        ((MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 A))
          (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) Fpoly).coeff n) =
      (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 B))
        (fun i => Polynomial.C (f (x i)) + Polynomial.C (f (y i)) * Polynomial.X)
        Fpoly).coeff n := by
    rw [hPB, Polynomial.coeff_map]
    rfl
  rw [hcoeff, hchart]
  simp

end HodgeAtoms
