module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Module.GradedModule.Shift
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.multiplication_by_cubic_graded_module_map
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Oka.AlgebraicGeometry.Modules.LocallyExact
import Mathlib.Tactic.Bound
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.graded_multiplication_sequence
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.toSheaf_shortExact.chart_locally_exact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Opposite TopologicalSpace

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Let `R = ℂ[x₀,…,x₅]`, let `F` be a nonzero homogeneous element of degree `3`, and let
`A = R/(F)` with the quotient grading. For the sheaves `R(-3)~`, `R~` and `A~` on `Proj R` and
the sheaf morphisms `φ_μ : R(-3)~ → R~` and `φ_q : R~ → A~` induced by multiplication by `F`
and by the quotient map, the forgetful functor `SheafOfModules.toSheaf` from `𝒪_{Proj R}`-modules
to sheaves of abelian groups preserves zero morphisms and the left and right homology of the
short complex `φ_μ → φ_q`, and the image complex under it is short exact. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.toSheaf_shortExact"]
theorem toSheaf_shortExact
    (F : R) (hF0 : F ≠ 0) (hF : F ∈ 𝒜 3) :
    have hpiece : (fun d : ℤ => if 0 ≤ d then 𝒜 d.toNat else ⊥) = 𝒜ℤ := by
      funext d
      ext g
      split_ifs with hd
      · constructor
        · intro hg
          exact Int.toNat_of_nonneg hd ▸ standardHomogeneous_mem_integer d.toNat g hg
        · intro hg m hm
          have h := hg hm
          rw [Finsupp.weight_apply] at h ⊢
          simp only [Pi.one_apply, nsmul_one] at h ⊢
          have h' : ((m.sum fun _ c => c : ℕ) : ℤ) = d := by exact_mod_cast h
          exact Nat.cast_injective (h'.trans (Int.toNat_of_nonneg hd).symm)
      · simp only [Submodule.mem_bot]
        constructor
        · rintro rfl
          exact Submodule.zero_mem _
        · intro hg
          ext m
          change g.coeff m = 0
          by_contra hm
          have h := hg hm
          rw [Finsupp.weight_apply] at h
          simp only [Pi.one_apply, nsmul_one] at h
          have hnonneg : (0 : ℤ) ≤ m.sum (fun _ c => (c : ℤ)) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          omega
    have hshift : rMinusThreeGradedModule =
        ((TauCeti.InternalGrading.ofDecomposition 𝒜ℤ).shift (-3)).piece := by
      funext p
      rw [rMinusThreeGradedModule, TauCeti.Graded.shift_apply,
        TauCeti.InternalGrading.shift_piece,
        TauCeti.InternalGrading.ofDecomposition_piece, ← hpiece]
    letI : DirectSum.Decomposition rMinusThreeGradedModule :=
      (hshift.symm ▸
        ((TauCeti.InternalGrading.ofDecomposition 𝒜ℤ).shift (-3)).isInternal).chooseDecomposition
    letI : SetLike.GradedSMul 𝒜ℤ rMinusThreeGradedModule :=
      ⟨fun {i j a b} ha hb => by
        change a * b ∈ rMinusThreeGradedModule (i + j)
        rw [hshift] at hb ⊢
        rw [TauCeti.InternalGrading.shift_piece,
          TauCeti.InternalGrading.ofDecomposition_piece] at hb ⊢
        rw [add_assoc]
        exact SetLike.mul_mem_graded ha hb⟩
    let I : Ideal R := Ideal.span ({F} : Set R)
    let A := R ⧸ I
    let q : R →ₗ[R] A := Submodule.mkQ I
    let 𝓝 : ℤ → Submodule ℂ A := TauCeti.GradedAlgebra.quotientPiece 𝒜ℤ I
    have hIℤ : I.IsHomogeneous 𝒜ℤ :=
      Ideal.homogeneous_span 𝒜ℤ ({F} : Set R) (by
        rintro a ha
        rw [Set.mem_singleton_iff.mp ha]
        exact ⟨(3 : ℕ), standardHomogeneous_mem_integer 3 F hF⟩)
    letI : DirectSum.Decomposition 𝓝 :=
      (TauCeti.GradedAlgebra.isInternal_quotientPiece 𝒜ℤ I hIℤ).chooseDecomposition
    letI : SetLike.GradedSMul 𝒜ℤ 𝓝 :=
      ⟨fun {_ _ _ _} hr hx =>
        TauCeti.GradedAlgebra.mul_mem_quotientPiece 𝒜ℤ I
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜ℤ I hr) hx⟩
    let μ := multiplicationByCubicGradedModuleMap F hF
    let hμ : LinearMap.IsHomogeneous μ.1 rMinusThreeGradedModule 𝒜ℤ 0 :=
      LinearMap.isHomogeneous_def.mpr fun n m hm => by
        have hm' := LinearMap.isHomogeneous_def.mp μ.2 n m hm
        rw [add_zero] at hm' ⊢
        split_ifs at hm' with hn
        · exact Int.toNat_of_nonneg hn ▸ standardHomogeneous_mem_integer n.toNat (μ.1 m) hm'
        · rw [Submodule.mem_bot] at hm'
          rw [hm']
          exact Submodule.zero_mem _
    let hq : LinearMap.IsHomogeneous q 𝒜ℤ 𝓝 0 :=
      LinearMap.isHomogeneous_def.mpr fun p _ hx =>
        (add_zero p).symm ▸ TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜ℤ I hx
    let φ_μ := gradedModuleInducedSheafMorphism rMinusThreeGradedModule 𝒜ℤ μ.1 hμ
    let φ_q := gradedModuleInducedSheafMorphism 𝒜ℤ 𝓝 q hq
    ∃ (hcomp : φ_μ ≫ φ_q = 0),
      ∃ (_hZM : (SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).PreservesZeroMorphisms)
        (_hPLH : (SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).PreservesLeftHomologyOf
          (ShortComplex.mk φ_μ φ_q hcomp))
        (_hPRH : (SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).PreservesRightHomologyOf
          (ShortComplex.mk φ_μ φ_q hcomp)),
        (@ShortComplex.map _ _ _ _ _ _ (ShortComplex.mk φ_μ φ_q hcomp)
          (SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf) _hZM).ShortExact := by
  classical
  -- Rebind the data introduced by the `have` and `let` expressions in the target.
  have hpiece : (fun d : ℤ => if 0 ≤ d then 𝒜 d.toNat else ⊥) = 𝒜ℤ := by
    funext d
    ext g
    split_ifs with hd
    · constructor
      · intro hg
        exact Int.toNat_of_nonneg hd ▸ standardHomogeneous_mem_integer d.toNat g hg
      · intro hg m hm
        have h := hg hm
        rw [Finsupp.weight_apply] at h ⊢
        simp only [Pi.one_apply, nsmul_one] at h ⊢
        have h' : ((m.sum fun _ c => c : ℕ) : ℤ) = d := by exact_mod_cast h
        exact Nat.cast_injective (h'.trans (Int.toNat_of_nonneg hd).symm)
    · simp only [Submodule.mem_bot]
      constructor
      · rintro rfl
        exact Submodule.zero_mem _
      · intro hg
        ext m
        change g.coeff m = 0
        by_contra hm
        have h := hg hm
        rw [Finsupp.weight_apply] at h
        simp only [Pi.one_apply, nsmul_one] at h
        have hnonneg : (0 : ℤ) ≤ m.sum (fun _ c => (c : ℤ)) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        omega
  have hshift : rMinusThreeGradedModule =
      ((TauCeti.InternalGrading.ofDecomposition 𝒜ℤ).shift (-3)).piece := by
    funext p
    rw [rMinusThreeGradedModule, TauCeti.Graded.shift_apply,
      TauCeti.InternalGrading.shift_piece,
      TauCeti.InternalGrading.ofDecomposition_piece, ← hpiece]
  letI : DirectSum.Decomposition rMinusThreeGradedModule :=
    (hshift.symm ▸
      ((TauCeti.InternalGrading.ofDecomposition 𝒜ℤ).shift (-3)).isInternal).chooseDecomposition
  letI : SetLike.GradedSMul 𝒜ℤ rMinusThreeGradedModule :=
    ⟨fun {i j a b} ha hb => by
      change a * b ∈ rMinusThreeGradedModule (i + j)
      rw [hshift] at hb ⊢
      rw [TauCeti.InternalGrading.shift_piece,
        TauCeti.InternalGrading.ofDecomposition_piece] at hb ⊢
      rw [add_assoc]
      exact SetLike.mul_mem_graded ha hb⟩
  let I : Ideal R := Ideal.span ({F} : Set R)
  let A := R ⧸ I
  let q : R →ₗ[R] A := Submodule.mkQ I
  let 𝓝 : ℤ → Submodule ℂ A := TauCeti.GradedAlgebra.quotientPiece 𝒜ℤ I
  have hIℤ : I.IsHomogeneous 𝒜ℤ :=
    Ideal.homogeneous_span 𝒜ℤ ({F} : Set R) (by
      rintro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact ⟨(3 : ℕ), standardHomogeneous_mem_integer 3 F hF⟩)
  letI : DirectSum.Decomposition 𝓝 :=
    (TauCeti.GradedAlgebra.isInternal_quotientPiece 𝒜ℤ I hIℤ).chooseDecomposition
  letI : SetLike.GradedSMul 𝒜ℤ 𝓝 :=
    ⟨fun {_ _ _ _} hr hx =>
      TauCeti.GradedAlgebra.mul_mem_quotientPiece 𝒜ℤ I
        (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜ℤ I hr) hx⟩
  let μ := multiplicationByCubicGradedModuleMap F hF
  let hμ : LinearMap.IsHomogeneous μ.1 rMinusThreeGradedModule 𝒜ℤ 0 :=
    LinearMap.isHomogeneous_def.mpr fun n m hm => by
      have hm' := LinearMap.isHomogeneous_def.mp μ.2 n m hm
      rw [add_zero] at hm' ⊢
      split_ifs at hm' with hn
      · exact Int.toNat_of_nonneg hn ▸ standardHomogeneous_mem_integer n.toNat (μ.1 m) hm'
      · rw [Submodule.mem_bot] at hm'
        rw [hm']
        exact Submodule.zero_mem _
  let hq : LinearMap.IsHomogeneous q 𝒜ℤ 𝓝 0 :=
    LinearMap.isHomogeneous_def.mpr fun p _ hx =>
      (add_zero p).symm ▸ TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜ℤ I hx
  let φ_μ := gradedModuleInducedSheafMorphism rMinusThreeGradedModule 𝒜ℤ μ.1 hμ
  let φ_q := gradedModuleInducedSheafMorphism 𝒜ℤ 𝓝 q hq
  have hqμ : ∀ m : R, q (μ.1 m) = 0 := by
    intro m
    have hmem : μ.1 m ∈ I := by
      have hmul : μ.1 m = F * m := rfl
      rw [hmul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    exact (Submodule.Quotient.mk_eq_zero I).2 hmem
  have hlinearExact : Function.Exact μ.1 q := by
    intro r
    change Ideal.Quotient.mk I r = 0 ↔ ∃ s : R, F * s = r
    exact (graded_multiplication_sequence F hF0
      ((MvPolynomial.mem_homogeneousSubmodule 3 F).mp hF)).2.2.2.1 r
  have hpt : ∀ {M N : Type} [AddCommGroup M] [Module R M] [Module ℂ M]
      [IsScalarTower ℂ R M] [AddCommGroup N] [Module R N] [Module ℂ N]
      [IsScalarTower ℂ R N] (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
      [SetLike.GradedSMul 𝒜ℤ 𝓜] (𝓝 : ℤ → Submodule ℂ N)
      [DirectSum.Decomposition 𝓝] [SetLike.GradedSMul 𝒜ℤ 𝓝] (ψ : M →ₗ[R] N)
      (hψ : LinearMap.IsHomogeneous ψ 𝓜 𝓝 0)
      (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
      (s : (associatedGradedModuleSheafOnProj 𝓜).val.obj U) (y : U.unop),
      ((gradedModuleInducedSheafMorphism 𝓜 𝓝 ψ hψ).val.app U s).1 y =
        LocalizedModule.map
          (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) ψ (s.1 y) := by
    intro M N _ _ _ _ _ _ _ _ 𝓜 _ _ 𝓝 _ _ ψ hψ U s y
    exact (gradedModuleInducedSheafMorphismSectionMap 𝓜 𝓝 ψ hψ U).2.1 s y
  have hcomp : φ_μ ≫ φ_q = 0 := by
    have hzero : ∀ (W : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) (y : W.unop)
        (w : LocalizedModule
          (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) R),
        LocalizedModule.map
          (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) q
          (LocalizedModule.map
            (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) μ.1 w) = 0 := by
      intro W y w
      refine LocalizedModule.induction_on (fun m t => ?_) w
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, hqμ, LocalizedModule.zero_mk]
    have hsec : ∀ (W : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
        (s : (associatedGradedModuleSheafOnProj rMinusThreeGradedModule).val.obj W),
        ((φ_μ ≫ φ_q).val.app W s :
          (associatedGradedModuleSheafOnProj 𝓝).val.obj W) = 0 := by
      intro W s
      apply Subtype.ext
      funext y
      have h1 : ((φ_μ ≫ φ_q).val.app W s).1 y = (φ_q.val.app W (φ_μ.val.app W s)).1 y := rfl
      rw [h1, hpt 𝒜ℤ 𝓝 q hq W _ y, hpt rMinusThreeGradedModule 𝒜ℤ μ.1 hμ W s y]
      exact hzero W y _
    refine SheafOfModules.hom_ext ?_
    refine PresheafOfModules.hom_ext fun W => ?_
    refine ModuleCat.hom_ext ?_
    refine LinearMap.ext fun s => ?_
    rw [hsec W s]
    have e2 : ((ConcreteCategory.hom ((0 :
        (associatedGradedModuleSheafOnProj rMinusThreeGradedModule) ⟶
        (associatedGradedModuleSheafOnProj 𝓝)).val.app W)) s :
        (associatedGradedModuleSheafOnProj 𝓝).val.obj W) = 0 := rfl
    rw [e2]
  have hhom' : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hF
  have hμinj : Function.Injective μ.1 :=
    (graded_multiplication_sequence F hF0 hhom').1
  have hqsurj : Function.Surjective q := Submodule.mkQ_surjective I
  obtain ⟨hmono, hchartLocal⟩ :=
    toSheafShortExactChartLocallyExact
      (𝓜 := rMinusThreeGradedModule) (𝓝 := 𝒜ℤ) (𝒬 := 𝓝)
      μ.1 hμ q hq hμinj hlinearExact hqsurj
  have hlocal : ∀ (x : Proj 𝒜) (V : (Proj 𝒜).Opens), x ∈ V →
      ∃ W : (Proj 𝒜).Opens, W ≤ V ∧ x ∈ W ∧
        (∀ b : Γ(associatedGradedModuleSheafOnProj 𝒜ℤ, W),
          φ_q.app W b = 0 →
            ∃ a : Γ(associatedGradedModuleSheafOnProj rMinusThreeGradedModule, W),
              φ_μ.app W a = b) ∧ Function.Surjective (φ_q.app W) := by
    intro x V hx
    obtain ⟨i, W, hWV, hxW, _hWchart, hex, hsurj⟩ := hchartLocal x V hx
    exact ⟨W, hWV, hxW, hex, hsurj⟩
  refine ⟨hcomp, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · infer_instance
  · have hS : (ShortComplex.mk φ_μ φ_q hcomp).ShortExact := by
      letI : Mono φ_μ := hmono
      exact AlgebraicGeometry.Scheme.Modules.shortExact_of_locally_exact
        (ShortComplex.mk φ_μ φ_q hcomp) hlocal
    exact TauCeti.SheafOfModules.shortExact_map_toSheaf hS

end HodgeAtoms
