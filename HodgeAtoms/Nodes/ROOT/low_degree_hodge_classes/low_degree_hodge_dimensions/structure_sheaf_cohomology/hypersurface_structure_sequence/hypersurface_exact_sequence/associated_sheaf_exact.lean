module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.graded_multiplication_sequence
public import TauCeti.Algebra.Module.GradedModule.Shift
import Mathlib.Topology.Sheaves.LocallySurjective
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.toSheaf_shortExact
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.multiplication_by_cubic_graded_module_map
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Tactic.Bound
import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite TopologicalSpace

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Let `R = ℂ[x₀,x₁,x₂,x₃,x₄,x₅]` with its total-degree grading, let `F` be a nonzero
homogeneous element of degree `3`, let `A = R/(F)` with the quotient grading, and let
`P = Proj(R)`. Write `R(-3)_n = R_{n-3}`, let `μ_F : R(-3) → R` be multiplication by `F`,
and let `q : R → A` be the quotient map. For a `ℤ`-graded `R`-module `M`, write `M~` for
its associated quasi-coherent `𝒪_P`-module. The sheafification of this specific graded
quotient sequence is exact: `0 → (R(-3))~ --μ_F~--> R~ --q~--> A~ → 0`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact"]
theorem associated_sheaf_exact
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
    ∃ hcomp : φ_μ ≫ φ_q = 0,
      (ShortComplex.mk φ_μ φ_q hcomp).ShortExact := by
  classical
  -- Re-bind the data of the statement (the `let`s live in the goal term).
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
  -- The map `q ∘ μ` vanishes: `μ.1 m = F * m` and `F * m ∈ (F)`.
  have hqμ : ∀ m : R, q (μ.1 m) = 0 := by
    intro m
    have hmem : μ.1 m ∈ I := by
      have hmul : μ.1 m = F * m := rfl
      rw [hmul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    exact (Submodule.Quotient.mk_eq_zero I).2 hmem
  -- The induced sheaf morphisms act pointwise by the localized maps.
  have hpt : ∀ {M N : Type} [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
      [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
      (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜] [SetLike.GradedSMul 𝒜ℤ 𝓜]
      (𝓝 : ℤ → Submodule ℂ N) [DirectSum.Decomposition 𝓝] [SetLike.GradedSMul 𝒜ℤ 𝓝]
      (ψ : M →ₗ[R] N) (hψ : LinearMap.IsHomogeneous ψ 𝓜 𝓝 0)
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
  refine ⟨hcomp, ?_⟩
  -- The short exactness of the complex of sheaves of modules.
  have hhom' : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hF
  have hμinj : Function.Injective (μ.1 : R → R) :=
    fun a b hab =>
      (graded_multiplication_sequence F hF0 hhom').1
        (show F * a = F * b from hab)
  have hmono : Mono φ_μ := by
    apply (SheafOfModules.forget _).mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    intro W s t hst
    apply Subtype.ext
    funext y
    have h1 := hpt rMinusThreeGradedModule 𝒜ℤ μ.1 hμ W s y
    have h2 := hpt rMinusThreeGradedModule 𝒜ℤ μ.1 hμ W t y
    have h3 : (φ_μ.val.app W s).1 y = (φ_μ.val.app W t).1 y := by
      have h3' : ((φ_μ.val.app W) s :
          (associatedGradedModuleSheafOnProj 𝒜ℤ).val.obj W) =
        ((φ_μ.val.app W) t) := hst
      rw [h3']
    rw [h1, h2] at h3
    exact (LocalizedModule.map_injective
      (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) μ.1 hμinj) h3
  have hepi : Epi φ_q := by
    -- local representations of sections of the target sheaf
    have hrep : ∀ (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
        (t : (associatedGradedModuleSheafOnProj 𝓝).val.obj U) (x : U.unop),
        ∃ (V : Opens (ProjectiveSpectrum.top 𝒜)) (_ : x.1 ∈ V) (k : V ⟶ U.unop)
          (j : ℕ) (c : A) (u : R), c ∈ 𝓝 (j : ℤ) ∧ u ∈ 𝒜 j ∧
          ∃ hu : ∀ y : V, u ∉ y.1.asHomogeneousIdeal,
          ∀ y : V, t.1 (k y) = LocalizedModule.mk c ⟨u, hu y⟩ := by
      intro U t x
      obtain ⟨V, hxV, k, W⟩ := t.2 x
      obtain ⟨j, c, u, hc, hu, hu', hval⟩ := W
      exact ⟨V, hxV, k, j, c, u, hc, hu, hu', hval⟩
    have hab : Epi ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ_q) := by
      refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp ?_
      refine (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).2 ?_
      intro x g
      obtain ⟨U, hxU, t, rfl⟩ :=
        TopCat.Presheaf.exists_germ_eq
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj
            (associatedGradedModuleSheafOnProj 𝓝)).1 g
      let t' : (associatedGradedModuleSheafOnProj 𝓝).val.obj (Opposite.op U) := t
      obtain ⟨V, hxV, k, j, c, u, hc, hu, hu', hval⟩ :=
        hrep (Opposite.op U) t' ⟨x, hxU⟩
      obtain ⟨r, hr, hqr⟩ :=
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜ℤ I).mp hc
      let sV : (associatedGradedModuleSheafOnProj 𝒜ℤ).val.obj (Opposite.op V) :=
        ⟨fun y : V => LocalizedModule.mk r
            (⟨u, hu' y⟩ : @Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime),
          fun x' => ⟨V, x'.2, 𝟙 V, ⟨j, r, u, hr, hu, hu', fun y => rfl⟩⟩⟩
      have key : ∀ (s : (associatedGradedModuleSheafOnProj 𝒜ℤ).val.obj (Opposite.op V))
          (y : ↥V),
          ((ConcreteCategory.hom (φ_q.val.app (Opposite.op V))) s).1 y =
            LocalizedModule.map
              (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) q (s.1 y) :=
        fun s y => hpt 𝒜ℤ 𝓝 q hq (Opposite.op V) s y
      have hbridge :
          ((ConcreteCategory.hom
              (((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ_q).hom.app (Opposite.op V)))
            sV :
            (associatedGradedModuleSheafOnProj 𝓝).val.obj (Opposite.op V)) =
        ((φ_q.val.app (Opposite.op V)) sV) := rfl
      have hSec : ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ_q).hom.app
          (Opposite.op V) sV =
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj
            (associatedGradedModuleSheafOnProj 𝓝)).1.map
            (k.op) t' := by
        apply Subtype.ext
        funext y
        rw [hbridge, key sV y]
        have hsVval : Subtype.val sV y = LocalizedModule.mk r
            (⟨u, hu' y⟩ : @Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) := rfl
        have hqr2 : q r = c := hqr
        rw [hsVval, LocalizedModule.map_mk, hqr2]
        have hrest : ((ConcreteCategory.hom
              (((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj
                (associatedGradedModuleSheafOnProj 𝓝)).obj.map
                (k.op)) t').1 y :
            LocalizedModule
              (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) A) =
          t'.1 (k y) := rfl
        rw [hrest]
        exact (hval y).symm
      refine
        ⟨TopCat.Presheaf.germ
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj
            (associatedGradedModuleSheafOnProj 𝒜ℤ)).1 V x hxV sV, ?_⟩
      have hgerm : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ_q).hom)
          (TopCat.Presheaf.germ
            ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj
              (associatedGradedModuleSheafOnProj 𝒜ℤ)).1 V x hxV sV) =
        TopCat.Presheaf.germ
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj
            (associatedGradedModuleSheafOnProj 𝓝)).1 V x hxV
          (((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ_q).hom.app (Opposite.op V) sV) :=
        TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ_q).hom sV
      have hgg : TopCat.Presheaf.germ
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj
            (associatedGradedModuleSheafOnProj 𝓝)).1 U x hxU =
        TopCat.Presheaf.germ
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj
            (associatedGradedModuleSheafOnProj 𝓝)).1 U x (k.le hxV) := by
        congr 1
      rw [hgerm, hSec, hgg]
      exact TopCat.Presheaf.germ_res_apply
        ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj
          (associatedGradedModuleSheafOnProj 𝓝)).1 k x hxV t'
    refine ⟨?_⟩
    intro K w z hwz
    apply (SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map_injective
    have h1 : ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ_q) ≫
        ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map w) =
      ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ_q) ≫
        ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map z) :=
      (Functor.map_comp _ _ _).symm.trans
        ((congrArg (SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map hwz).trans
          (Functor.map_comp _ _ _))
    exact (cancel_epi ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ_q)).mp h1
  have hexact : (ShortComplex.mk φ_μ φ_q hcomp).Exact := by
    let FAb : (Proj 𝒜).Modules ⥤ Sheaf (Opens.grothendieckTopology (Proj 𝒜)) AddCommGrpCat :=
      SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf
    haveI hZM : FAb.PreservesZeroMorphisms :=
      ⟨fun X Y => rfl⟩
    obtain ⟨_, hZM2, hPLH2, hPRH2, hAbSE⟩ :=
      toSheaf_shortExact F hF0 hF
    have hAbExact : ((ShortComplex.mk φ_μ φ_q hcomp).map FAb).Exact :=
      hAbSE.exact
    haveI hcompF : (SheafOfModules.forget (Proj 𝒜).ringCatSheaf ⋙
        PresheafOfModules.toPresheaf (Proj 𝒜).ringCatSheaf.obj).Faithful :=
      Functor.Faithful.comp
        (SheafOfModules.forget (Proj 𝒜).ringCatSheaf)
        (PresheafOfModules.toPresheaf (Proj 𝒜).ringCatSheaf.obj)
    haveI hFaithful : FAb.Faithful :=
      @Functor.Faithful.of_comp_iso _ _ _ _ _ _ _ _ _ hcompF
        (SheafOfModules.toSheafCompSheafToPresheafIso (Proj 𝒜).ringCatSheaf)
    exact @ShortComplex.exact_map_iff_of_faithful _ _ _ _ _ _
      (ShortComplex.mk φ_μ φ_q hcomp) _ FAb hZM2 hPLH2 hPRH2 hFaithful
      |>.mp hAbExact
  exact ShortComplex.ShortExact.mk' hexact hmono hepi

end HodgeAtoms
