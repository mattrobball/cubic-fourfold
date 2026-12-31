module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1
public import Mathlib.Algebra.Homology.Homotopy
import StacksFrontier.Homology.TwoTermComplex.DeterminantFunctor
import Mathlib.LinearAlgebra.Contraction
import TauCeti.RingTheory.PicardGroup.Contraction
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1.data_leaf2

/-!
# Module-isolated bridge from `StacksFrontier.Homology.TwoTermComplex.DeterminantFunctor`

Bridges Stacks 0FJM (`TwoTermDeterminant.det` and `TwoTermDeterminant.detPresentationIso_det_map`)
to `HodgeAtoms.affineTwoTermDetIso` for constant-rank two-term finite-projective complexes.
-/

open CategoryTheory
open scoped TensorProduct

universe u

namespace HodgeAtoms.DataLeaf3Bridge

attribute [local instance] HasDerivedCategory.standard

/-- For a finite projective module of constant rank `r`, `ProjectiveDeterminant.submodule`
coincides with `⋀[A]^r M` inside `ExteriorAlgebra A M`. -/
private theorem constRank_submodule_eq {A : Type u} [CommRing A]
    {M : Type u} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M]
    {r : ℕ} (hM : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) M p = r) :
    Stacks.ProjectiveDeterminant.submodule (R := A) (M := M) = ⋀[A]^r M := by
  have hr_locus : Stacks.ProjectiveDeterminant.rankLocus (R := A) M r =
      (PrimeSpectrum.basicOpen (1 : A) : Set (PrimeSpectrum A)) := by
    ext p
    simp [Stacks.ProjectiveDeterminant.rankLocus, hM p]
  have hr_idem : Stacks.ProjectiveDeterminant.rankIdempotent (R := A) (M := M) r = 1 := by
    have hspec := Classical.choose_spec
      (PrimeSpectrum.existsUnique_idempotent_basicOpen_eq_of_isClopen
        (Stacks.ProjectiveDeterminant.rankLocus_isClopen (R := A) (M := M) r))
    exact (hspec.2 1 ⟨IsIdempotentElem.one, hr_locus⟩).symm
  have hcomp_eq : Stacks.ProjectiveDeterminant.component (R := A) (M := M) r = ⋀[A]^r M := by
    change (⋀[A]^r M).map (Stacks.ProjectiveDeterminant.rankIdempotent (R := A) (M := M) r •
      LinearMap.id) = ⋀[A]^r M
    rw [hr_idem, one_smul, Submodule.map_id]
  have hcomp_ne : ∀ n : ℕ, n ≠ r →
      Stacks.ProjectiveDeterminant.component (R := A) (M := M) n = ⊥ := by
    intro n hn
    have hne_locus : Stacks.ProjectiveDeterminant.rankLocus (R := A) M n = ∅ := by
      ext p
      simp [Stacks.ProjectiveDeterminant.rankLocus, hM p, hn.symm]
    have hn_idem : Stacks.ProjectiveDeterminant.rankIdempotent (R := A) (M := M) n = 0 :=
      Stacks.ProjectiveDeterminant.rankIdempotent_eq_zero_of_rankLocus_eq_empty hne_locus
    change (⋀[A]^n M).map (Stacks.ProjectiveDeterminant.rankIdempotent (R := A) (M := M) n •
      LinearMap.id) = ⊥
    rw [hn_idem, zero_smul]
    exact Submodule.map_zero _
  apply le_antisymm
  · change ⨆ n, Stacks.ProjectiveDeterminant.component (R := A) (M := M) n ≤ ⋀[A]^r M
    refine iSup_le fun n => ?_
    by_cases hnr : n = r
    · subst hnr; exact hcomp_eq.le
    · rw [hcomp_ne n hnr]; exact bot_le
  · rw [← hcomp_eq]
    exact Stacks.ProjectiveDeterminant.component_le_submodule r

/-- Canonical identification `⋀[A]^r M ≃ₗ[A] ProjectiveDeterminant.module` for constant rank `r`. -/
private noncomputable def constRankEquiv {A : Type u} [CommRing A]
    {M : Type u} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M]
    {r : ℕ} (hM : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) M p = r) :
    (⋀[A]^r M) ≃ₗ[A] Stacks.ProjectiveDeterminant.module (R := A) (M := M) :=
  LinearEquiv.ofEq _ _ (constRank_submodule_eq hM).symm

/-- Canonical identification of `HodgeAtoms`'s tensor determinant with `TwoTermComplex.determinantLine`. -/
private noncomputable def detBridge {A : Type u} [CommRing A]
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁) :
    letI := hK.finite₁
    letI := hK.projective₁
    letI := hK.finite₀
    letI := hK.projective₀
    (⋀[A]^k₀ (K.X 0)) ⊗[A] Module.Dual A (⋀[A]^k₁ (K.X (-1))) ≃ₗ[A]
      Stacks.TwoTermComplex.determinantLine (K.d (-1) 0).hom := by
  letI := hK.finite₁
  letI := hK.projective₁
  letI := hK.finite₀
  letI := hK.projective₀
  letI := exteriorPower.invertible_of_rankAtStalk_eq hK.rank₁
  letI : Module.Finite A (⋀[A]^k₁ (K.X (-1))) := inferInstance
  letI : Module.Projective A (⋀[A]^k₁ (K.X (-1))) := inferInstance
  exact (TensorProduct.comm A (⋀[A]^k₀ (K.X 0)) (Module.Dual A (⋀[A]^k₁ (K.X (-1))))).trans
    ((dualTensorHomEquiv A (⋀[A]^k₁ (K.X (-1))) (⋀[A]^k₀ (K.X 0))).trans
      (LinearEquiv.arrowCongr (constRankEquiv hK.rank₁) (constRankEquiv hK.rank₀)))

private theorem detBridge_tmul_apply {A : Type u} [CommRing A]
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
    (u : ⋀[A]^k₀ (K.X 0)) (ψ : Module.Dual A (⋀[A]^k₁ (K.X (-1))))
    (y : letI := hK.finite₁; letI := hK.projective₁; Stacks.ProjectiveDeterminant.module (R := A) (M := K.X (-1))) :
    letI := hK.finite₁
    letI := hK.projective₁
    letI := hK.finite₀
    letI := hK.projective₀
    detBridge hK (u ⊗ₜ[A] ψ) y =
      ψ ((constRankEquiv hK.rank₁).symm y) • constRankEquiv hK.rank₀ u := by
  letI := hK.finite₁
  letI := hK.projective₁
  letI := hK.finite₀
  letI := hK.projective₀
  simp [detBridge]

/-- Package a `HasTwoTermProjectiveRanks` complex as a `TwoTermDeterminant.PerfectTwoTermComplex`. -/
private noncomputable abbrev toPerfect {A : Type u} [CommRing A]
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁) :
    Stacks.TwoTermDeterminant.PerfectTwoTermComplex A :=
  have hge : K.IsStrictlyGE (-1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact ModuleCat.isZero_iff_subsingleton.mpr (hK.support i (by omega) (by omega))
  have hle : K.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact ModuleCat.isZero_iff_subsingleton.mpr (hK.support i (by omega) (by omega))
  have hfin : ∀ i : ℤ, Module.Finite A (K.X i) := fun i => by
    by_cases h₁ : i = -1
    · subst h₁; exact hK.finite₁
    · by_cases h₀ : i = 0
      · subst h₀; exact hK.finite₀
      · have : Subsingleton (K.X i) := hK.support i h₁ h₀
        exact ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩
  have hproj : ∀ i : ℤ, Module.Projective A (K.X i) := fun i => by
    by_cases h₁ : i = -1
    · subst h₁; exact hK.projective₁
    · by_cases h₀ : i = 0
      · subst h₀; exact hK.projective₀
      · have : Subsingleton (K.X i) := hK.support i h₁ h₀
        exact Module.Projective.of_split (0 : K.X i →ₗ[A] A) (0 : A →ₗ[A] K.X i)
          (by ext x; exact Subsingleton.elim _ _)
  ⟨DerivedCategory.Q.obj K,
    ⟨⟨K, -1, 0, hge, hle, hfin, hproj, ⟨Iso.refl _⟩⟩,
     ⟨K, fun i => by let := hproj i; exact Module.Flat.of_projective, hge, hle, ⟨Iso.refl _⟩⟩⟩⟩

/-- Canonical `TwoTermPresentation` of `toPerfect hK` by `K` itself. -/
private noncomputable abbrev toPres {A : Type u} [CommRing A]
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁) :
    Stacks.TwoTermDeterminant.TwoTermPresentation (toPerfect hK).obj where
  complex := K
  finite i := by
    by_cases h₁ : i = -1
    · subst h₁; exact hK.finite₁
    · by_cases h₀ : i = 0
      · subst h₀; exact hK.finite₀
      · have : Subsingleton (K.X i) := hK.support i h₁ h₀
        exact ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩
  projective i := by
    by_cases h₁ : i = -1
    · subst h₁; exact hK.projective₁
    · by_cases h₀ : i = 0
      · subst h₀; exact hK.projective₀
      · have : Subsingleton (K.X i) := hK.support i h₁ h₀
        exact Module.Projective.of_split (0 : K.X i →ₗ[A] A) (0 : A →ₗ[A] K.X i)
          (by ext x; exact Subsingleton.elim _ _)
  strictlyGE := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact ModuleCat.isZero_iff_subsingleton.mpr (hK.support i (by omega) (by omega))
  strictlyLE := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact ModuleCat.isZero_iff_subsingleton.mpr (hK.support i (by omega) (by omega))
  iso := Iso.refl _

/-- For an invertible module `L` (in particular rank 1), `α x₀ • x = α x • x₀`. -/
private theorem invertible_dual_smul_comm {A : Type u} [CommRing A]
    {L : Type u} [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (α : Module.Dual A L) (x x₀ : L) :
    α x₀ • x = α x • x₀ :=
  Module.Invertible.apply_smul_comm α x₀ x

/-- Coercion of `exteriorPower.map` into `ExteriorAlgebra` is `ExteriorAlgebra.map`. -/
private theorem coe_exteriorPower_map {A : Type u} [CommRing A]
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (n : ℕ) (f : M →ₗ[A] N) (x : ⋀[A]^n M) :
    ((exteriorPower.map n f x : ⋀[A]^n N) : ExteriorAlgebra A N) =
      ExteriorAlgebra.map f (x : ExteriorAlgebra A M) := by
  have hx : x ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n : (Fin n → M) → ⋀[A]^n M)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x₁ x₂ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul r x₁ _ h₁ => simp [h₁]
  | mem x₁ hx₁ =>
    rcases hx₁ with ⟨v, rfl⟩
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
      map_list_prod, List.map_ofFn]
    congr 1
    ext i
    simp [ExteriorAlgebra.map]
    rfl

/-- Convert a `QuasiIso` between constant-rank two-term complexes to `TwoTermComplex.Hom.IsQuasiIso`. -/
private theorem twoTerm_isQuasiIso_of_quasiIso {A : Type u} [CommRing A]
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
    (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f] :
    ((toPres hK).hom (toPres hL) f).IsQuasiIso := by
  have hq1 := (CochainComplex.moduleCat_quasiIsoAt_iff f (-1)).mp
    (inferInstance : QuasiIsoAt f (-1))
  have hq0 := (CochainComplex.moduleCat_quasiIsoAt_iff f 0).mp
    (inferInstance : QuasiIsoAt f 0)
  have hKm2 : Subsingleton (K.X (-1 - 1)) := hK.support (-1 - 1) (by omega) (by omega)
  have hLm2 : Subsingleton (L.X (-1 - 1)) := hL.support (-1 - 1) (by omega) (by omega)
  have hK1 : Subsingleton (K.X (0 + 1)) := hK.support (0 + 1) (by omega) (by omega)
  have hL1 : Subsingleton (L.X (0 + 1)) := hL.support (0 + 1) (by omega) (by omega)
  constructor
  · constructor
    · intro x y hxy
      apply Subtype.ext
      have hsub : (K.d (-1) 0).hom (x.1 - y.1) = 0 := by
        rw [(K.d (-1) 0).hom.map_sub, LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2, sub_self]
      have hf0 : (f.f (-1)).hom (x.1 - y.1) = 0 := by
        rw [(f.f (-1)).hom.map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      obtain ⟨a, ha⟩ := hq1.2 (x.1 - y.1) (by simpa using hsub) 0 (by simp [hf0])
      have ha0 : a = 0 := Subsingleton.elim _ _
      exact sub_eq_zero.mp (by simpa [ha0] using ha.symm)
    · intro y
      obtain ⟨x, hx, b, hb⟩ := hq1.1 y.1 (by simpa using LinearMap.mem_ker.mp y.2)
      have hb0 : b = 0 := Subsingleton.elim _ _
      refine ⟨⟨x, LinearMap.mem_ker.mpr (by simpa using hx)⟩, Subtype.ext ?_⟩
      change (f.f (-1)).hom x = y.1
      exact (sub_eq_zero.mp (by simpa [hb0] using hb.symm)).symm
  · constructor
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      rw [Submodule.Quotient.eq]
      have hdiff : ((toPres hK).hom (toPres hL) f).hZero (Submodule.Quotient.mk (x - y)) = 0 := by
        rw [Submodule.Quotient.mk_sub, ((toPres hK).hom (toPres hL) f).hZero.map_sub, hxy, sub_self]
      change Submodule.Quotient.mk ((f.f 0).hom (x - y)) = 0 at hdiff
      rw [Submodule.Quotient.mk_eq_zero] at hdiff
      obtain ⟨b, hb⟩ := hdiff
      have hidx : (0 : ℤ) - 1 = -1 := by norm_num
      let b' : L.X (0 - 1) := hidx.symm ▸ b
      obtain ⟨a, ha⟩ := hq0.2 (x - y) (Subsingleton.elim _ _) b' (by simpa [b', hidx] using hb)
      exact ⟨hidx ▸ a, by simpa [hidx] using ha⟩
    · intro y
      induction y using Submodule.Quotient.induction_on with | H y =>
      obtain ⟨x, _, b, hb⟩ := hq0.1 y (Subsingleton.elim _ _)
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      change Submodule.Quotient.mk ((f.f 0).hom x) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      have hidx : (0 : ℤ) - 1 = -1 := by norm_num
      refine ⟨-(hidx ▸ b), ?_⟩
      have hb' : (L.d (-1) 0).hom (hidx ▸ b) = y - (f.f 0).hom x := by simpa [hidx] using hb
      rw [(L.d (-1) 0).hom.map_neg, hb', neg_sub]

/-- For a degreewise-surjective quasi-isomorphism `f : K ⟶ L`, `TwoTermComplex.determinantEquivOfSurjectiveQuasiIso`
corresponds under `detBridge` to `HodgeAtoms.affineSurjectiveTwoTermDetIso`. -/
private theorem detBridge_surjective_eq {A : Type u} [CommRing A]
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
    (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [hf : QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom) :
    letI := hK.finite₁
    letI := hK.projective₁
    letI := hK.finite₀
    letI := hK.projective₀
    letI := hL.finite₁
    letI := hL.projective₁
    letI := hL.finite₀
    letI := hL.projective₀
    let g : Stacks.TwoTermComplex.Hom (K.d (-1) 0).hom (L.d (-1) 0).hom :=
      (toPres hK).hom (toPres hL) f
    let hs : g.IsDegreewiseSurjective := ⟨hs₁, hs₀⟩
    let hq : g.IsQuasiIso := twoTerm_isQuasiIso_of_quasiIso hK hL f
    letI := Stacks.TwoTermComplex.kernel_finite g.neg hs.1
    letI := Stacks.TwoTermComplex.kernel_projective g.neg hs.1
    letI := Stacks.TwoTermComplex.kernel_finite g.zero hs.2
    letI := Stacks.TwoTermComplex.kernel_projective g.zero hs.2
    (detBridge hK).symm.trans
      ((HodgeAtoms.affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁).trans (detBridge hL)) =
      (Stacks.TwoTermComplex.determinantEquivOfSurjectiveQuasiIso
        (K.d (-1) 0).hom (L.d (-1) 0).hom g hs hq).equiv := by
  dsimp only
  let := hK.finite₁
  let := hK.projective₁
  let := hK.finite₀
  let := hK.projective₀
  let := hL.finite₁
  let := hL.projective₁
  let := hL.finite₀
  let := hL.projective₀
  by_cases hA : Subsingleton A
  · have : Subsingleton (ExteriorAlgebra A (L.X 0)) := Module.subsingleton A _
    ext φ y
    exact Subsingleton.elim _ _
  let : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  set g : Stacks.TwoTermComplex.Hom (K.d (-1) 0).hom (L.d (-1) 0).hom := (toPres hK).hom (toPres hL) f
  set hs : g.IsDegreewiseSurjective := ⟨hs₁, hs₀⟩
  have hq : g.IsQuasiIso := twoTerm_isQuasiIso_of_quasiIso hK hL f
  let := Stacks.TwoTermComplex.kernel_finite g.neg hs.1
  let := Stacks.TwoTermComplex.kernel_projective g.neg hs.1
  let := Stacks.TwoTermComplex.kernel_finite g.zero hs.2
  let := Stacks.TwoTermComplex.kernel_projective g.zero hs.2
  -- Use the uniqueness characterization of `determinantEquivOfSurjectiveQuasiIso`
  set data := Stacks.TwoTermComplex.determinantEquivOfSurjectiveQuasiIso
    (K.d (-1) 0).hom (L.d (-1) 0).hom g hs hq
  apply data.unique
  -- Unpack the kernel rank `m` and short exact sequences from `affineSurjectiveTwoTermKernel`
  let M := LinearMap.ker (f.f (-1)).hom
  have hker := HodgeAtoms.affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
  letI : Module.Finite A M := hker.1
  letI : Module.Projective A M := hker.2.1
  let m := Classical.choose hker.2.2.2.2
  obtain ⟨hk₀, hk₁, hm⟩ := Classical.choose_spec hker.2.2.2.2
  letI := exteriorPower.invertible_of_rankAtStalk_eq hm
  letI := exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
  let w₀ := HodgeAtoms.sesDetIso hm hL.rank₀ ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom
    hker.2.2.1 hker.2.2.2.1 hs₀
  let w₁ := HodgeAtoms.sesDetIso hm hL.rank₁ M.subtype (f.f (-1)).hom Subtype.val_injective
    (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
  let cast₀ : (⋀[A]^k₀ (K.X 0)) ≃ₗ[A] (⋀[A]^(m + l₀) (K.X 0)) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n => (⋀[A]^n (K.X 0))) hk₀.symm)
  let cast₁ : (⋀[A]^(m + l₁) (K.X (-1))) ≃ₗ[A] (⋀[A]^k₁ (K.X (-1))) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n => (⋀[A]^n (K.X (-1)))) hk₁)
  -- Compare `kernelDeterminantEquiv g.neg` with `w₁`
  have hkn : ∀ (x : ⋀[A]^m M) (y : ⋀[A]^l₁ (L.X (-1))),
      Stacks.TwoTermComplex.kernelDeterminantEquiv g.neg hs.1
        (constRankEquiv hm x ⊗ₜ[A] constRankEquiv hL.rank₁ y) =
      constRankEquiv hK.rank₁ (cast₁ (w₁ (x ⊗ₜ[A] y))) := by
    intro x y
    apply Subtype.ext
    -- Both coercions into `ExteriorAlgebra A (K.X (-1))` agree with `ExteriorAlgebra.map M.subtype x * ExteriorAlgebra.map s y`
    let s := Classical.choose ((f.f (-1)).hom.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hs₁))
    have hs_eq : (f.f (-1)).hom.comp s = LinearMap.id :=
      Classical.choose_spec ((f.f (-1)).hom.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.2 hs₁))
    have hlift : ExteriorAlgebra.map g.neg (ExteriorAlgebra.map s (y : ExteriorAlgebra A (L.X (-1)))) =
        (y : ExteriorAlgebra A (L.X (-1))) := by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      change ExteriorAlgebra.map ((f.f (-1)).hom.comp s) _ = _
      rw [hs_eq, ExteriorAlgebra.map_id]
      rfl
    have hLHS := (Stacks.ProjectiveDeterminant.determinantTensorDeterminantEquiv_of_exact
      (LinearMap.ker g.neg).subtype g.neg (LinearMap.ker g.neg).injective_subtype
      g.neg.exact_subtype_ker_map hs.1).property
      (Stacks.TwoTermComplex.determinantAnnihilatorEquiv (constRankEquiv hm x))
      (Stacks.TwoTermComplex.determinantAnnihilatorEquiv (constRankEquiv hL.rank₁ y))
      (ExteriorAlgebra.map s (y : ExteriorAlgebra A (L.X (-1)))) hlift
    have hLHS' : ((Stacks.TwoTermComplex.kernelDeterminantEquiv g.neg hs.1
        (constRankEquiv hm x ⊗ₜ[A] constRankEquiv hL.rank₁ y) :
        Stacks.ProjectiveDeterminant.module (R := A) (M := K.X (-1))) : ExteriorAlgebra A (K.X (-1))) =
        ExteriorAlgebra.map M.subtype (x : ExteriorAlgebra A M) *
          ExteriorAlgebra.map s (y : ExteriorAlgebra A (L.X (-1))) := hLHS
    have hRHS' : ((constRankEquiv hK.rank₁ (cast₁ (w₁ (x ⊗ₜ[A] y))) :
        Stacks.ProjectiveDeterminant.module (R := A) (M := K.X (-1))) : ExteriorAlgebra A (K.X (-1))) =
        ExteriorAlgebra.map M.subtype (x : ExteriorAlgebra A M) *
          ExteriorAlgebra.map s (y : ExteriorAlgebra A (L.X (-1))) := by
      change ((w₁ (x ⊗ₜ[A] y) : ⋀[A]^(m + l₁) (K.X (-1))) : ExteriorAlgebra A (K.X (-1))) = _
      change ((exteriorPower.wedge A (K.X (-1)) m l₁ (exteriorPower.map m M.subtype x)
        (exteriorPower.map l₁ s y)) : ExteriorAlgebra A (K.X (-1))) = _
      rw [exteriorPower.coe_wedge, coe_exteriorPower_map, coe_exteriorPower_map]
    exact hLHS'.trans hRHS'.symm
  -- Compare `kernelDeterminantEquiv g.zero ∘ (ddet ⊗ id)` with `w₀`
  have hkz : ∀ (x : ⋀[A]^m M) (z : ⋀[A]^l₀ (L.X 0)),
      Stacks.TwoTermComplex.kernelDeterminantEquiv g.zero hs.2
        (Stacks.ProjectiveDeterminant.map data.kernelRankZero g.kernelDifferential (constRankEquiv hm x) ⊗ₜ[A]
          constRankEquiv hL.rank₀ z) =
      constRankEquiv hK.rank₀ (cast₀.symm (w₀ (x ⊗ₜ[A] z))) := by
    intro x z
    apply Subtype.ext
    let s := Classical.choose ((f.f 0).hom.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hs₀))
    have hs_eq : (f.f 0).hom.comp s = LinearMap.id :=
      Classical.choose_spec ((f.f 0).hom.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.2 hs₀))
    have hlift : ExteriorAlgebra.map g.zero (ExteriorAlgebra.map s (z : ExteriorAlgebra A (L.X 0))) =
        (z : ExteriorAlgebra A (L.X 0)) := by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      change ExteriorAlgebra.map ((f.f 0).hom.comp s) _ = _
      rw [hs_eq, ExteriorAlgebra.map_id]
      rfl
    have hLHS := (Stacks.ProjectiveDeterminant.determinantTensorDeterminantEquiv_of_exact
      (LinearMap.ker g.zero).subtype g.zero (LinearMap.ker g.zero).injective_subtype
      g.zero.exact_subtype_ker_map hs.2).property
      (Stacks.TwoTermComplex.determinantAnnihilatorEquiv
        (Stacks.ProjectiveDeterminant.map data.kernelRankZero g.kernelDifferential (constRankEquiv hm x)))
      (Stacks.TwoTermComplex.determinantAnnihilatorEquiv (constRankEquiv hL.rank₀ z))
      (ExteriorAlgebra.map s (z : ExteriorAlgebra A (L.X 0))) hlift
    have hLHS' : ((Stacks.TwoTermComplex.kernelDeterminantEquiv g.zero hs.2
        (Stacks.ProjectiveDeterminant.map data.kernelRankZero g.kernelDifferential (constRankEquiv hm x) ⊗ₜ[A]
          constRankEquiv hL.rank₀ z) :
        Stacks.ProjectiveDeterminant.module (R := A) (M := K.X 0)) : ExteriorAlgebra A (K.X 0)) =
        ExteriorAlgebra.map ((K.d (-1) 0).hom.comp M.subtype) (x : ExteriorAlgebra A M) *
          ExteriorAlgebra.map s (z : ExteriorAlgebra A (L.X 0)) := by
      refine hLHS.trans ?_
      congr 1
      change ((ExteriorAlgebra.map (LinearMap.ker g.zero).subtype).comp
        (ExteriorAlgebra.map g.kernelDifferential)) (x : ExteriorAlgebra A M) = _
      rw [ExteriorAlgebra.map_comp_map]
      rfl
    have hRHS' : ((constRankEquiv hK.rank₀ (cast₀.symm (w₀ (x ⊗ₜ[A] z))) :
        Stacks.ProjectiveDeterminant.module (R := A) (M := K.X 0)) : ExteriorAlgebra A (K.X 0)) =
        ExteriorAlgebra.map ((K.d (-1) 0).hom.comp M.subtype) (x : ExteriorAlgebra A M) *
          ExteriorAlgebra.map s (z : ExteriorAlgebra A (L.X 0)) := by
      change ((w₀ (x ⊗ₜ[A] z) : ⋀[A]^(m + l₀) (K.X 0)) : ExteriorAlgebra A (K.X 0)) = _
      change ((exteriorPower.wedge A (K.X 0) m l₀
        (exteriorPower.map m ((K.d (-1) 0).hom.comp M.subtype) x)
        (exteriorPower.map l₀ s z)) : ExteriorAlgebra A (K.X 0)) = _
      rw [exteriorPower.coe_wedge, coe_exteriorPower_map, coe_exteriorPower_map]
    exact hLHS'.trans hRHS'.symm
  -- Now verify the characterizing equation on all `φ`, `x`, `y`
  intro φ x' y'
  -- Express `x'` and `y'` in `⋀^m M` and `⋀^l₁ L_{-1}`
  let x : ⋀[A]^m M := (constRankEquiv hm).symm x'
  let y : ⋀[A]^l₁ (L.X (-1)) := (constRankEquiv hL.rank₁).symm y'
  have hx' : constRankEquiv hm x = x' := (constRankEquiv hm).apply_symm_apply x'
  have hy' : constRankEquiv hL.rank₁ y = y' := (constRankEquiv hL.rank₁).apply_symm_apply y'
  rw [← hx', ← hy']
  -- Reduce `φ` to pure tensors `detBridge hK (cast₀.symm (w₀ (x₀ ⊗ₜ z₀)) ⊗ₜ ψ)`
  set eψ : Module.Dual A (⋀[A]^k₁ (K.X (-1))) ≃ₗ[A]
      Module.Dual A (⋀[A]^m M) ⊗[A] Module.Dual A (⋀[A]^l₁ (L.X (-1))) :=
    cast₁.dualMap.trans (w₁.dualMap.trans
      (TensorProduct.dualDistribEquiv A (⋀[A]^m M) (⋀[A]^l₁ (L.X (-1)))).symm)
  set eTot : ((⋀[A]^m M) ⊗[A] (⋀[A]^l₀ (L.X 0))) ⊗[A]
      (Module.Dual A (⋀[A]^m M) ⊗[A] Module.Dual A (⋀[A]^l₁ (L.X (-1)))) ≃ₗ[A]
      Stacks.TwoTermComplex.determinantLine (K.d (-1) 0).hom :=
    (TensorProduct.congr (w₀.trans cast₀.symm) eψ.symm).trans (detBridge hK)
  have hφ : φ = eTot (eTot.symm φ) := (eTot.apply_symm_apply φ).symm
  rw [hφ]
  generalize eTot.symm φ = t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ ht₁ ht₂ =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, ht₁, ht₂]
  | tmul u v =>
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, TensorProduct.tmul_add,
        hu₁, hu₂]
    | tmul x₀ z₀ =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hv₁, hv₂]
      | tmul α β =>
        -- Compute LHS: evaluate `affineSurjectiveTwoTermDetIso` on `(cast₀.symm (w₀ (x₀ ⊗ₜ z₀))) ⊗ₜ (eψ.symm (α ⊗ₜ β))`
        have hsurj_eval : HodgeAtoms.affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁
            ((cast₀.symm (w₀ (x₀ ⊗ₜ[A] z₀))) ⊗ₜ[A] (eψ.symm (α ⊗ₜ[A] β))) =
            (α x₀) • (z₀ ⊗ₜ[A] β) :=
          HodgeAtoms.affineSurjectiveTwoTermDetIso_tmul hK hL f hs₀ hs₁ x₀ z₀ α β
        have hLHS_apply : ((detBridge hK).symm.trans
            ((HodgeAtoms.affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁).trans (detBridge hL)))
            (eTot ((x₀ ⊗ₜ[A] z₀) ⊗ₜ[A] (α ⊗ₜ[A] β))) (constRankEquiv hL.rank₁ y) =
            (α x₀ * β y) • constRankEquiv hL.rank₀ z₀ := by
          have heTot : (detBridge hK).symm (eTot ((x₀ ⊗ₜ[A] z₀) ⊗ₜ[A] (α ⊗ₜ[A] β))) =
              (cast₀.symm (w₀ (x₀ ⊗ₜ[A] z₀))) ⊗ₜ[A] (eψ.symm (α ⊗ₜ[A] β)) := by
            simp [eTot]
          rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, heTot, hsurj_eval,
            map_smul, LinearMap.smul_apply, detBridge_tmul_apply,
            LinearEquiv.symm_apply_apply, smul_smul]
        rw [hLHS_apply, TensorProduct.tmul_smul, map_smul]
        change (α x₀ * β y) • Stacks.TwoTermComplex.kernelDeterminantEquiv g.zero hs.2
          (Stacks.ProjectiveDeterminant.map data.kernelRankZero g.kernelDifferential (constRankEquiv hm x) ⊗ₜ[A]
            constRankEquiv hL.rank₀ z₀) = _
        rw [hkz x z₀]
        -- Compute RHS: `eTot (...) (kn (x ⊗ₜ y))`
        rw [hkn x y]
        have hψ_eval : (eψ.symm (α ⊗ₜ[A] β)) (cast₁ (w₁ (x ⊗ₜ[A] y))) = α x * β y := by
          have h1 : eψ (eψ.symm (α ⊗ₜ[A] β)) = α ⊗ₜ[A] β := eψ.apply_symm_apply _
          have h2 := congrArg (TensorProduct.dualDistribEquiv A (⋀[A]^m M) (⋀[A]^l₁ (L.X (-1)))) h1
          rw [LinearEquiv.apply_symm_apply] at h2
          have h3 := LinearMap.congr_fun h2 (x ⊗ₜ[A] y)
          have h4 : (eψ.symm (α ⊗ₜ[A] β)) (cast₁ (w₁ (x ⊗ₜ[A] y))) = β y * α x := by
            simpa [eψ, TensorProduct.dualDistribEquiv, TensorProduct.dualDistrib_apply] using h3
          rw [h4, mul_comm]
        have hRHS_apply : eTot ((x₀ ⊗ₜ[A] z₀) ⊗ₜ[A] (α ⊗ₜ[A] β))
            (constRankEquiv hK.rank₁ (cast₁ (w₁ (x ⊗ₜ[A] y)))) =
            (α x * β y) • constRankEquiv hK.rank₀ (cast₀.symm (w₀ (x₀ ⊗ₜ[A] z₀))) := by
          change detBridge hK ((cast₀.symm (w₀ (x₀ ⊗ₜ[A] z₀))) ⊗ₜ[A] (eψ.symm (α ⊗ₜ[A] β)))
            (constRankEquiv hK.rank₁ (cast₁ (w₁ (x ⊗ₜ[A] y)))) = _
          rw [detBridge_tmul_apply, LinearEquiv.symm_apply_apply, hψ_eval]
        rw [hRHS_apply]
        -- Compare `(α x₀ * β y) • w₀ (x ⊗ₜ z₀)` with `(α x * β y) • w₀ (x₀ ⊗ₜ z₀)`
        have hinner : α x₀ • w₀ (x ⊗ₜ[A] z₀) = α x • w₀ (x₀ ⊗ₜ[A] z₀) := by
          rw [← map_smul, ← map_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
            invertible_dual_smul_comm α x x₀]
        have hinner' : α x₀ • constRankEquiv hK.rank₀ (cast₀.symm (w₀ (x ⊗ₜ[A] z₀))) =
            α x • constRankEquiv hK.rank₀ (cast₀.symm (w₀ (x₀ ⊗ₜ[A] z₀))) := by
          calc α x₀ • constRankEquiv hK.rank₀ (cast₀.symm (w₀ (x ⊗ₜ[A] z₀)))
              = constRankEquiv hK.rank₀ (cast₀.symm (α x₀ • w₀ (x ⊗ₜ[A] z₀))) := by
                rw [map_smul, map_smul]
            _ = constRankEquiv hK.rank₀ (cast₀.symm (α x • w₀ (x₀ ⊗ₜ[A] z₀))) := by
                rw [hinner]
            _ = α x • constRankEquiv hK.rank₀ (cast₀.symm (w₀ (x₀ ⊗ₜ[A] z₀))) := by
                rw [map_smul, map_smul]
        rw [mul_comm (α x₀), mul_comm (α x), mul_smul, mul_smul, hinner']

/-- Stacks 0FJM (`TwoTermDeterminant.det`) gives a complete, roof-compatible, homotopy-invariant,
functorial determinant assignment for constant-rank two-term finite-projective complexes. -/
public theorem affineTwoTermDetIso_stacks_coherence (A : Type u) [CommRing A] :
    let C := CochainComplex (ModuleCat.{u} A) ℤ
    let det (K : C) (r₀ r₁ : ℕ) :=
      (⋀[A]^r₀ (K.X 0)) ⊗[A] Module.Dual A (⋀[A]^r₁ (K.X (-1)))
    let ranks := @HodgeAtoms.HasTwoTermProjectiveRanks A _
    ∃ D : ∀ {K L : C} {k₀ k₁ l₀ l₁ : ℕ},
      ranks K k₀ k₁ → ranks L l₀ l₁ → (f : K ⟶ L) → QuasiIso f →
      det K k₀ k₁ ≃ₗ[A] det L l₀ l₁,
      (∀ {K L T : C} {k₀ k₁ l₀ l₁ t₀ t₁ : ℕ}
        (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁) (hT : ranks T t₀ t₁)
        (f : K ⟶ L) (hf : QuasiIso f)
        (b : T ⟶ K) (c : T ⟶ L) [QuasiIso b] [QuasiIso c]
        (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
        (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom),
        Homotopy (b ≫ f) c →
        D hK hL f hf = HodgeAtoms.affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁) ∧
      (∀ {K L : C} {k₀ k₁ l₀ l₁ : ℕ} (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁)
        (f g : K ⟶ L) (hf : QuasiIso f) (hg : QuasiIso g),
        Homotopy f g → D hK hL f hf = D hK hL g hg) ∧
      (∀ {K : C} {k₀ k₁ : ℕ} (hK : ranks K k₀ k₁),
        D hK hK (𝟙 K) inferInstance = LinearEquiv.refl A (det K k₀ k₁)) ∧
      (∀ {K L M : C} {k₀ k₁ l₀ l₁ m₀ m₁ : ℕ}
        (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁) (hM : ranks M m₀ m₁)
        (f : K ⟶ L) (g : L ⟶ M) [hf : QuasiIso f] [hg : QuasiIso g],
        D hK hM (f ≫ g) inferInstance = (D hK hL f hf).trans (D hL hM g hg)) := by
  dsimp only
  -- Define `D` directly from `TwoTermDeterminant.det A`
  let coreHom {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
      (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
      (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
      (f : K ⟶ L) (hf : QuasiIso f) :
      (⟨toPerfect hK⟩ : Core (Stacks.TwoTermDeterminant.PerfectTwoTermComplex A)) ⟶ ⟨toPerfect hL⟩ :=
    ⟨ObjectProperty.isoMk (Stacks.TwoTermDeterminant.perfectTwoTermComplexProperty A)
      (@asIso _ _ _ _ (DerivedCategory.Q.map f)
        ((DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} A) f).mpr hf))⟩
  let detOfCore {K L : Stacks.TwoTermDeterminant.PerfectTwoTermComplex A}
      (a : (⟨K⟩ : Core (Stacks.TwoTermDeterminant.PerfectTwoTermComplex A)) ⟶ ⟨L⟩) :
      ((Stacks.TwoTermDeterminant.det A).obj ⟨K⟩).of.obj ≃ₗ[A]
        ((Stacks.TwoTermDeterminant.det A).obj ⟨L⟩).of.obj :=
    ((Stacks.TwoTermDeterminant.invertibleModuleProperty A).ι.mapIso
      ((Stacks.TwoTermDeterminant.det A).map a).iso).toLinearEquiv
  let D : ∀ {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ l₁ : ℕ},
      HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁ →
      HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁ →
      (f : K ⟶ L) → QuasiIso f →
      ((⋀[A]^k₀ (K.X 0)) ⊗[A] Module.Dual A (⋀[A]^k₁ (K.X (-1)))) ≃ₗ[A]
        ((⋀[A]^l₀ (L.X 0)) ⊗[A] Module.Dual A (⋀[A]^l₁ (L.X (-1)))) :=
    fun hK hL f hf =>
      (detBridge hK).trans <|
        ((Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hK) (toPres hK)).symm.trans <|
          (detOfCore (coreHom hK hL f hf)).trans <|
            (Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hL) (toPres hL)).trans
              (detBridge hL).symm)
  have coreHom_ext : ∀ {K L : Stacks.TwoTermDeterminant.PerfectTwoTermComplex A}
      {a b : (⟨K⟩ : Core (Stacks.TwoTermDeterminant.PerfectTwoTermComplex A)) ⟶ ⟨L⟩},
      a.iso.hom.hom = b.iso.hom.hom → a = b := by
    intro K L a b h
    cases a with | mk ia =>
    cases b with | mk ib =>
    congr 1
    apply Iso.ext
    ext
    exact h
  have hD_id : ∀ {K : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ : ℕ}
      (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁),
      D hK hK (𝟙 K) inferInstance = LinearEquiv.refl A _ := by
    intro K k₀ k₁ hK
    have ha : coreHom hK hK (𝟙 K) inferInstance = 𝟙 _ :=
      coreHom_ext (by simp [coreHom])
    ext x
    change (detBridge hK).symm
      (Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hK) (toPres hK)
        (detOfCore (coreHom hK hK (𝟙 K) inferInstance)
          ((Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hK) (toPres hK)).symm
            (detBridge hK x)))) = x
    rw [ha]
    have hid : ∀ y, detOfCore (𝟙 ({ of := toPerfect hK } :
        Core (Stacks.TwoTermDeterminant.PerfectTwoTermComplex A))) y = y := fun y => by
      simp [detOfCore]
    rw [hid, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  have hD_comp : ∀ {K L M : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ l₁ m₀ m₁ : ℕ}
      (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
      (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
      (hM : HodgeAtoms.HasTwoTermProjectiveRanks M m₀ m₁)
      (f : K ⟶ L) (g : L ⟶ M) [hf : QuasiIso f] [hg : QuasiIso g],
      D hK hM (f ≫ g) inferInstance = (D hK hL f hf).trans (D hL hM g hg) := by
    intro K L M k₀ k₁ l₀ l₁ m₀ m₁ hK hL hM f g hf hg
    have ha : coreHom hK hM (f ≫ g) inferInstance =
        coreHom hK hL f hf ≫ coreHom hL hM g hg :=
      coreHom_ext (by simp [coreHom])
    ext x
    change (detBridge hM).symm
      (Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hM) (toPres hM)
        (detOfCore (coreHom hK hM (f ≫ g) inferInstance)
          ((Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hK) (toPres hK)).symm
            (detBridge hK x)))) =
      (detBridge hM).symm
        (Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hM) (toPres hM)
          (detOfCore (coreHom hL hM g hg)
            ((Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hL) (toPres hL)).symm
              (detBridge hL
                ((detBridge hL).symm
                  (Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hL) (toPres hL)
                    (detOfCore (coreHom hK hL f hf)
                      ((Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hK) (toPres hK)).symm
                        (detBridge hK x)))))))))
    rw [ha, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    have hcomp : ∀ y,
        detOfCore (coreHom hK hL f hf ≫ coreHom hL hM g hg) y =
        detOfCore (coreHom hL hM g hg) (detOfCore (coreHom hK hL f hf) y) := fun y => by
      simp [detOfCore, Functor.map_comp]
    rw [hcomp]
  have hD_hom : ∀ {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
      (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
      (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
      (f g : K ⟶ L) (hf : QuasiIso f) (hg : QuasiIso g),
      Homotopy f g → D hK hL f hf = D hK hL g hg := by
    intro K L k₀ k₁ l₀ l₁ hK hL f g hf hg H
    have ha : coreHom hK hL f hf = coreHom hK hL g hg :=
      coreHom_ext (by simp [coreHom, DerivedCategory.Q_map_eq_of_homotopy (ModuleCat.{u} A) H])
    simp [D, ha]
  have hD_surj : ∀ {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
      (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
      (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
      (f : K ⟶ L) [hf : QuasiIso f]
      (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom),
      D hK hL f hf = HodgeAtoms.affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁ := by
    intro K L k₀ k₁ l₀ l₁ hK hL f hf hs₀ hs₁
    let := hK.finite₁; let := hK.projective₁; let := hK.finite₀; let := hK.projective₀
    let := hL.finite₁; let := hL.projective₁; let := hL.finite₀; let := hL.projective₀
    have hs : ((toPres hK).hom (toPres hL) f).IsDegreewiseSurjective := ⟨hs₁, hs₀⟩
    have hq : ((toPres hK).hom (toPres hL) f).IsQuasiIso := twoTerm_isQuasiIso_of_quasiIso hK hL f
    let := Stacks.TwoTermComplex.kernel_finite ((toPres hK).hom (toPres hL) f).neg hs.1
    let := Stacks.TwoTermComplex.kernel_projective ((toPres hK).hom (toPres hL) f).neg hs.1
    let := Stacks.TwoTermComplex.kernel_finite ((toPres hK).hom (toPres hL) f).zero hs.2
    let := Stacks.TwoTermComplex.kernel_projective ((toPres hK).hom (toPres hL) f).zero hs.2
    have hcomp_eq := detBridge_surjective_eq hK hL f hs₀ hs₁
    have hq_map := Stacks.TwoTermDeterminant.detPresentationIso_det_map
      (toPerfect hK) (toPerfect hL) (toPres hK) (toPres hL)
      (coreHom hK hL f hf) f (by simp [toPres, coreHom]) hs hq
    ext x
    have h1 := hq_map ((Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hK) (toPres hK)).symm
      (detBridge hK x))
    have h1' : (Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hL) (toPres hL))
        (detOfCore (coreHom hK hL f hf)
          ((Stacks.TwoTermDeterminant.detPresentationIso (toPerfect hK) (toPres hK)).symm
            (detBridge hK x))) =
        (Stacks.TwoTermComplex.determinantEquivOfSurjectiveQuasiIso (K.d (-1) 0).hom (L.d (-1) 0).hom
          ((toPres hK).hom (toPres hL) f) hs hq).equiv (detBridge hK x) := by
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h1
      exact h1
    have h2 := congrArg (detBridge hL).symm h1'
    have h3 : (detBridge hL).symm
        ((Stacks.TwoTermComplex.determinantEquivOfSurjectiveQuasiIso (K.d (-1) 0).hom (L.d (-1) 0).hom
          ((toPres hK).hom (toPres hL) f) hs hq).equiv (detBridge hK x)) =
        HodgeAtoms.affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁ x := by
      have hc := LinearEquiv.congr_fun hcomp_eq.symm (detBridge hK x)
      rw [hc]
      simp
    exact h2.trans h3
  refine ⟨D, ?_, hD_hom, hD_id, hD_comp⟩
  intro K L T k₀ k₁ l₀ l₁ t₀ t₁ hK hL hT f hf b c hb hc hb₀ hb₁ hc₀ hc₁ H
  have h1 : D hT hL (b ≫ f) (quasiIso_comp b f) = D hT hL c hc :=
    hD_hom hT hL (b ≫ f) c (quasiIso_comp b f) hc H
  rw [hD_comp hT hK hL b f, hD_surj hT hK b hb₀ hb₁, hD_surj hT hL c hc₀ hc₁] at h1
  ext x
  have h2 := LinearEquiv.congr_fun h1
    ((HodgeAtoms.affineSurjectiveTwoTermDetIso hT hK b hb₀ hb₁).symm x)
  rw [HodgeAtoms.affineTwoTermDetIso_eq]
  simpa using h2

end HodgeAtoms.DataLeaf3Bridge
