module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_direct_sum.pointwise_direct_sum_native_projections
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_wedge_span
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace

set_option quotPrecheck false in
/-- The degree-`p + q` eigenspace of the complex structure in algebraic alternating maps. -/
local notation "complexTypeEigenspace(" V ", " p ", " q ")" =>
  HodgeAtoms.complexTypeEigenspace V p q

/-!
# The pointwise direct sum of the type pieces

For a finite-dimensional complex vector space `V`, the space `V [⋀^Fin k]→ₗ[ℝ] ℂ` of complex
`k`-covectors is the internal direct sum of the pieces of type `(p,q)` with `p + q = k`. The piece
`complexTypeEigenspace(V, p, q)` lives in degree `p + q`; it is carried to degree `k` along
the re-indexing `finCongr h : Fin (p + q) ≃ Fin k` of the arguments.
-/

public section

open scoped BigOperators

universe u

/-- A covector of type `(p,q)` scales by `c ^ p * conj c ^ q` when every argument is multiplied by
the complex number `c`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_direct_sum.type_piece_homogeneous"]
theorem HodgeAtoms.pointwiseTypePieces_apply_smul
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (p q : ℕ)
    (ω : V [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) (hω : ω ∈ complexTypeEigenspace(V, p, q))
    (c : ℂ) (v : Fin (p + q) → V) :
    ω (fun i => c • v i) = c ^ p * (starRingEnd ℂ) c ^ q * ω v := by
  classical
  have hdecomp : ∀ x : V, c • x = c.re • x + c.im • (Complex.I • x) := by
    intro x
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hconj : (starRingEnd ℂ) c = c.re - c.im * Complex.I := by
    apply Complex.ext <;> simp
  have hlin : ∀ f : V →ₗ[ℝ] ℂ, (∀ x, f (Complex.I • x) = Complex.I * f x) →
      ∀ x, f (c • x) = c * f x := by
    intro f hf x
    rw [hdecomp, map_add, map_smul, map_smul, hf, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im c]
    ring
  have hanti : ∀ f : V →ₗ[ℝ] ℂ, (∀ x, f (Complex.I • x) = -Complex.I * f x) →
      ∀ x, f (c • x) = (starRingEnd ℂ) c * f x := by
    intro f hf x
    rw [hdecomp, map_add, map_smul, map_smul, hf, Complex.real_smul, Complex.real_smul, hconj]
    ring
  rw [HodgeAtoms.complexTypeEigenspace_eq_wedge_span] at hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, β, hα, hβ, rfl⟩ := hx
    let d : Fin (p + q) → ℂ := fun i =>
      Sum.elim (fun _ => c) (fun _ => (starRingEnd ℂ) c) (finSumFinEquiv.symm i)
    have hd : ∏ i, d i = c ^ p * (starRingEnd ℂ) c ^ q := by
      rw [← finSumFinEquiv.prod_comp]
      simp [d, Fintype.prod_sum_type]
    rw [MultilinearMap.alternatization_apply, MultilinearMap.alternatization_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_smul_comm]
    congr 1
    simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    rw [← hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [d]
    split
    · next r hr =>
      rw [hr]
      exact hlin (α r) (hα r) _
    · next s hs =>
      rw [hs]
      exact hanti (β s) (hβ s) _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [AlternatingMap.add_apply, AlternatingMap.add_apply, hx, hy]
    ring
  | smul a x _ hx =>
    rw [AlternatingMap.smul_apply, AlternatingMap.smul_apply, hx, smul_eq_mul, smul_eq_mul]
    ring

/-- The complex `k`-covectors on a finite-dimensional complex vector space are the internal direct
sum of the pieces of type `(p,q)` with `p + q = k`; the piece of type `(p,q)` is the set of
covectors homogeneous of weight `c ^ p * conj c ^ q`; and the pieces are preserved by pullback along
complex-linear automorphisms. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_direct_sum"]
theorem HodgeAtoms.pointwiseDirectSum
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (k : ℕ) :
    DirectSum.IsInternal (fun pq : Finset.antidiagonal k =>
      (complexTypeEigenspace(V, pq.1.1, pq.1.2)).map
        (AlternatingMap.domDomCongrₗ ℂ
          (finCongr (Finset.mem_antidiagonal.mp pq.2))).toLinearMap) ∧
    (∀ (p q : ℕ) (h : p + q = k) (ω : V [⋀^Fin k]→ₗ[ℝ] ℂ),
      ω ∈ (complexTypeEigenspace(V, p, q)).map
          (AlternatingMap.domDomCongrₗ ℂ (finCongr h)).toLinearMap ↔
        ∀ (c : ℂ) (v : Fin k → V),
          ω (fun i => c • v i) = c ^ p * (starRingEnd ℂ) c ^ q * ω v) ∧
    (∀ (p q : ℕ) (h : p + q = k) (u : V ≃ₗ[ℂ] V) (ω : V [⋀^Fin k]→ₗ[ℝ] ℂ),
      ω ∈ (complexTypeEigenspace(V, p, q)).map
          (AlternatingMap.domDomCongrₗ ℂ (finCongr h)).toLinearMap →
        ω.compLinearMap (u.toLinearMap.restrictScalars ℝ) ∈
          (complexTypeEigenspace(V, p, q)).map
            (AlternatingMap.domDomCongrₗ ℂ (finCongr h)).toLinearMap) := by
  classical
  -- the transported piece of type `(p,q)` in degree `k`
  let P : ∀ p q : ℕ, p + q = k → Submodule ℂ (V [⋀^Fin k]→ₗ[ℝ] ℂ) := fun p q h =>
    (complexTypeEigenspace(V, p, q)).map
      (AlternatingMap.domDomCongrₗ ℂ (finCongr h)).toLinearMap
  -- homogeneity of the transported pieces
  have hhom : ∀ (p q : ℕ) (h : p + q = k) (ω : V [⋀^Fin k]→ₗ[ℝ] ℂ), ω ∈ P p q h →
      ∀ (c : ℂ) (v : Fin k → V), ω (fun i => c • v i) = c ^ p * (starRingEnd ℂ) c ^ q * ω v := by
    intro p q h ω hω c v
    subst h
    obtain ⟨η, hη, rfl⟩ := hω
    exact HodgeAtoms.pointwiseTypePieces_apply_smul V p q η hη c _
  -- scaling of all arguments by a complex number, as an endomorphism of the covectors
  let S : ℂ → Module.End ℂ (V [⋀^Fin k]→ₗ[ℝ] ℂ) := fun c =>
    { toFun := fun ω => ω.compLinearMap (c • (LinearMap.id : V →ₗ[ℝ] V))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hS : ∀ (c : ℂ) (ω : V [⋀^Fin k]→ₗ[ℝ] ℂ) (v : Fin k → V),
      S c ω v = ω (fun i => c • v i) := fun _ _ _ => rfl
  -- a primitive root of unity of order `2 * (k + 1)` separates the weights
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (k + 1) : ℕ))
  have hζ : IsPrimitiveRoot ζ (2 * (k + 1)) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hζconj : ζ * (starRingEnd ℂ) ζ = 1 := by
    rw [Complex.mul_conj', hζ.norm'_eq_one (by omega)]
    simp
  let μ : Finset.antidiagonal k → ℂ := fun pq => ζ ^ pq.1.1 * (starRingEnd ℂ) ζ ^ pq.1.2
  have hμ : Function.Injective μ := by
    rintro ⟨⟨p, q⟩, hpq⟩ ⟨⟨p', q'⟩, hpq'⟩ h
    rw [Finset.mem_antidiagonal] at hpq hpq'
    simp only at hpq hpq'
    have key : ∀ a b : ℕ, ζ ^ a * (starRingEnd ℂ) ζ ^ b * ζ ^ (a + b) = ζ ^ (2 * a) := by
      intro a b
      calc ζ ^ a * (starRingEnd ℂ) ζ ^ b * ζ ^ (a + b)
          = ζ ^ a * ζ ^ a * (ζ * (starRingEnd ℂ) ζ) ^ b := by rw [mul_pow, pow_add]; ring
        _ = ζ ^ (2 * a) := by rw [hζconj, one_pow, mul_one, two_mul, pow_add]
    have h2 : ζ ^ (2 * p) = ζ ^ (2 * p') := by
      rw [← key p q, ← key p' q', hpq, hpq']
      exact congrArg (· * ζ ^ k) h
    have hp : 2 * p = 2 * p' := hζ.pow_inj (by omega) (by omega) h2
    have hp' : p = p' := by omega
    subst hp'
    have hq : q = q' := by omega
    subst hq
    rfl
  have hle : ∀ pq : Finset.antidiagonal k,
      P pq.1.1 pq.1.2 (Finset.mem_antidiagonal.mp pq.2) ≤ (S ζ).eigenspace (μ pq) := by
    intro pq ω hω
    rw [Module.End.mem_eigenspace_iff]
    ext v
    rw [hS, hhom _ _ _ ω hω ζ v]
    rfl
  have hindE : iSupIndep fun pq : Finset.antidiagonal k => (S ζ).eigenspace (μ pq) :=
    (Module.End.eigenspaces_iSupIndep (S ζ)).comp hμ
  have hind : iSupIndep fun pq : Finset.antidiagonal k =>
      P pq.1.1 pq.1.2 (Finset.mem_antidiagonal.mp pq.2) := hindE.mono hle
  have htop : (⨆ pq : Finset.antidiagonal k,
      P pq.1.1 pq.1.2 (Finset.mem_antidiagonal.mp pq.2)) = ⊤ := by
    refine top_le_iff.mp fun ω _ => ?_
    obtain ⟨ξ, _, hsum, hpieces⟩ := HodgeAtoms.pointwiseDirectSum_native_projections V k ω
    rw [← hsum]
    exact Submodule.sum_mem_iSup fun pq => hpieces pq
  -- the characterisation of the pieces by homogeneity
  have hchar : ∀ (p q : ℕ) (h : p + q = k) (ω : V [⋀^Fin k]→ₗ[ℝ] ℂ),
      ω ∈ P p q h ↔
        ∀ (c : ℂ) (v : Fin k → V),
          ω (fun i => c • v i) = c ^ p * (starRingEnd ℂ) c ^ q * ω v := by
    intro p q h ω
    refine ⟨hhom p q h ω, fun hω => ?_⟩
    let i₀ : Finset.antidiagonal k := ⟨(p, q), Finset.mem_antidiagonal.mpr h⟩
    have hmem : ω ∈ ⨆ pq : Finset.antidiagonal k,
        P pq.1.1 pq.1.2 (Finset.mem_antidiagonal.mp pq.2) := by
      rw [htop]
      trivial
    rw [iSup_split_single _ i₀, Submodule.mem_sup] at hmem
    obtain ⟨a, ha, b, hb, hab⟩ := hmem
    have hωE : ω ∈ (S ζ).eigenspace (μ i₀) := by
      rw [Module.End.mem_eigenspace_iff]
      ext v
      rw [hS, hω ζ v]
      rfl
    have hbE : b ∈ (S ζ).eigenspace (μ i₀) := by
      have : b = ω - a := by rw [← hab]; abel
      rw [this]
      exact Submodule.sub_mem _ hωE (hle i₀ ha)
    have hbE' : b ∈ ⨆ (j) (_ : j ≠ i₀), (S ζ).eigenspace (μ j) :=
      (iSup₂_mono fun j _ => hle j) hb
    have hb0 : b = 0 := by
      have := (hindE i₀).le_bot (Submodule.mem_inf.mpr ⟨hbE, hbE'⟩)
      simpa using this
    rw [hb0, add_zero] at hab
    rw [← hab]
    exact ha
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop, hchar, ?_⟩
  intro p q h u ω hω
  rw [hchar p q h] at hω ⊢
  intro c v
  have := hω c (fun i => u (v i))
  simpa using this
