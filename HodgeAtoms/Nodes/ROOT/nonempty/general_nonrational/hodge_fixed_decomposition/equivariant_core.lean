module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.is_basis_supported
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.restriction_absorbs_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.jacobian_intertwining
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.jacobian_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.psi_restriction
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IsSubstitutionEquivariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.Data.Nat.Upto
import Mathlib.GroupTheory.Complement
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.Topology.Instances.Matrix

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Iritani's Corollary 11 on any algebra `T` with coefficient operators `ops`: let `H` be a set of
matrices on `Fin (L̃ + 1)` (the points of `Hod_X̃(ℂ)`), each preserving bulk degrees and with `M β α`
equal to the standard basis vector entry at the same index `α` (i.e. the `α`-th column is `e_α` for
`α ∈ S`), and `Int M M_X M_Z` a relation (`M` acts via `M_X`, `M_Z`) such that
for every `M ∈ H` some `(M_X, M_Z)` with `Int M M_X M_Z` makes `(τ, ς, Ψ)` equivariant for the
unique bulk-free substitution `b_(j β) ↦ ∑ M β α b_(j α)` (as `IritaniHodgeEquivariance` says).
Assume the `i`-th column of each such `M_X` is `e_i` for `i ∈ S_X` and the `l`-th column of each
such `M_Z` is `e_l` for `l ∈ S_Z`, vectors fixed by all of
`H` (resp. by all `(M_X, M_Z)`) are supported on `S` (resp. `S_X, S_Z`), `ρ : T → L` is
`ℂ`-linear and absorbs every bulk-free linear substitution, and the full Jacobian
`v ↦ (∑_α ρ(∂_(j α) τ_i) v_α, ∑_α ρ(∂_(j α) ς_(j',l)) v_α)` is bijective. Then for every
bulk-free `σ₀` killing the `b_(j α)`, `α ∉ S`, and fixing the other `b_k`: the coordinates of
`σ₀ τ` outside `S_X` and of `σ₀ ς` outside `S_Z` vanish, the Hodge block of the Jacobian is
bijective, and `Ψ` after `σ₀` maps `S`-supported vectors to `S_X, S_Z`-supported ones and back. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.equivariant_core"]
theorem hodgeFixed_equivariantCore {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    {L : Type} [CommRing L] [Algebra ℂ L] (ρ : T →ₗ[ℂ] L)
    {V VX VZ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {LXt LX LZ m : ℕ}
    (c : Module.Basis (Fin (LXt + 1)) ℂ V) (cX : Module.Basis (Fin (LX + 1)) ℂ VX)
    (cZ : Module.Basis (Fin (LZ + 1)) ℂ VZ)
    (j : Fin (LXt + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (S : Finset (Fin (LXt + 1))) (SX : Finset (Fin (LX + 1))) (SZ : Finset (Fin (LZ + 1)))
    (τc : Fin (LX + 1) → T) (ςc : Fin m → Fin (LZ + 1) → T)
    (Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T))
    (hΨ : ∀ (f : T) (y : V ⊗[ℂ] T),
      Ψ (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
        (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Ψ y).1,
          fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j)))
    (H : Set (Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ))
    (Int : Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ → Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ →
      Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ → Prop)
    (hT2 : ∀ M ∈ H, ∃ (MX : Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ)
        (MZ : Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ), Int M MX MZ ∧
      ∀ σ : T →ₐ[ℂ] T, IsBulkFreeSubstitution ops σ (bulkLinearSubstitution b j M) →
        (∀ σ' : T →ₐ[ℂ] T, IsBulkFreeSubstitution ops σ' (bulkLinearSubstitution b j M) →
          σ' = σ) →
        IsSubstitutionEquivariant c cX cZ σ M MX MZ τc ςc Ψ)
    (hdeg : ∀ M ∈ H, ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (hcol : ∀ M ∈ H, ∀ α ∈ S, ∀ β, M β α = if β = α then 1 else 0)
    (hcolXZ : ∀ M ∈ H, ∀ MX MZ, Int M MX MZ →
      (∀ i ∈ SX, ∀ k, MX k i = if k = i then 1 else 0) ∧
        ∀ l ∈ SZ, ∀ k, MZ k l = if k = l then 1 else 0)
    (hfix : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (v : Fin (LX + 1) → W)
      (w : Fin m → Fin (LZ + 1) → W),
      (∀ M ∈ H, ∃ (MX : Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ)
          (MZ : Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ), Int M MX MZ ∧
        (∀ i, ∑ k, MX i k • v k = v i) ∧ ∀ j l, ∑ k, MZ l k • w j k = w j l) →
      (∀ i ∉ SX, v i = 0) ∧ ∀ j, ∀ l ∉ SZ, w j l = 0)
    (hsrc : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (v : Fin (LXt + 1) → W),
      (∀ M ∈ H, ∀ β, ∑ α, M β α • v α = v β) → ∀ β ∉ S, v β = 0)
    (hρ : ∀ (M : Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ) (σ : T →ₐ[ℂ] T),
      IsBulkFreeSubstitution ops σ (bulkLinearSubstitution b j M) → ∀ x, ρ (σ x) = ρ x)
    (hJ : Function.Bijective (fun v : Fin (LXt + 1) → L =>
      ((fun i => ∑ α, ρ (ops.bulkDerivative (j α) (τc i)) * v α,
        fun j' l => ∑ α, ρ (ops.bulkDerivative (j α) (ςc j' l)) * v α) :
        (Fin (LX + 1) → L) × (Fin m → Fin (LZ + 1) → L))))
    (σ₀ : T →ₐ[ℂ] T)
    (hσ₀ : IsBulkFreeSubstitution ops σ₀ (fun k => if ∃ α ∉ S, j α = k then 0 else b k)) :
    (∀ i ∉ SX, σ₀ (τc i) = 0) ∧ (∀ j', ∀ l ∉ SZ, σ₀ (ςc j' l) = 0) ∧
    Function.Bijective (fun v : S → L =>
      ((fun i : SX => ∑ α : S, ρ (ops.bulkDerivative (j α) (τc i)) * v α,
        fun j' (l : SZ) => ∑ α : S, ρ (ops.bulkDerivative (j α) (ςc j' l)) * v α) :
        (SX → L) × (Fin m → SZ → L))) ∧
    (∀ y, IsBasisSupported c S y →
      IsBasisSupported cX SX (LinearMap.lTensor VX σ₀.toLinearMap (Ψ y).1) ∧
        ∀ j', IsBasisSupported cZ SZ (LinearMap.lTensor VZ σ₀.toLinearMap ((Ψ y).2 j'))) ∧
    ∀ w : (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T),
      IsBasisSupported cX SX w.1 → (∀ j', IsBasisSupported cZ SZ (w.2 j')) →
        IsBasisSupported c S (LinearMap.lTensor V σ₀.toLinearMap (Ψ.symm w)) := by
  classical
  -- the quadruples `(M, M_X, M_Z, σ_M)`, `σ_M` the unique bulk-free substitution `τ̃ ↦ M τ̃`
  obtain ⟨G, hGmem⟩ : ∃ G : Set (Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ ×
      Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ × Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ ×
      (T →ₐ[ℂ] T)), ∀ q, q ∈ G ↔ (q.1 ∈ H ∧ Int q.1 q.2.1 q.2.2.1 ∧
        IsBulkFreeSubstitution ops q.2.2.2 (bulkLinearSubstitution b j q.1) ∧
        IsSubstitutionEquivariant c cX cZ q.2.2.2 q.1 q.2.1 q.2.2.1 τc ςc Ψ) :=
    ⟨{q | q.1 ∈ H ∧ Int q.1 q.2.1 q.2.2.1 ∧
        IsBulkFreeSubstitution ops q.2.2.2 (bulkLinearSubstitution b j q.1) ∧
        IsSubstitutionEquivariant c cX cZ q.2.2.2 q.1 q.2.1 q.2.2.1 τc ςc Ψ},
      fun _ => Iff.rfl⟩
  -- every point of `H` occurs: `σ_M` exists (degrees preserved) and is unique, so T2 applies
  have hG : ∀ M ∈ H, ∃ MX MZ σ, (M, MX, MZ, σ) ∈ G := by
    intro M hM
    obtain ⟨σ, hσ⟩ := isBulkFreeSubstitution_linear_exists ops j hj M (hdeg M hM)
    obtain ⟨MX, MZ, hint, heq⟩ := hT2 M hM
    exact ⟨MX, MZ, σ, (hGmem _).2 ⟨hM, hint, hσ,
      heq σ hσ fun σ' h' => isBulkFreeSubstitution_unique ops h' hσ⟩⟩
  have habs : ∀ q ∈ G, σ₀.comp q.2.2.2 = σ₀ := fun q hg =>
    restriction_comp_linearSubstitution ops j hj S q.1 (hcol q.1 ((hGmem q).1 hg).1) hσ₀
      ((hGmem q).1 hg).2.2.1
  have hcolG : ∀ q ∈ G, (∀ α ∈ S, ∀ β, q.1 β α = if β = α then 1 else 0) ∧
      (∀ i ∈ SX, ∀ k, q.2.1 k i = if k = i then 1 else 0) ∧
      ∀ l ∈ SZ, ∀ k, q.2.2.1 k l = if k = l then 1 else 0 := fun q hg =>
    ⟨hcol q.1 ((hGmem q).1 hg).1,
      hcolXZ q.1 ((hGmem q).1 hg).1 q.2.1 q.2.2.1 ((hGmem q).1 hg).2.1⟩
  have hfixG : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (v : Fin (LX + 1) → W)
      (w : Fin m → Fin (LZ + 1) → W),
      (∀ q ∈ G, (∀ i, ∑ k, q.2.1 i k • v k = v i) ∧ ∀ j l, ∑ k, q.2.2.1 l k • w j k = w j l) →
      (∀ i ∉ SX, v i = 0) ∧ ∀ j, ∀ l ∉ SZ, w j l = 0 := by
    intro W _ _ v w h
    refine hfix W v w fun M hM => ?_
    obtain ⟨MX, MZ, σ, hg⟩ := hG M hM
    exact ⟨MX, MZ, ((hGmem _).1 hg).2.1, h _ hg⟩
  have hsrcG : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (v : Fin (LXt + 1) → W),
      (∀ q ∈ G, ∀ β, ∑ α, q.1 β α • v α = v β) → ∀ β ∉ S, v β = 0 := by
    intro W _ _ v h
    refine hsrc W v fun M hM => ?_
    obtain ⟨MX, MZ, σ, hg⟩ := hG M hM
    exact h _ hg
  -- (i): after `σ₀` the coordinates are fixed by every `(M_X, M_Z)`, hence supported
  have hτfix : ∀ q ∈ G, (∀ i, ∑ k, q.2.1 i k • σ₀ (τc k) = σ₀ (τc i)) ∧
      ∀ j l, ∑ k, q.2.2.1 l k • σ₀ (ςc j k) = σ₀ (ςc j l) := by
    intro q hg
    obtain ⟨hτ, hς, -⟩ := ((hGmem q).1 hg).2.2.2
    refine ⟨fun i => ?_, fun j' l => ?_⟩
    · have h1 : σ₀ (q.2.2.2 (τc i)) = σ₀ (τc i) := by
        rw [← AlgHom.comp_apply, habs q hg]
      rw [← h1, hτ i, map_sum]
      simp only [map_smul]
    · have h1 : σ₀ (q.2.2.2 (ςc j' l)) = σ₀ (ςc j' l) := by
        rw [← AlgHom.comp_apply, habs q hg]
      rw [← h1, hς j' l, map_sum]
      simp only [map_smul]
  obtain ⟨hvX, hvZ⟩ := hfixG T (fun i => σ₀ (τc i)) (fun j' l => σ₀ (ςc j' l)) hτfix
  refine ⟨hvX, hvZ, ?_, ?_⟩
  · -- the Hodge block of the Jacobian at `0`
    have hchain : ∀ q ∈ G, ∀ α x, ops.bulkDerivative (j α) (q.2.2.2 x) =
        ∑ β, q.1 β α • q.2.2.2 (ops.bulkDerivative (j β) x) := fun q hg α x =>
      bulkDerivative_linearSubstitution ops j hj q.1 (hdeg q.1 ((hGmem q).1 hg).1)
        ((hGmem q).1 hg).2.2.1 α x
    exact hodge_jacobian_block
      (fun i α => ρ (ops.bulkDerivative (j α) (τc i)))
      (fun j' l α => ρ (ops.bulkDerivative (j α) (ςc j' l)))
      S SX SZ ((fun q => (q.1, q.2.1, q.2.2.1)) '' G) hJ
      (by
        rintro _ ⟨q, hg, rfl⟩ i α
        exact jacobian_intertwining ρ (fun α => ops.bulkDerivative (j α)) q.2.2.2 q.1 q.2.1
          τc (hρ q.1 q.2.2.2 ((hGmem q).1 hg).2.2.1) (hchain q hg)
          ((hGmem q).1 hg).2.2.2.1 i α)
      (by
        rintro _ ⟨q, hg, rfl⟩ j' l α
        exact jacobian_intertwining ρ (fun α => ops.bulkDerivative (j α)) q.2.2.2 q.1 q.2.2.1
          (fun l => ςc j' l) (hρ q.1 q.2.2.2 ((hGmem q).1 hg).2.2.1) (hchain q hg)
          (fun l => ((hGmem q).1 hg).2.2.2.2.1 j' l) l α)
      (by
        rintro _ ⟨q, hg, rfl⟩
        exact hcolG q hg)
      (fun v w h => hfixG L v w fun q hg => h _ ⟨q, hg, rfl⟩)
      (fun v h => hsrcG L v fun q hg => h _ ⟨q, hg, rfl⟩)
  · -- (ii): `Ψ` after `σ₀` restricts to the Hodge parts
    exact psi_restriction_supported c cX cZ S SX SZ τc ςc Ψ hΨ σ₀ G
      (fun q hg => ((hGmem q).1 hg).2.2.2) habs hcolG (hsrcG T) (hfixG T)

end HodgeAtoms
