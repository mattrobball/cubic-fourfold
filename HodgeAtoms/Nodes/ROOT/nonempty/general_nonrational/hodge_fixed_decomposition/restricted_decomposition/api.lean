module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.is_basis_supported
public import Mathlib.RingTheory.MvPowerSeries.Basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The weight positivity clause of `IsHodgeRestrictedDecomposition` on nonzero curve
classes. -/
theorem IsHodgeRestrictedDecomposition.wt_pos
    {T L V VX VZ : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] [CommRing L] [Algebra ℂ L]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {gradeL : ℤ → Submodule ℂ L} {degC : C →+ ℤ} {wt : C →+ ℝ}
    {data : ConeBulkCompletionData ℂ L gradeL C degC wt d}
    {e : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {J JX JZ : Type} {m : ℕ}
    {c : Module.Basis J ℂ V} {cX : Module.Basis JX ℂ VX} {cZ : Module.Basis JZ ℂ VZ}
    {S : Finset J} {SX : Finset JX} {SZ : Finset JZ}
    {jb : J → {k : ℕ // 0 < k}} {σ₀ : T →ₐ[ℂ] T}
    {τc : JX → T} {ςc : Fin m → JZ → T}
    {Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T)}
    (h : IsHodgeRestrictedDecomposition ops data e c cX cZ S SX SZ jb σ₀ τc ςc Ψ) :
    ∀ q : C, q ≠ 0 → 0 < wt q :=
  h.2.1

set_option cleanup.letToHave false in
/-- The bulk-free substitution clause of `IsHodgeRestrictedDecomposition`: after `σ₀`, the
off-Hodge bulk coordinates become zero, in the form used by the restricted Hodge decomposition. -/
theorem IsHodgeRestrictedDecomposition.bulkFreeSubstitution
    {T L V VX VZ : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] [CommRing L] [Algebra ℂ L]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {gradeL : ℤ → Submodule ℂ L} {degC : C →+ ℤ} {wt : C →+ ℝ}
    {data : ConeBulkCompletionData ℂ L gradeL C degC wt d}
    {e : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {J JX JZ : Type} {m : ℕ}
    {c : Module.Basis J ℂ V} {cX : Module.Basis JX ℂ VX} {cZ : Module.Basis JZ ℂ VZ}
    {S : Finset J} {SX : Finset JX} {SZ : Finset JZ}
    {jb : J → {k : ℕ // 0 < k}} {σ₀ : T →ₐ[ℂ] T}
    {τc : JX → T} {ςc : Fin m → JZ → T}
    {Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T)}
    (h : IsHodgeRestrictedDecomposition ops data e c cX cZ S SX SZ jb σ₀ τc ςc Ψ) :
    IsBulkFreeSubstitution ops σ₀ (fun k => if ∃ α ∉ S, jb α = k then 0 else b k) :=
  h.2.2.2.2.1

set_option cleanup.letToHave false in
/-- The support clauses of `IsHodgeRestrictedDecomposition`: coefficient-linearity of `Ψ`,
forward preservation of the Hodge index sets by `σ₀` through `Ψ`, and the corresponding
inverse preservation statement for `Ψ.symm`. -/
theorem IsHodgeRestrictedDecomposition.support_clauses
    {T L V VX VZ : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] [CommRing L] [Algebra ℂ L]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {gradeL : ℤ → Submodule ℂ L} {degC : C →+ ℤ} {wt : C →+ ℝ}
    {data : ConeBulkCompletionData ℂ L gradeL C degC wt d}
    {e : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {J JX JZ : Type} {m : ℕ}
    {c : Module.Basis J ℂ V} {cX : Module.Basis JX ℂ VX} {cZ : Module.Basis JZ ℂ VZ}
    {S : Finset J} {SX : Finset JX} {SZ : Finset JZ}
    {jb : J → {k : ℕ // 0 < k}} {σ₀ : T →ₐ[ℂ] T}
    {τc : JX → T} {ςc : Fin m → JZ → T}
    {Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T)}
    (h : IsHodgeRestrictedDecomposition ops data e c cX cZ S SX SZ jb σ₀ τc ςc Ψ) :
    (∀ (f : T) (y : V ⊗[ℂ] T), Ψ (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
      (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Ψ y).1,
        fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j))) ∧
    (∀ y, IsBasisSupported c S y →
      IsBasisSupported cX SX (LinearMap.lTensor VX σ₀.toLinearMap (Ψ y).1) ∧
        ∀ j, IsBasisSupported cZ SZ (LinearMap.lTensor VZ σ₀.toLinearMap ((Ψ y).2 j))) ∧
    ∀ w : (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T),
      IsBasisSupported cX SX w.1 → (∀ j, IsBasisSupported cZ SZ (w.2 j)) →
        IsBasisSupported c S (LinearMap.lTensor V σ₀.toLinearMap (Ψ.symm w)) := by
  unfold IsHodgeRestrictedDecomposition at h
  rcases h with ⟨_, _, _, _, _, _, _, _, hcoef, hforward, hinverse⟩
  exact ⟨hcoef, hforward, hinverse⟩

set_option cleanup.letToHave false in
/-- Extract the evenness of the Hodge bulk coordinates, the restricted formal coordinate series
`f`, their cone–bulk coefficient formula, and the bijectivity of the Hodge Jacobian at `Q = 0`
from `IsHodgeRestrictedDecomposition`. -/
theorem IsHodgeRestrictedDecomposition.exists_hodge_series_and_jacobian
    {T L V VX VZ : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] [CommRing L] [Algebra ℂ L]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {gradeL : ℤ → Submodule ℂ L} {degC : C →+ ℤ} {wt : C →+ ℝ}
    {data : ConeBulkCompletionData ℂ L gradeL C degC wt d}
    {e : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {J JX JZ : Type} {m : ℕ}
    {c : Module.Basis J ℂ V} {cX : Module.Basis JX ℂ VX} {cZ : Module.Basis JZ ℂ VZ}
    {S : Finset J} {SX : Finset JX} {SZ : Finset JZ}
    {jb : J → {k : ℕ // 0 < k}} {σ₀ : T →ₐ[ℂ] T}
    {τc : JX → T} {ςc : Fin m → JZ → T}
    {Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T)}
    (h : IsHodgeRestrictedDecomposition ops data e c cX cZ S SX SZ jb σ₀ τc ςc Ψ) :
    let B := TauCeti.NovikovSeries L C wt
    let Out := SX ⊕ (Fin m × SZ)
    let coord : Out → T := Sum.elim (fun i => τc i) (fun p => ςc p.1 p.2)
    ∃ (heven : ∀ α : S, Even (d (jb α))) (f : Out → MvPowerSeries S B),
      let idx (α : S) : {k : {n : ℕ // 0 < n} // Even (d k)} := ⟨jb α, heven α⟩
      (∀ i I q, (MvPowerSeries.coeff I (f i)).coeff q =
        coneBulkCoefficient data q (I.mapDomain idx, ∅) (e (σ₀ (coord i)))) ∧
      Function.Bijective (fun v : S → L => fun i : Out =>
        ∑ α : S, (MvPowerSeries.coeff (Finsupp.single α 1) (f i)).coeff 0 * v α) := by
  unfold IsHodgeRestrictedDecomposition at h
  rcases h with ⟨_, _, _, _, _, _, _, ⟨heven, f, hf, hbij, _⟩, _, _, _⟩
  exact ⟨heven, f, hf, hbij⟩

end HodgeAtoms
