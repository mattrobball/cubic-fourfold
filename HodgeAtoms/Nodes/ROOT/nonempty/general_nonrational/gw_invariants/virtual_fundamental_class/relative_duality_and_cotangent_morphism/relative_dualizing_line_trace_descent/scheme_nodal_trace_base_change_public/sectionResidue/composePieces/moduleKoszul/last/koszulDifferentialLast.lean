module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual

public section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- Linear algebra step for `exists_koszulCochain_last`: the contraction with the last coordinate
followed by the projection to the first coordinates anticommutes with the Koszul differential. -/
theorem koszulDifferential_comp_last {A : Type u} [CommRing A]
    {N M : Type u} [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]
    (i : N →ₗ[A] M) (l : N →ₗ[A] A) (ψ : Module.Dual A M)
    (φ : Module.Dual A N) (t : A) (hφ : φ = ψ ∘ₗ i + t • l) (k : ℕ) :
    TauCeti.koszulDifferential ψ k ∘ₗ
        (exteriorPower.map (k + 1) i ∘ₗ TauCeti.koszulDifferential l (k + 1)) =
      - ((exteriorPower.map k i ∘ₗ TauCeti.koszulDifferential l k) ∘ₗ
        TauCeti.koszulDifferential φ (k + 1)) := by
  let a : Module.Dual A N := ψ ∘ₗ i
  have hnat : TauCeti.koszulDifferential ψ k ∘ₗ exteriorPower.map (k + 1) i =
      exteriorPower.map k i ∘ₗ TauCeti.koszulDifferential a k :=
    TauCeti.koszulDifferential_comp_map (φ := a) (ψ := ψ) (g := i) rfl k
  have hlin : ∀ (n : ℕ) (x : ⋀[A]^(n + 1) N),
      TauCeti.koszulDifferential φ n x =
        TauCeti.koszulDifferential a n x + t • TauCeti.koszulDifferential l n x := by
    intro n x
    rw [hφ]
    apply Subtype.ext
    simp only [TauCeti.coe_koszulDifferential_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, a]
  have hanti : ∀ (n : ℕ) (x : ⋀[A]^(n + 2) N),
      TauCeti.koszulDifferential l n (TauCeti.koszulDifferential a (n + 1) x) =
        - TauCeti.koszulDifferential a n (TauCeti.koszulDifferential l (n + 1) x) := by
    intro n x
    apply Subtype.ext
    simp only [TauCeti.coe_koszulDifferential_apply, Submodule.coe_neg]
    exact CliffordAlgebra.contractLeft_comm (Q := (0 : QuadraticForm A N))
      (d := l) (d' := a) (x := (x : ExteriorAlgebra A N))
  have hinner : TauCeti.koszulDifferential a k ∘ₗ TauCeti.koszulDifferential l (k + 1) =
      - (TauCeti.koszulDifferential l k ∘ₗ TauCeti.koszulDifferential φ (k + 1)) := by
    apply LinearMap.ext
    intro x
    have hstep : TauCeti.koszulDifferential l k (TauCeti.koszulDifferential φ (k + 1) x) =
        TauCeti.koszulDifferential l k (TauCeti.koszulDifferential a (k + 1) x) +
          t • TauCeti.koszulDifferential l k (TauCeti.koszulDifferential l (k + 1) x) := by
      rw [hlin (k + 1) x, map_add, map_smul]
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, hstep,
      TauCeti.koszulDifferential_koszulDifferential l k x, smul_zero, add_zero,
      hanti k x]
    simp
  calc
    TauCeti.koszulDifferential ψ k ∘ₗ
        (exteriorPower.map (k + 1) i ∘ₗ TauCeti.koszulDifferential l (k + 1)) =
      (TauCeti.koszulDifferential ψ k ∘ₗ exteriorPower.map (k + 1) i) ∘ₗ
        TauCeti.koszulDifferential l (k + 1) := by
      rw [LinearMap.comp_assoc]
    _ = (exteriorPower.map k i ∘ₗ TauCeti.koszulDifferential a k) ∘ₗ
        TauCeti.koszulDifferential l (k + 1) := by
      rw [hnat]
    _ = exteriorPower.map k i ∘ₗ
        (TauCeti.koszulDifferential a k ∘ₗ TauCeti.koszulDifferential l (k + 1)) := by
      rw [LinearMap.comp_assoc]
    _ = exteriorPower.map k i ∘ₗ
        (-(TauCeti.koszulDifferential l k ∘ₗ TauCeti.koszulDifferential φ (k + 1))) := by
      rw [hinner]
    _ = - ((exteriorPower.map k i ∘ₗ TauCeti.koszulDifferential l k) ∘ₗ
        TauCeti.koszulDifferential φ (k + 1)) := by
      rw [LinearMap.comp_neg, LinearMap.comp_assoc]

end HodgeAtoms
