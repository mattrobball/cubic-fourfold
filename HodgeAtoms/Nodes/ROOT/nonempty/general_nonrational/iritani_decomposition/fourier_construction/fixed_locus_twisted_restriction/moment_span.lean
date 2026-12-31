module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_cap
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Finite sums of sequences of normalized cap moments restricted to
the descendant indices. The weight and the class may vary by summand. -/
def bigJFixed_moment_span (B : Type) [AddCommGroup B] [Module ℂ B] :
    AddSubmonoid (ℕ → B) :=
  let R := Localization (equivariantChowDenominators.{0} 1)
  AddSubmonoid.closure {f | ∃ a : ℤ → B, (∀ k : ℤ, k < 0 → f (-k-1).toNat = a k) ∧
    ∃ (X : AffineEquivariantDMStack ℂ 1)
      (line : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X)
      (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
      (w : ℂˣ) (cycle : LocalizedEquivariantChow X)
      (push : LocalizedEquivariantChow X →+ B),
      let tχ : Rˣ := (isUnit_algebraMap_characterGenerator hχ).unit
      let charLine := stackFiniteLocallyFree_pullback
        (stackActionQuotientForget T' X.stack X.action).left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm χ)
      let C := Module.End R (LocalizedEquivariantChow X)
      (∀ x, ∀ t : x.base, (line.pullback x).rank t = 1) ∧
      IsNilpotent (localizedEquivariantChernCap X line 1) ∧
      ∀ ψ : Cˣ, ↑ψ = localizedEquivariantChernCap X
          (stackFiniteLocallyFree_tensor line charLine) 1 →
        let u := Units.map (algebraMap R C).toMonoidHom tχ⁻¹ * ψ
        ∀ k : ℤ, a k =
          (↑(w ^ (-k - 1)) : ℂ) • push ((↑(u ^ (-k - 1)) : C) cycle)}

/-- Linear operations independent of the last descendant preserve cap moments. -/
theorem bigJFixed_moment_map {B D : Type} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup D] [Module ℂ D] (L : B →ₗ[ℂ] D) {f : ℕ → B}
    (hf : f ∈ bigJFixed_moment_span B) :
    (fun j => L (f j)) ∈ bigJFixed_moment_span D := by
  unfold bigJFixed_moment_span at hf ⊢
  induction hf using AddSubmonoid.closure_induction with
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact (zero_mem (bigJFixed_moment_span D) : (0 : ℕ → D) ∈ bigJFixed_moment_span D)
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, map_add]
    exact add_mem hx hy
  | mem x hx =>
    obtain ⟨a,ha,X,line,χ,hχ,w,z,p,hl,hn,h⟩ := hx
    refine AddSubmonoid.subset_closure ⟨fun k => L (a k), fun k hk => congrArg L (ha k hk),
      X,line,χ,hχ,w,z,L.toAddMonoidHom.comp p,hl,hn,?_⟩
    intro ψ hψ u k
    dsimp only
    rw [h ψ hψ k, map_smul]
    rfl

/-- Undo the index shift after continuing each normalized cap moment to all
integer indices. Only the negative indices need to agree with the input. -/
theorem bigJFixed_moment_extend {B : Type} [AddCommGroup B] [Module ℂ B]
    (shift : ℤ → B →ₗ[ℂ] B) (hs : ∀ k x, shift k (shift (-k) x) = x)
    (f : ℕ → B) (hf : (fun j : ℕ => shift (-(j : ℤ)-1) (f j)) ∈ bigJFixed_moment_span B) :
    let R := Localization (equivariantChowDenominators.{0} 1)
    let moment (a : ℤ → B) :=
      ∃ (X : AffineEquivariantDMStack ℂ 1)
        (line : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X)
        (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
        (w : ℂˣ) (cycle : LocalizedEquivariantChow X)
        (push : LocalizedEquivariantChow X →+ B),
        let tχ : Rˣ := (isUnit_algebraMap_characterGenerator hχ).unit
        let charLine := stackFiniteLocallyFree_pullback
          (stackActionQuotientForget T' X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm χ)
        let C := Module.End R (LocalizedEquivariantChow X)
        (∀ x, ∀ t : x.base, (line.pullback x).rank t = 1) ∧
        IsNilpotent (localizedEquivariantChernCap X line 1) ∧
        ∀ ψ : Cˣ, ↑ψ = localizedEquivariantChernCap X
            (stackFiniteLocallyFree_tensor line charLine) 1 →
          let u := Units.map (algebraMap R C).toMonoidHom tχ⁻¹ * ψ
          ∀ k : ℤ, shift k (a k) =
            (↑(w ^ (-k - 1)) : ℂ) • push ((↑(u ^ (-k - 1)) : C) cycle)
    ∃ (r : ℕ) (moving : Fin r → ℤ → B),
      (∀ j, moment (moving j)) ∧ ∀ k : ℤ, k < 0 → f (-k-1).toNat = ∑ j, moving j k := by
  intro R moment
  unfold bigJFixed_moment_span at hf
  obtain ⟨l,hl,he⟩ := AddSubmonoid.exists_list_of_mem_closure hf
  have hterm (j : Fin l.length) : ∃ b : ℤ → B, moment b ∧
      ∀ k : ℤ, k < 0 → b k = shift (-k) (l.get j (-k-1).toNat) := by
    obtain ⟨a,ha,X,line,χ,hχ,w,z,p,hl',hn,h⟩ := hl (l.get j) (List.get_mem _ _)
    refine ⟨fun k => shift (-k) (a k), ⟨X,line,χ,hχ,w,z,p,hl',hn,?_⟩,
      fun k hk => congrArg (shift (-k)) (ha k hk).symm⟩
    intro ψ hψ u k
    rw [hs]
    exact h ψ hψ k
  choose moving hm heq using hterm
  refine ⟨l.length,moving,hm,fun k hk => ?_⟩
  rw [Finset.sum_congr rfl (fun j _ => heq j k hk), ← map_sum, ← Finset.sum_apply,
    ← List.sum_ofFn, List.ofFn_get, he]
  dsimp only
  rw [show -(((-k-1).toNat : ℕ) : ℤ)-1 = - -k by omega, hs]

end HodgeAtoms
