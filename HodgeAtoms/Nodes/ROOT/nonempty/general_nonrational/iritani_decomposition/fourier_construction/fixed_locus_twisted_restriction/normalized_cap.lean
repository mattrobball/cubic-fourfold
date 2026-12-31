module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.tensor_torusCharacterLine_topChernCap_isUnit

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

universe u

/-- On a moving branch the cap by the cotangent line is a unit and,
after dividing by its character, differs from the identity by a nilpotent. -/
theorem bigJFixed_normalized_cap {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) X.stack X.action).X)
    (hV : ∀ x, ∀ t : x.base, (V.pullback x).rank t = 1)
    (χ : ULift.{u} (Fin r) →₀ ℤ) (hχ : χ ≠ 0)
    (hn : IsNilpotent (localizedEquivariantChernCap X V 1)) :
    let R := Localization (equivariantChowDenominators.{u} r)
    let w : Rˣ := (isUnit_algebraMap_characterGenerator hχ).unit
    let L := stackFiniteLocallyFree_pullback (stackActionQuotientForget
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) X.stack X.action).left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)
    ∃ ψ : (Module.End R (LocalizedEquivariantChow X))ˣ,
      ↑ψ = localizedEquivariantChernCap X (stackFiniteLocallyFree_tensor V L) 1 ∧
      IsNilpotent (1 - (↑w⁻¹ : R) • (ψ : Module.End R (LocalizedEquivariantChow X))) := by
  intro R w L
  have hL : ∀ x, ∀ t : x.base, (L.pullback x).rank t = 1 := by
    intro x t
    exact stackFiniteLocallyFree_pullback_rank _
      (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ) 1
      (fun y s => torusCharacterLine_rank χ y s) x t
  have hw : localizedEquivariantChernCap X L 1 =
      algebraMap R (Module.End R (LocalizedEquivariantChow X)) (w : R) := by
    unfold L
    refine (characterLine_localizedChernCap_eq X χ).trans ?_
    apply LinearMap.ext
    intro z
    rw [localizedEquivariantChowCap_coefficientMap, Module.algebraMap_end_apply]
    rfl
  have hu := tensor_torusCharacterLine_topChernCap_isUnit X V 1 hV χ hχ (by
    intro j hj
    rw [Finset.mem_Icc] at hj
    simpa only [le_antisymm hj.2 hj.1] using hn)
  refine ⟨hu.unit, hu.unit_spec, ?_⟩
  change IsNilpotent (1 - (↑w⁻¹ : R) •
    localizedEquivariantChernCap X (stackFiniteLocallyFree_tensor V L) 1)
  rw [localizedEquivariantChernCap_tensor_line X V L 1 hV hL, Finset.sum_range_succ,
    Finset.sum_range_one, localizedEquivariantChernCap_zero X V 1 hV, one_mul, Nat.sub_zero,
    pow_one, Nat.sub_self, pow_zero, mul_one, hw]
  have calcNil {D : Type u} {E : Type (u+1)} [CommRing D] [Ring E] [Algebra D E]
      (a : Dˣ) (y : E) (hy : IsNilpotent y) :
      IsNilpotent (1 - (↑a⁻¹ : D) • (algebraMap D E (a : D) + y)) := by
    rw [smul_add, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one, sub_add_cancel_left]
    obtain ⟨m, hm⟩ := hy
    exact IsNilpotent.neg ⟨m, by rw [smul_pow, hm, smul_zero]⟩
  exact calcNil w (localizedEquivariantChernCap X V 1) hn

end HodgeAtoms
