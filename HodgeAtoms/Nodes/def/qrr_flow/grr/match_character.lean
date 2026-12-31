module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_projection
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.Concepts.clopen_chern_refinement
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

open scoped IsMulCommutative

theorem qrrCharacterTransport {X Y : StackOver (Spec (.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule X.X) (G : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ) (hF : ∀ z t, (F.pullback z).rank t = r) (hG : ∀ z t, (G.pullback z).rank t = r)
    (σ : ℤ → ℤ) (hs : ∀ m k : ℤ, σ m - k = σ (m-k))
    (A : ∀ m, rationalChowGroup X.X m →ₗ[ℚ] rationalChowGroup Y.X (σ m))
    (hc : ∀ (m : ℤ) (x : rationalChowGroup X.X m) (j : ℕ),
      DirectSum.lof ℚ ℤ _ _ (chernOperationsDMStacks Y hY G r hG j _ (A m x)) =
      DirectSum.lof ℚ ℤ _ _ (A _ (chernOperationsDMStacks X hX F r hF j m x)))
    (m : ℤ) (x : rationalChowGroup X.X m) (j : ℕ) :
    DirectSum.lof ℚ ℤ _ _ ((dmStackChernCharacter Y hY).1 G r hG j _ (A m x)) =
    DirectSum.lof ℚ ℤ _ _ (A _ ((dmStackChernCharacter X hX).1 F r hF j m x)) := by
  let R : CH[X] →ₗ[ℚ] CH[Y] := DirectSum.toModule ℚ ℤ _ fun n =>
    (DirectSum.lof ℚ ℤ _ _).comp (A n)
  have hr (n : ℤ) (z : rationalChowGroup X.X n) :
      R (DirectSum.lof ℚ ℤ _ n z) = DirectSum.lof ℚ ℤ _ _ (A n z) := by
    exact DirectSum.toModule_lof ℚ (φ := fun t => (DirectSum.lof ℚ ℤ _ _).comp (A t)) n z
  let c : Fin r → Module.End ℚ CH[X] := fun i => chernOperationTotal X hX F r hF (i + 1)
  let d : Fin r → Module.End ℚ CH[Y] := fun i => chernOperationTotal Y hY G r hG (i + 1)
  have : IsMulCommutative (Algebra.adjoin ℚ (Set.range c)) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
      exact chernOperationTotal_commute X hX F F r r hF hF (a+1) (b+1)
  have : IsMulCommutative (Algebra.adjoin ℚ (Set.range d)) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
      exact chernOperationTotal_commute Y hY G G r r hG hG (a+1) (b+1)
  have comm (i : Fin r) : R.comp (c i) = (d i).comp R := by
    refine DirectSum.linearMap_ext ℚ fun n => LinearMap.ext fun z => ?_
    dsimp only [LinearMap.comp_apply, c, d]
    rw [chernOperationTotal_lof, hr, hr, chernOperationTotal_lof]
    exact (hc n z _).symm
  let proj (Z : StackOver (Spec (.of ℂ))) (n : ℤ) : Module.End ℚ CH[Z] :=
    (DirectSum.lof ℚ ℤ _ n).comp (DirectSum.component ℚ ℤ _ n)
  have hp : (proj Y (σ m - j)).comp R = R.comp (proj X (m-j)) := by
    rw [hs]
    refine DirectSum.linearMap_ext ℚ fun n => LinearMap.ext fun z => ?_
    simp only [proj, LinearMap.comp_apply, hr]
    by_cases he : n = m - j
    · subst n
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    have hn : σ n ≠ σ (m-j) := by
      have a := hs n (n-(m-j))
      rw [sub_sub_cancel] at a
      omega
    simp only [DirectSum.component.of, dite_eq_right he, dite_eq_right hn, map_zero]
  have eq := linearMap_aeval_adjoin_apply R c d (fun i z => LinearMap.congr_fun (comm i) z)
    (TauCeti.chernCharacterPolynomial r j) (DirectSum.lof ℚ ℤ _ m x)
  rw [(dmStackChernCharacter_def Y hY).1, (dmStackChernCharacter_def X hX).1,
    chernPolynomialOperation_apply, chernPolynomialOperation_apply, ← hr, ← hr]
  exact (congrArg (proj Y (σ m - j)) eq.symm).trans (LinearMap.congr_fun hp _)

end HodgeAtoms
