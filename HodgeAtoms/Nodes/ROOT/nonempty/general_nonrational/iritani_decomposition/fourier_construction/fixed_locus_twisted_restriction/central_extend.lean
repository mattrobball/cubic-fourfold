module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.List.OfFn
public section
namespace HodgeAtoms
local notation "Poly(" A ")" => Polynomial (OrdinaryCohomologyRing A ℂ)
set_option quotPrecheck false
local notation "pb(" f ")" => (ordinaryCohomologyPullback ℂ f).toRingHom

/-- At the terminal matching all occupied marks carry their dual insertions.
The remaining insertions and the output descend along the same evaluation. -/
theorem bigJFixed_central_extend {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {n s : ℕ} {I : Type} (u : Fin n ↪ Fin s)
    (f : C(X,Y)) (g : Fin s → C(Y,Z)) (h : Fin s → C(X,Z))
    (hh : ∀ i, h i = (g i).comp f) (dual : I → OrdinaryCohomologyRing Z ℂ)
    (free : Fin s → Poly(Z)) (x : Fin n → Poly(X)) (r : Fin n → I) :
    let v := List.ofFn r
    let word : Fin s → Poly(X) := Function.extend u
      (fun j : Fin n => Option.elim (getElem? v j.val) (x j) (fun i =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (h (u j)) (dual i))))
      (fun i => (free i).map pb(h i))
    let p := Function.extend u (fun j => Polynomial.C (dual (r j))) free
    (List.ofFn word).prod = (List.ofFn fun i => (p i).map pb(g i)).prod.map pb(f) := by
  intro v word p
  rw [Polynomial.map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  change word i = ((p i).map pb(g i)).map pb(f)
  have comp : pb(h i) = pb(f).comp pb(g i) := by
    rw [hh]
    exact RingHom.ext fun a => ordinaryCohomologyPullback_comp f (g i) a
  rw [Polynomial.map_map, ← comp]
  unfold word p
  by_cases hi : ∃ j, u j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [u.injective.extend_apply, u.injective.extend_apply, Polynomial.map_C]
    have hj : v[j.val]? = some (r j) := by
      simp [v]
    rw [hj]
    rfl
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
end HodgeAtoms
