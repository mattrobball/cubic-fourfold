module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.api
public import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual
import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual.api
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Algebra.Ring.Defs

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped Classical

namespace HodgeAtoms

local notation "Hβ(" K ":" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

/-- The finite-stage rational cap, pushforward and Poincaré duality is linear in the total
cohomology insertion. -/
theorem virtualBorelPushforward_linear
    (K : Type) [CommRing K] {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (virtualClass : Homology K X v) :
    ∃ L : DirectSum ℕ (Hβ(K : X)) →ₗ[K]
        DirectSum ℕ (fun j => ↥(Cohomology K (TopCat.of B) j)),
      ∀ α, L α = virtualBorelPushforward K b v orientation p virtualClass α := by
  classical
  let pd (k : ℕ) (hk : k ≤ b) :
      Homology K (TopCat.of B) k →ₗ[K] Cohomology K (TopCat.of B) (b - k) :=
    { toFun := fun x => poincareDual K b B orientation k hk x
      map_add' := by
        intro x y
        refine (poincareDualExistsUnique K b B orientation k hk (x + y)).unique
          (poincareDual_spec K b B orientation k hk (x + y)) ?_
        rw [map_add, LinearMap.add_apply, poincareDual_spec, poincareDual_spec]
      map_smul' := by
        intro c x
        refine (poincareDualExistsUnique K b B orientation k hk (c • x)).unique
          (poincareDual_spec K b B orientation k hk (c • x)) ?_
        rw [map_smul, LinearMap.smul_apply, RingHom.id_apply, poincareDual_spec] }
  have hpd : ∀ (k : ℕ) (hk : k ≤ b) (x : Homology K (TopCat.of B) k),
      pd k hk x = poincareDual K b B orientation k hk x := fun k hk x => rfl
  let term (j : ℕ) :
      Hβ(K : X) j →ₗ[K] DirectSum ℕ (fun k => ↥(Cohomology K (TopCat.of B) k)) :=
    if h : j ≤ v ∧ v - j ≤ b then
      (DirectSum.lof K ℕ (fun k => ↥(Cohomology K (TopCat.of B) k)) (b - (v - j))).comp <|
        (pd (v - j) h.2).comp <|
          (homologyMap K (v - j) p).comp <|
            (LinearMap.applyₗ virtualClass).comp <|
              (ModuleCat.homLinearEquiv (S := K)).toLinearMap.comp <|
                X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                  j (v - j) v (Nat.add_sub_of_le h.1)
    else 0
  refine ⟨DFinsupp.lsum K term, fun α => ?_⟩
  rw [virtualBorelPushforward_apply, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h : j ≤ v ∧ v - j ≤ b
  · change term j (α j) = _
    rw [dif_pos h]
    simp only [term, dif_pos h, LinearMap.comp_apply]
    rw [DirectSum.lof_eq_of, hpd, LinearMap.applyₗ_apply_apply]
    rfl
  · rw [dif_neg h]
    have h' : ¬(j ≤ v ∧ v ≤ b + j) := by
      rintro ⟨h1, h2⟩
      exact h ⟨h1, by omega⟩
    simp [term, h']

end HodgeAtoms
