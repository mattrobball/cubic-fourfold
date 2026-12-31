module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.cap_base_change
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped Classical

namespace HodgeAtoms

local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

variable {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (p : X ⟶ TopCat.of B)

/-- Evaluate a homogeneous insertion with a prescribed remaining homological degree. -/
theorem virtualBorelPushforward_of_remaining {v i r : ℕ} (h : i + r = v) (hr : r ≤ b)
    (z : Homology ℂ X v) (x : Hβ(X) i) :
    virtualBorelPushforward ℂ b v o p z (DirectSum.of (Hβ(X)) i x) =
      DirectSum.of (fun k => ↥(Cohomology ℂ (TopCat.of B) k)) (b - r)
        (poincareDual ℂ b B o r hr
          (homologyMap ℂ r p
            ((X.singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              i r v h x).hom z))) := by
  have he : r = v - i := by omega
  subst r
  rw [virtualBorelPushforward_of, dite_eq_left (show i ≤ v ∧ v - i ≤ b by omega)]

/-- Capping the virtual class by a pulled-back degree-two class multiplies the
pushforward by that class. The two virtual dimensions differ by two. -/
theorem virtualBorelPushforward_cap_degree_two {v n : ℕ} (h : 2 + v = n)
    (z : Homology ℂ X n) (l : Hβ(TopCat.of B) 2) (α : DirectSum ℕ (Hβ(X))) :
    cohomologyInvTotal (virtualBorelPushforward ℂ b v o p
      ((X.singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        2 v n h ((TopCat.singularCohomologyMap p 2).hom l)).hom z) α) =
      cupL l (virtualBorelPushforward ℂ b n o p z α) := by
  rw [← virtualBorelPushforward_cup_degree_two]
  apply congrArg
  let w : Homology ℂ X v :=
    (X.singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
      2 v n h ((TopCat.singularCohomologyMap p 2).hom l)).hom z
  change virtualBorelPushforward ℂ b v o p w α =
    virtualBorelPushforward ℂ b n o p z (cupIn p l α)
  induction α using DirectSum.induction_on with
  | zero =>
    obtain ⟨L, hL⟩ := virtualBorelPushforward_linear ℂ b v o p w
    obtain ⟨M, hM⟩ := virtualBorelPushforward_linear ℂ b n o p z
    rw [map_zero, ← hL, ← hM, map_zero, map_zero]
  | add x y hx hy =>
    rw [map_add, virtualBorelPushforward_add, virtualBorelPushforward_add, hx, hy]
  | of i x =>
    rw [cupIn_of]
    by_cases hi : i ≤ v ∧ v - i ≤ b
    · have hi' : i + (v - i) = v := Nat.add_sub_of_le hi.1
      have hn : i + 2 + (v - i) = n := by omega
      rw [virtualBorelPushforward_of_remaining b o p hi' hi.2,
        virtualBorelPushforward_of_remaining b o p hn hi.2]
      have he := singularCap_assoc_deg (show 2 + i = i + 2 by omega) h hi' hn
        ((TopCat.singularCohomologyMap p 2).hom l) x z
      exact congrArg (fun t : Homology ℂ X (v - i) =>
        DirectSum.of (fun k => ↥(Cohomology ℂ (TopCat.of B) k)) (b - (v - i))
          (poincareDual ℂ b B o (v - i) hi.2 (homologyMap ℂ (v - i) p t))) he
    · rw [virtualBorelPushforward_of, virtualBorelPushforward_of, dite_eq_right hi,
        dite_eq_right (show ¬ (i + 2 ≤ n ∧ n - (i + 2) ≤ b) by omega)]

end HodgeAtoms
