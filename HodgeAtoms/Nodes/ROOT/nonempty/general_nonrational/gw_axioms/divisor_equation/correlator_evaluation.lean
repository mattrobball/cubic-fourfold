module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Data.FinEnum.Option
import Mathlib.Topology.List

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack





/-- A primary correlator of negative virtual dimension vanishes. -/
theorem primaryCorrelator_eq_zero_of_neg (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hD : gwVirtualDimension Y n β < 0)
    (γ : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    primaryCorrelator Y n β γ = 0 := by
  unfold primaryCorrelator
  dsimp only
  split
  · rfl
  · rename_i d hd
    exfalso
    have h : gwVirtualDimension Y n β = (d : ℤ) := hd
    rw [h] at hD
    omega


/-- In a graded semiring, the degree `m = i + j` part of `u * x` for `u` homogeneous of degree `i`
only sees the degree `j` part of `x`. -/
theorem directSum_of_mul_apply_of_eq {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)]
    [DirectSum.GSemiring A] (i j m : ℕ) (hm : m = i + j) (u : A i) (x : ⨁ r, A r) :
    (DirectSum.of A i u * x) m = (DirectSum.of A i u * DirectSum.of A j (x j)) m := by
  subst hm
  induction x using DirectSum.induction_on with
  | zero => simp
  | of r y =>
      by_cases h : r = j
      · subst h
        simp
      · rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega),
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero, mul_zero]
        rfl
  | add x y hx hy =>
      simp only [mul_add, DirectSum.add_apply, hx, hy, map_add]

/-- In a graded semiring, `u * x` has no part in degree below that of the homogeneous `u`. -/
theorem directSum_of_mul_apply_of_lt {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)]
    [DirectSum.GSemiring A] (i m : ℕ) (hm : m < i) (u : A i) (x : ⨁ r, A r) :
    (DirectSum.of A i u * x) m = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of r y =>
      rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
  | add x y hx hy =>
      simp only [mul_add, DirectSum.add_apply, hx, hy, add_zero]

/-- Cohomology pullback sends a homogeneous class to the homogeneous pullback. -/
theorem ordinaryCohomologyPullback_lof (K : Type) [CommRing K] {X Z : TopCat.{0}} (f : X ⟶ Z)
    (r : ℕ) (x : Z.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) :
    ordinaryCohomologyPullback K f.hom
        (DirectSum.lof K ℕ
          (fun r => ↥(Z.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)) r x) =
      DirectSum.lof K ℕ
        (fun r => ↥(X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)) r
        (TopCat.singularCohomologyMap f r x) := by
  have h := congrArg (fun m => m (DirectSum.lof K ℕ
    (fun r => ↥(Z.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)) r x))
    (ordinaryCohomologyPullback_toLinearMap K f)
  exact h.trans (DirectSum.lmap_lof _ _ _)

end HodgeAtoms.Stack
