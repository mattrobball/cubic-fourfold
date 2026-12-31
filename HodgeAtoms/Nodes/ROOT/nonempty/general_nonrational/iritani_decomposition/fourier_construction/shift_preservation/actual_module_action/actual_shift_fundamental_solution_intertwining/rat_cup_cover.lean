module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv
import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import SymplecticGeometry.AlgebraicTopology.Cohomology.Cup.OpenCover

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped DirectSum

namespace HodgeAtoms

/-- If two classes in the ordinary rational cohomology ring of a topological space restrict to
zero on the two open sets of an open cover, their product is zero. -/
theorem ordinaryCohomologyRing_rat_mul_eq_zero_of_cover
    {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (x y : OrdinaryCohomologyRing X ℚ)
    (hx : ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal U) x = 0)
    (hy : ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal V) y = 0) :
    x * y = 0 := by
  classical
  have hxmap : ∀ p : ℕ,
      TopCat.singularCohomologyMap
        (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (ContinuousMap.subtypeVal U)) p (x p) = 0 := by
    intro p
    have hcomp : (ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal U) x) p = 0 := by
      simpa using congrArg (fun z : OrdinaryCohomologyRing U ℚ => z p) hx
    have hdeg := (HodgeAtoms.Stack.ordinaryCohomologyPullback_apply (K := ℚ)
      (X := TopCat.of U) (Z := TopCat.of X)
      (f := TopCat.ofHom (ContinuousMap.subtypeVal U)) x p).symm.trans hcomp
    exact hdeg
  have hymap : ∀ q : ℕ,
      TopCat.singularCohomologyMap
        (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (ContinuousMap.subtypeVal V)) q (y q) = 0 := by
    intro q
    have hcomp : (ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal V) y) q = 0 := by
      simpa using congrArg (fun z : OrdinaryCohomologyRing V ℚ => z q) hy
    have hdeg := (HodgeAtoms.Stack.ordinaryCohomologyPullback_apply (K := ℚ)
      (X := TopCat.of V) (Z := TopCat.of X)
      (f := TopCat.ofHom (ContinuousMap.subtypeVal V)) y q).symm.trans hcomp
    exact hdeg
  have hterm : ∀ (p q : ℕ)
      (a : (TopCat.of X).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (b : (TopCat.of X).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      TopCat.singularCohomologyMap
        (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (ContinuousMap.subtypeVal U)) p a = 0 →
      TopCat.singularCohomologyMap
        (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (ContinuousMap.subtypeVal V)) q b = 0 →
      ((DirectSum.of (fun d : ℕ => ((TopCat.of X).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) p a :
        OrdinaryCohomologyRing X ℚ) *
        DirectSum.of (fun d : ℕ => ((TopCat.of X).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) q b) = 0 := by
    intro p q a b ha hb
    rw [(HodgeAtoms.singularCohomologyCupAlgebra (TopCat.of X) ℚ).1 p q a b]
    have hcup := TopCat.singularCup_eq_zero_of_union_eq_univ (X := TopCat.of X)
      (C := ModuleCat.{0} ℚ)
      (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ) (L := ModuleCat.of ℚ ℚ)
      ℚ ((λ_ (ModuleCat.of ℚ ℚ)).inv) ((λ_ (ModuleCat.of ℚ ℚ)).hom)
      (U := U) (V := V) hU hV hUV
      (p := p) (q := q) (n := p + q) rfl (a := a) (b := b) ha hb
    rw [hcup]
    exact map_zero (DirectSum.of (fun d : ℕ => ((TopCat.of X).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) (p + q))
  have hxsum := DirectSum.sum_support_of x
  have hysum := DirectSum.sum_support_of y
  calc
    x * y = (∑ i ∈ x.support, DirectSum.of (fun d : ℕ => ((TopCat.of X).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) i (x i)) * y := by
      rw [hxsum]
    _ = ∑ i ∈ x.support, DirectSum.of (fun d : ℕ => ((TopCat.of X).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) i (x i) * y := by
      rw [Finset.sum_mul]
    _ = ∑ i ∈ x.support, DirectSum.of (fun d : ℕ => ((TopCat.of X).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) i (x i) *
        (∑ j ∈ y.support, DirectSum.of (fun d : ℕ => ((TopCat.of X).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) j (y j)) := by
      rw [hysum]
    _ = ∑ i ∈ x.support, ∑ j ∈ y.support,
          DirectSum.of (fun d : ℕ => ((TopCat.of X).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) i (x i) *
          DirectSum.of (fun d : ℕ => ((TopCat.of X).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) j (y j) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
    _ = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      refine Finset.sum_eq_zero ?_
      intro j _
      exact hterm i j (x i) (y j) (hxmap i) (hymap j)

end HodgeAtoms
