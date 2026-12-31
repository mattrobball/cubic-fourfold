module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_good_pair
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import StacksFrontier.Topology.Dimension.NowhereDense
import StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- A good pair whose open torsor is required to have complement of positive codimension has a
nonempty open torsor. Otherwise the complement would be the whole affine space and the
codimension inequality would force the codimension to be zero. -/
theorem edidinGrahamGoodPair_openTorsor_nonempty {K : Type u} [Field K] {t c : ℕ} (hc : 0 < c)
    (a : EdidinGrahamGoodPair
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t)))) c) :
    letI := a.action
    Nonempty a.openTorsor.E.left := by
  letI := a.action
  by_contra h
  have hrange : Set.range a.openTorsor.eps.left = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rcases hx with ⟨e, rfl⟩
    exact h ⟨e⟩
  have hcomp : (Set.range a.openTorsor.eps.left)ᶜ =
      (Set.univ : Set (AffineSpace (ULift.{u} (Fin a.dimension))
        (Spec (CommRingCat.of K)))) := by
    rw [hrange]
    simp
  have hcod := a.codimension
  rw [hcomp] at hcod
  rw [Stacks.topologicalKrullDim_univ] at hcod
  have hdim : topologicalKrullDim
      (AffineSpace (ULift.{u} (Fin a.dimension)) (Spec (CommRingCat.of K))) =
      (a.dimension : WithBot ℕ∞) :=
    Stacks.AlgebraicGeometry.topologicalKrullDim_affineSpace_fin K a.dimension
  rw [hdim] at hcod
  have hle : a.dimension + c ≤ a.dimension := by
    exact_mod_cast hcod
  omega

end HodgeAtoms.Stack
