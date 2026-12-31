module
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceSectionMultiplication

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentThree.PseudoCoherentByPseudoCoherentTwists
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.PerfectDerivedPullback
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionUnconditional
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.CriteriaQuasiCompact
import HodgeAtoms.Nodes.«def».scheme_grr.projection_perfect
import HodgeAtoms.Nodes.«def».scheme_grr.projection_twist_equiv
import HodgeAtoms.Nodes.«def».scheme_grr.projection_twist_cancel
import HodgeAtoms.Nodes.«def».scheme_grr.projection_evaluation
import HodgeAtoms.Nodes.«def».scheme_grr.projection_untwist
import HodgeAtoms.Nodes.«def».scheme_grr.projection_hopfian
import HodgeAtoms.Nodes.«def».scheme_grr.projection_twist_zero
import HodgeAtoms.Nodes.«def».scheme_grr.projection_twist_negative

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)
open scoped TensorProduct
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
universe u
attribute [local instance 10000] HasDerivedCategory.standard

namespace HodgeAtoms.SchemeGRR

theorem projectionStep (T : Scheme.{u}) [IsLocallyNoetherian T] (n : ℕ) [Flat (projectiveSpaceOver n T ↘ T)] [IsProper (projectiveSpaceOver n T ↘ T)] :
    let X := projectiveSpaceOver n T
    let π := X ↘ T
    let test := fun (i : ℕ) (K : DerivedCategory X.Modules) =>
      (derivedPushforwardModules π).obj (derivedTwist K (twistOver n T (i : ℤ)))
    let gen := fun (i : ℕ) (E : DerivedCategory T.Modules) =>
      derivedTwist ((derivedPullback π.toLRSHom.toShHom).obj E) (twistOver n T (-(i : ℤ)))
    let perf := fun K => IsPerfect (X := X.toRingedSpace) K
    ∀ (i : ℕ), i ≤ n → ∀ K, perf K → (∀ l < i, IsZero (test l K)) →
        ∃ (E : DerivedCategory T.Modules) (_ : IsPerfect (X := T.toRingedSpace) E)
          (_ : perf (gen i E)) (D : DerivedCategory X.Modules)
          (a : gen i E ⟶ K) (b : K ⟶ D) (c : D ⟶ (gen i E)⟦(1 : ℤ)⟧),
          Triangle.mk a b c ∈ distTriang _ ∧ ∀ l < i+1, IsZero (test l D) := by
  intro X π test gen perf i hi K hK hprev
  let R := derivedPushforwardModules π
  let L := derivedPullback π.toLRSHom.toShHom
  let Z := derivedTwist K (twistOver n T (i : ℤ))
  let E := R.obj Z
  have hE : IsPerfect (X := T.toRingedSpace) E :=
    projectionPerfect π Z (isPerfect_derivedTwist hK _)
  have hg : perf (gen i E) := isPerfect_derivedTwist
    (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback
      π.toLRSHom.toShHom E hE) _
  obtain ⟨F, cs, ht, hF⟩ := projectionTwistEquiv (twistOver n T (i : ℤ))
  have u := (projectionUntwist T n (L.obj E)).some
  have v := (projectionTwistCancel T n (L.obj E) (-(i : ℤ)) (i : ℤ)).some
  rw [neg_add_cancel] at v
  have adj : L ⊣ R :=
    Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction π.toLRSHom.toShHom
  obtain ⟨a, ha⟩ := projectionEvaluation adj F K (gen i E) Z (hF K).some
    ((hF _).some ≪≫ v ≪≫ u)
    (R.mapIso u.symm ≪≫ (projectionTwistZero T n E hE).some)
    (projectionHopfian T E hE)
  obtain ⟨D, b, c, hΔ⟩ := distinguished_cocone_triangle a
  refine ⟨E, hE, hg, D, a, b, c, hΔ, ?_⟩
  let Δ : Triangle (DerivedCategory X.Modules) := Triangle.mk a b c
  intro l hl
  rcases Nat.lt_succ_iff.mp hl |>.eq_or_lt with rfl | hlt
  · have htr := R.map_distinguished _ (F.functor.map_distinguished Δ hΔ)
    exact ((Triangle.isZero₃_iff_isIso₁ _ htr).2 ha).of_iso (R.mapIso (hF D).some.symm)
  · obtain ⟨B, cb, hb, hB⟩ := projectionTwistEquiv (twistOver n T (l : ℤ))
    have htr := R.map_distinguished _ (B.functor.map_distinguished Δ hΔ)
    have hc := (projectionTwistCancel T n (L.obj E) (-(i : ℤ)) (l : ℤ)).some
    rw [show -(i : ℤ) + (l : ℤ) = -((i-l : ℕ) : ℤ) by omega] at hc
    have hs : IsZero (R.obj (B.functor.obj (gen i E))) :=
      (projectionTwistNegative T n (i-l) (by omega) (by omega) E hE).of_iso
        (R.mapIso ((hB _).some ≪≫ hc))
    have htgt := (hprev l hlt).of_iso (R.mapIso (hB K).some)
    have hiso : IsIso (R.map (B.functor.map a)) := by
      rw [hs.eq_of_src (R.map (B.functor.map a)) (hs.iso htgt).hom]
      infer_instance
    exact ((Triangle.isZero₃_iff_isIso₁ _ htr).2 hiso).of_iso (R.mapIso (hB D).some.symm)

end HodgeAtoms.SchemeGRR
