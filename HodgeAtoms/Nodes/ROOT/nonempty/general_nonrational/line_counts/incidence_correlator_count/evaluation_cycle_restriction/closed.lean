module

import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Nat.Upto
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.StarOrdered
import Mathlib.Topology.List
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UniformSpace.Closeds
import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.Ideal.AssociatedGraded


public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

namespace EvalCycleRestr

lemma schemePower2_lift_isClosedImmersion
    {B X P : Scheme.{0}} (f : X ⟶ B) (g : P ⟶ B)
    (i : X ⟶ P) [IsClosedImmersion i] (hi : i ≫ g = f)
    (hcond : (WidePullback.π (fun _ : Fin 2 => f) 0 ≫ i) ≫ g =
      (WidePullback.π (fun _ : Fin 2 => f) 1 ≫ i) ≫ g) :
    IsClosedImmersion
      (pullback.lift (WidePullback.π (fun _ : Fin 2 => f) 0 ≫ i)
        (WidePullback.π (fun _ : Fin 2 => f) 1 ≫ i) hcond) := by
  let ePair : widePullback B (fun _ : Fin 2 => X) (fun _ : Fin 2 => f) ≅ pullback f f :=
    { hom := pullback.lift (WidePullback.π (fun _ : Fin 2 => f) 0)
        (WidePullback.π (fun _ : Fin 2 => f) 1)
        ((WidePullback.π_arrow _ 0).trans (WidePullback.π_arrow _ 1).symm)
      inv := WidePullback.lift (pullback.fst f f ≫ f)
        (fun j => Fin.cases (pullback.fst f f) (fun _ => pullback.snd f f) j)
        (fun j => by
          fin_cases j
          · exact rfl
          · exact pullback.condition.symm)
      hom_inv_id := by
        apply WidePullback.hom_ext
        · intro j; fin_cases j
          · erw [Category.assoc, WidePullback.lift_π, Category.id_comp]; exact pullback.lift_fst _ _ _
          · erw [Category.assoc, WidePullback.lift_π, Category.id_comp]; exact pullback.lift_snd _ _ _
        · erw [Category.assoc, WidePullback.lift_base, Category.id_comp,
            ← Category.assoc, pullback.lift_fst, WidePullback.π_arrow]
      inv_hom_id := by
        apply pullback.hom_ext
        · erw [Category.assoc, pullback.lift_fst, Category.id_comp, WidePullback.lift_π]; rfl
        · erw [Category.assoc, pullback.lift_snd, Category.id_comp, WidePullback.lift_π]; rfl }
  let mapPair : pullback f f ⟶ pullback g g :=
    pullback.map f f g g i i (𝟙 B) (by rw [Category.comp_id, hi]) (by rw [Category.comp_id, hi])
  have hEq : pullback.lift (WidePullback.π (fun _ : Fin 2 => f) 0 ≫ i)
      (WidePullback.π (fun _ : Fin 2 => f) 1 ≫ i) hcond = ePair.hom ≫ mapPair := by
    apply pullback.hom_ext
    · dsimp only [ePair, mapPair, pullback.map]
      erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · dsimp only [ePair, mapPair, pullback.map]
      erw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have hMapClosed : IsClosedImmersion mapPair := by
    let mid := pullback f g
    let m1 : pullback f f ⟶ mid :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i)
        (by rw [Category.assoc, hi, pullback.condition])
    let m2 : mid ⟶ pullback g g :=
      pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _)
        (by rw [Category.assoc, hi, pullback.condition])
    have hm1 : IsClosedImmersion m1 := by
      have hOuter : IsPullback (m1 ≫ pullback.fst f g) (pullback.snd f f) f (i ≫ g) := by
        rw [pullback.lift_fst, hi]; exact IsPullback.of_hasPullback f f
      exact MorphismProperty.of_isPullback
        (IsPullback.of_right hOuter (by simp [m1]) (IsPullback.of_hasPullback f g)).flip inferInstance
    have hm2 : IsClosedImmersion m2 := by
      have hOuter : IsPullback (m2 ≫ pullback.snd g g) (pullback.fst f g) g (i ≫ g) := by
        rw [pullback.lift_snd, hi]; exact (IsPullback.of_hasPullback f g).flip
      exact MorphismProperty.of_isPullback
        (IsPullback.of_right hOuter (by simp [m2]) (IsPullback.of_hasPullback g g).flip).flip inferInstance
    have hfac : mapPair = m1 ≫ m2 := by apply pullback.hom_ext <;> simp [mapPair, m1, m2]
    rw [hfac]; infer_instance
  rw [hEq]
  have : IsIso ePair.hom := Iso.isIso_hom ePair
  infer_instance

lemma closedImmersion_restrict_open
    {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i] (U : Y.Opens) :
    let iU : (i ⁻¹ᵁ U).toScheme ⟶ U.toScheme :=
      IsOpenImmersion.lift U.ι ((i ⁻¹ᵁ U).ι ≫ i) (by
        rintro _ ⟨x, rfl⟩; exact ⟨⟨i ((i ⁻¹ᵁ U).ι x), x.2⟩, rfl⟩)
    IsClosedImmersion iU := by
  intro iU
  have hiU_fac : iU ≫ U.ι = (i ⁻¹ᵁ U).ι ≫ i := IsOpenImmersion.lift_fac _ _ _
  have hpb : IsPullback iU (i ⁻¹ᵁ U).ι U.ι i := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hiU_fac
      (fun s => IsOpenImmersion.lift (i ⁻¹ᵁ U).ι s.snd (by
        rintro _ ⟨z, rfl⟩
        have hcomm : i (s.snd z) = U.ι (s.fst z) := by
          rw [← Scheme.Hom.comp_apply, ← s.condition, Scheme.Hom.comp_apply]
        have hmem : s.snd z ∈ i ⁻¹ᵁ U := by change i (s.snd z) ∈ U; rw [hcomm]; exact (s.fst z).2
        exact ⟨⟨s.snd z, hmem⟩, rfl⟩))
      (fun s => by
        rw [← cancel_mono U.ι, Category.assoc, hiU_fac, ← Category.assoc]
        erw [IsOpenImmersion.lift_fac]; exact s.condition.symm)
      (fun s => IsOpenImmersion.lift_fac _ _ _)
      (fun s m _ hm2 => by
        rw [← cancel_mono (i ⁻¹ᵁ U).ι, hm2]
        exact (IsOpenImmersion.lift_fac _ _ _).symm))
  exact MorphismProperty.of_isPullback hpb.flip inferInstance

end EvalCycleRestr

end HodgeAtoms
end
