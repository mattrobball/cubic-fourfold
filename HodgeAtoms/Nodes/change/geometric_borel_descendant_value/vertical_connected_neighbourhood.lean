module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.Noetherian

public section
open AlgebraicGeometry CategoryTheory Limits
namespace HodgeAtoms

/-- At any point of a locally finite type complex test scheme one may
lift to a connected fppf neighbourhood trivializing the principal coordinate. -/
theorem connectedPrincipalNeighbourhood {A U B : Scheme.{0}}
    (s : A ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (y : A ⟶ B) (π : U ⟶ B) [Surjective π] [Flat π] [LocallyOfFinitePresentation π] (t : A) :
    ∃ (V : Scheme.{0}) (f : V ⟶ A) (v : V) (u : V ⟶ U),
      f v = t ∧ Flat f ∧ LocallyOfFinitePresentation f ∧ f ≫ y = u ≫ π ∧
      ConnectedSpace V ∧ Nonempty (ComplexPoint (Over.mk (f ≫ s))) := by
  let P := pullback y π
  let p := pullback.fst y π
  let q := pullback.snd y π
  obtain ⟨w,hw⟩ := p.surjective t
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (p ≫ s)
  let D : P.Opens := ⟨connectedComponent w,isOpen_connectedComponent⟩
  let f := D.ι ≫ p
  have hD : ConnectedSpace D.toScheme :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := w))
  refine ⟨_,f,⟨w,mem_connectedComponent⟩,D.ι ≫ q,hw,inferInstance,inferInstance,?_,hD,?_⟩
  · rw [show f = D.ι ≫ p from rfl,Category.assoc,Category.assoc,pullback.condition]
  have : JacobsonSpace D.toScheme := LocallyOfFiniteType.jacobsonSpace (f ≫ s)
  obtain ⟨z,_,hz⟩ := nonempty_inter_closedPoints (X := D.toScheme) (Z := Set.univ)
    Set.univ_nonempty isOpen_univ.isLocallyClosed
  obtain ⟨l,hl⟩ := (pointEquivClosedPoint (f ≫ s)).symm ⟨z,hz⟩
  exact ⟨Over.homMk l hl⟩

end HodgeAtoms
