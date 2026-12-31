module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import StacksFrontier.AlgebraicGeometry.Smooth.SmoothAtSpec
import StacksFrontier.RingTheory.Smoothing.ElkikSingularIdeal

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti Stacks.InfinitesimalLifting

/-- A field-valued nonsmooth point of the standard nodal family has both
coordinates equal to zero. -/
theorem nodeChart_coord_eq_zero {A K : Type u} [CommRing A] [Field K] (c : A)
    (φ : NodeAlgebra A c →+* K)
    (hn : ¬ SmoothAt (Spec.map (CommRingCat.ofHom (algebraMap A (NodeAlgebra A c))))
      (PrimeSpectrum.comap φ (IsLocalRing.closedPoint K))) (i : Fin 2) :
    φ (NodeAlgebra.coord c i) = 0 := by
  let q : PrimeSpectrum (NodeAlgebra A c) :=
    PrimeSpectrum.comap φ (IsLocalRing.closedPoint K)
  by_contra h
  have hi : q ∈ PrimeSpectrum.basicOpen (NodeAlgebra.coord c i) := by
    change φ (NodeAlgebra.coord c i) ∉ IsLocalRing.maximalIdeal K
    rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  apply hn
  exact (smoothAt_specMap_iff (R := A) q).mpr
    ((Stacks.Smoothing.mem_smoothLocus_iff_smoothAt (R := A) q).mp
      (NodeAlgebra.basicOpen_coord_subset_smoothLocus c i hi))

end HodgeAtoms.Stack
