module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate_public.complexChartCoordinate

@[expose] public section

noncomputable section

open AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms


/-- The transported chart coordinate is the homogeneous fraction `x_j / x_k`. -/
theorem complexChartCoordinate_eq_mk {n : ℕ} {R : Type*} [CommRing R] (k j : Fin (n + 1)) :
    complexChartCoordinate k j =
      HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X R k)) 1
        (MvPolynomial.X j)
        (by
          simpa using ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
            (MvPolynomial.isHomogeneous_X R j))) := by
  have key : ∀ (s : MvPolynomial (Fin (n + 1)) R) (hs : s = MvPolynomial.X k)
      (c : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) s)
      (hsd : s ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1)
      (y : MvPolynomial (Fin (n + 1)) R)
      (hy : y ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (1 • 1))
      (_ : c = HomogeneousLocalization.Away.mk
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) hsd 1 y hy)
      (y' : MvPolynomial (Fin (n + 1)) R) (_ : y = y')
      (hX : MvPolynomial.X k ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1)
      (hy' : y' ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (1 • 1)),
      (hs ▸ c : HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X k)) =
        HomogeneousLocalization.Away.mk
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) hX 1 y' hy' := by
    intro s hs c hsd y hy hc y' hyy hX hy'
    subst hs
    subst hyy
    subst hc
    rfl
  have hXk : (MvPolynomial.X k : ComplexProjectiveSpace.UniversalRing.{0} n) ∈
      ComplexProjectiveSpace.UniversalGrading.{0} n 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X _ k)
  have hXj : (MvPolynomial.X j : ComplexProjectiveSpace.UniversalRing.{0} n) ∈
      ComplexProjectiveSpace.UniversalGrading.{0} n (1 • 1) := by
    simpa using ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) j))
  let f : ULift.{0} ℤ →+* R := (Int.castRingHom R).comp ULift.ringEquiv.toRingHom
  let φ : ComplexProjectiveSpace.UniversalGrading.{0} n →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R :=
    { toRingHom := MvPolynomial.map f
      map_mem := fun {d x} hx => (MvPolynomial.mem_homogeneousSubmodule d _).2
        (((MvPolynomial.mem_homogeneousSubmodule d x).1 hx).map f) }
  have hm : HomogeneousLocalization.Away.map φ (MvPolynomial.X k)
      (ComplexProjectiveSpace.chartCoordinate.{0} k j) =
      HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (φ.map_mem hXk) 1 (φ (MvPolynomial.X j)) (φ.map_mem hXj) :=
    HomogeneousLocalization.Away.map_mk φ (MvPolynomial.X k) hXk 1 (MvPolynomial.X j) hXj
  exact key (φ (MvPolynomial.X k)) (MvPolynomial.map_X f k) _ (φ.map_mem hXk)
    (φ (MvPolynomial.X j)) (φ.map_mem hXj) hm (MvPolynomial.X j) (MvPolynomial.map_X f j) _ _

end HodgeAtoms
