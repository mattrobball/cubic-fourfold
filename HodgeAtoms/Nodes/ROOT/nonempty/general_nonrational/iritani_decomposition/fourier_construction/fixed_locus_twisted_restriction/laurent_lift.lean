module

public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_test
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_pullback_id

public section
open AlgebraicTopology.Singular AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj Topology
namespace HodgeAtoms

theorem bigJFixed_laurent_lift (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] (d : ℕ) [SmoothOfRelativeDimension d Y.hom] [IsProper Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y) :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
    let Z := MulAction.fixedPoints ℂˣ (ComplexPoint Y)
    ∀ (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (tr : ∀ (t : ℂˣ) (v : F), t • v = v)
      (j : C(F,ComplexPoint Y)) (hj : ∀ (t : ℂˣ) (v : F), j (t • v) = t • j v)
      (_he : Topology.IsEmbedding j) (c : ConnectedComponents Z)
      (_hc : ∀ z : Z, ConnectedComponents.mk z = c ↔ ∃ v, j v = z.val),
    ∀ y : OrdinaryCohomologyRing F ℂ, ∃ (x : BorelCohomologyRing (ComplexPoint Y) ℂ) (n : ℕ),
      (∀ (A : Type) [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
      (f : C(A,ComplexPoint Y)) (hf : ∀ (t : ℂˣ) (v : A), f (t • v) = t • f v)
      (hz : ∀ v, f v ∈ Z),
      (∀ v, ConnectedComponents.mk (⟨f v, hz v⟩ : Z) ≠ c) →
        borelCohomologyRingPullback (R := ℂ) f hf x = 0) ∧
      ((borelTrivialActionPolynomialEquiv F tr).symm
        (borelCohomologyRingPullback (R := ℂ) j hj x)).toLaurent =
          LaurentPolynomial.C y * LaurentPolynomial.T n := by
  let : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  let : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  let Z := MulAction.fixedPoints ℂˣ (ComplexPoint Y)
  intro Z F _ _ _ tr j hj he c hc y
  obtain ⟨N,hN⟩ := bigJFixed_lift_test Y d a F tr j hj he c hc
  obtain ⟨x,hx,hz⟩ := hN (borelTrivialActionPolynomialEquiv F tr (Polynomial.C y))
  refine ⟨x,N,hz,?_⟩
  rw [hx, ← (borelTrivialActionPolynomialEquiv_spec F tr).2, ← map_pow, ← map_mul,
    RingEquiv.symm_apply_apply, Polynomial.X_pow_mul_C, Polynomial.toLaurent_C_mul_X_pow]

end HodgeAtoms
