module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.change.geometricBorelDualPurity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.indicator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_restrict
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_zero_product

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

local notation "H" => BorelCohomologyRing (ComplexPoint Y.over) ℂ
local notation "Λ" => Polynomial ℂ

theorem bigJFixed_frobenius :
    letI : Module Λ H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (P : H ≃ₗ[Λ] Module.Dual Λ H)
      (_hP : ∀ x y : H, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (P x y))
      (u v : H), P u v = P (u * v) 1 := by
  let : Module Λ H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro P hP u v
  refine geometricBorelDescendantValue_unique Y borelLambda_aeval_punit_injective 3 0 _ _ _ _
      (hP u v) (IsGeometricBorelDescendantValue.zero_product Y (n := 2) _ _ _ _ (hP (u*v) 1) ?_)
  simp [List.ofFn_succ]


/-- Any class adjoint to a coefficientwise functional on a fixed component
restricts to zero on every trivial-action space mapping into the other components. -/
theorem bigJFixed_adjoint_zero (B : Over (Spec (CommRingCat.of ℂ))) [Smooth B.hom] [IsProper B.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X B) :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint B) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint B) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint B) := complexPoint_continuousSMul B
    let Z := MulAction.fixedPoints ℂˣ (ComplexPoint B)
    let M := BorelCohomologyRing (ComplexPoint B) ℂ
    letI : Module Λ M := Module.compHom M
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint B) ℂ)).toRingHom
    ∀ (P : M ≃ₗ[Λ] Module.Dual Λ M) (_hm : ∀ u v : M, P u v = P (u*v) 1)
      (c : ConnectedComponents Z)
      (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (tr : ∀ (t : ℂˣ) (v : F), t • v = v)
      (j : C(F,ComplexPoint B)) (hj : ∀ (t : ℂˣ) (v : F), j (t • v) = t • j v)
      (hz : ∀ v, j v ∈ Z) (_hc : ∀ v, ConnectedComponents.mk (⟨j v,hz v⟩ : Z) = c)
      (f : OrdinaryCohomologyRing F ℂ →ₗ[ℂ] ℂ) (K : M)
      (_hK : ∀ x n, (P K x).coeff n = f (((borelTrivialActionPolynomialEquiv F tr).symm
          (borelCohomologyRingPullback (R := ℂ) j hj x)).coeff n))
      (A : Type) [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
      (_ta : ∀ (t : ℂˣ) (v : A), t • v = v)
      (g : C(A,ComplexPoint B)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
      (ha : ∀ v, g v ∈ Z) (_h : ∀ v, ConnectedComponents.mk (⟨g v,ha v⟩ : Z) ≠ c),
      borelCohomologyRingPullback (R := ℂ) g hg K = 0 := by
  let _ := a
  let : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint B) :=
    CategoryTheory.Hom.mulAction _
  let : MulAction ℂˣ (ComplexPoint B) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint B) := complexPoint_continuousSMul B
  let Z := MulAction.fixedPoints ℂˣ (ComplexPoint B)
  intro Z M
  let : Module Λ M := Module.compHom M
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint B) ℂ)).toRingHom
  intro P hm c F _ _ _ tr j hj hz hc f K hK A _ _ _ ta g hg ha h
  obtain ⟨N,x,hx⟩ := bigJFixed_separator B a c
  let e := borelTrivialActionPolynomialEquiv F tr
  let e' := borelTrivialActionPolynomialEquiv A ta
  let r := borelCohomologyRingPullback (R := ℂ) j hj
  let r' := borelCohomologyRingPullback (R := ℂ) g hg
  let : Ring (OrdinaryCohomologyRing F ℂ) :=
    { (inferInstance : Semiring (OrdinaryCohomologyRing F ℂ)),
      (inferInstance : AddCommGroup (OrdinaryCohomologyRing F ℂ)) with }
  let : Ring (OrdinaryCohomologyRing A ℂ) :=
    { (inferInstance : Semiring (OrdinaryCohomologyRing A ℂ)),
      (inferInstance : AddCommGroup (OrdinaryCohomologyRing A ℂ)) with }
  apply e'.symm.injective
  rw [map_zero]
  refine bigJFixed_disjoint («H» := OrdinaryCohomologyRing F ℂ) (G := OrdinaryCohomologyRing A ℂ) P hm (e.symm.toRingHom.comp r.toRingHom)
    (e'.symm.toRingHom.comp r'.toRingHom) f K ?_ (borelLambda (ComplexPoint B) ℂ ^ N - x) N ?_ ?_
  · exact hK
  · change e.symm (borelCohomologyRingPullback (R := ℂ) j hj _) = 0
    rw [map_sub, map_pow, borelCohomologyRingPullback_lambda, (hx F j hj hz).1 hc,
      sub_self, map_zero]
  · change e'.symm (borelCohomologyRingPullback (R := ℂ) g hg _) = _
    rw [map_sub, map_pow, borelCohomologyRingPullback_lambda, (hx A g hg ha).2 h,
      sub_zero, map_pow, show e'.symm (borelLambda A ℂ) = Polynomial.X from
        e'.symm_apply_eq.mpr (borelTrivialActionPolynomialEquiv_spec A ta).2.symm]

end HodgeAtoms
