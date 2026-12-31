module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.atom_tangent_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.partial_fractions_combination
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_class_nilpotent
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.parameters
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.EquivariantLoop HodgeAtoms.FormalLoop HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Assuming graded symmetry of the geometric Borel correlators and a
homogeneous frame basis containing the unit, every master loop coefficient
restricts on the exceptional blowup to fixed-divisor partial fractions with
normal factors `masterNormalFactorXt`. -/
theorem blowupPartialFractionsOfFrameAndHsym
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hone : frame.basis one = 1) :
    let W := masterEquivariantTarget X I
    letI : ModObj (T').X W.over := masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    let D := effectiveNumericalCurveClasses W.structureMap
    let Wpt := ComplexPoint W.over
    let HT := BorelCohomologyRing Wpt ℂ
    let A := Polynomial ℂ
    letI : Module (Polynomial ℂ) HT :=
      Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
    ∀ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ {J : Type} [LinearOrder J] (bulk : J → HT) (odd : J → Bool) (v : HT) (vOdd : Bool),
      let coeff (d : D) (m : J →₀ ℕ) : ℤ → HT := fun i =>
        if i = 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m 0
        else if i < 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m (-i).toNat
        else 0
      let FXt := ComplexPoint Bl[X.over,I]
      (∀ (d : D) (k : ℕ) (pre post : List HT) (x y : HT) (p q : ℕ),
        PureDegree p x → PureDegree q y →
        cor d k (pre ++ x :: y :: post) =
          ((-1 : A) ^ (p * q)) • cor d k (pre ++ y :: x :: post)) →
      ∀ (d : D) (m : J →₀ ℕ) (w : LocalizedBorelLoopCohomology Wpt ℂ),
        BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) →
        FixedDivisorBorelPartialFractions FXt
          (fun k => masterNormalFactorXt X.over I g (k.val : ℤ))
          ((masterBorelRestrictionHom X.over I g w).2.2) := by
  intro W D Wpt HT A B cor hB J _ bulk odd v vOdd coeff FXt hsym d m w hw
  classical
  letI : DecidableEq J := fun a b => Classical.propDecidable (a = b)
  letI : ModObj (T').X W.over := masterTargetModObj g
  letI : MulAction ℂˣ Wpt := (masterTargetMulAction g : MulAction ℂˣ (ComplexPoint W.over))
  letI : ContinuousSMul ℂˣ Wpt :=
    (masterTarget_continuousSMul g : ContinuousSMul ℂˣ (ComplexPoint W.over))
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  letI : Module (Polynomial ℂ) HT :=
    Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
  obtain ⟨iota, s, P, f, hfMaster, hw_eq⟩ :=
    masterLoop_eq_sum_aeval_tangentCoefficients X I r hr codimension g ω frame one hone
      B cor hB bulk odd v vOdd hsym d m w hw
  have hres_lam := (masterBorelRestrictionHom_affine_mul X I g).1
  have hpoly_restrict : ∀ (Q : Polynomial ℂ),
      (masterBorelRestrictionHom X.over I g (Polynomial.aeval (localizedLambda Wpt) Q)).2.2 =
        Polynomial.aeval (localizedLambda FXt) Q := by
    intro Q
    let res := masterBorelRestrictionHom X.over I g
    have h := Polynomial.aeval_algHom_apply (res.restrictScalars ℂ) (localizedLambda Wpt) Q
    have hcomp : ∀ (R : Polynomial ℂ)
        (z : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ ×
          LocalizedBorelLoopCohomology FXt ℂ),
        (Polynomial.aeval z R).2.2 = Polynomial.aeval z.2.2 R := by
      intro R z
      let pi : (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ ×
          LocalizedBorelLoopCohomology FXt ℂ) →ₐ[ℂ] LocalizedBorelLoopCohomology FXt ℂ :=
        { toFun := fun z => z.2.2
          map_one' := rfl
          map_mul' := fun a b => rfl
          map_zero' := rfl
          map_add' := fun a b => rfl
          commutes' := fun c => rfl }
      exact (Polynomial.aeval_algHom_apply pi z R).symm
    have h2 := congrArg (fun z => z.2.2) h
    have h3 : (masterBorelRestrictionHom X.over I g (Polynomial.aeval (localizedLambda Wpt) Q)).2.2 =
        Polynomial.aeval ((res.restrictScalars ℂ (localizedLambda Wpt)).2.2) Q :=
      h2.symm.trans (hcomp Q (res.restrictScalars ℂ (localizedLambda Wpt)))
    have hz : (res.restrictScalars ℂ (localizedLambda Wpt)).2.2 = localizedLambda FXt := by
      change (res (localizedLambda (ComplexPoint W[X.over,I]))).2.2 = localizedLambda FXt
      rw [hres_lam]
    rw [hz] at h3
    simpa [res] using h3
  have hterm_restrict : ∀ (Q : Polynomial ℂ) (loop : LocalizedBorelLoopCohomology Wpt ℂ),
      (masterBorelRestrictionHom X.over I g (Polynomial.aeval (localizedLambda Wpt) Q * loop)).2.2 =
      Polynomial.aeval (localizedLambda FXt) Q *
        (masterBorelRestrictionHom X.over I g loop).2.2 := by
    intro Q loop
    refine (congrArg (fun z => z.2.2)
      (map_mul (masterBorelRestrictionHom X.over I g)
        (Polynomial.aeval (localizedLambda Wpt) Q) loop)).trans ?_
    change (masterBorelRestrictionHom X.over I g
      (Polynomial.aeval (localizedLambda Wpt) Q)).2.2 *
        (masterBorelRestrictionHom X.over I g loop).2.2 = _
    rw [hpoly_restrict Q]
  have hproj : ∀ {A B C : Type} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
      (t : Finset iota) (F0 : iota → A × B × C),
      (∑ α ∈ t, F0 α).2.2 = ∑ α ∈ t, (F0 α).2.2 := by
    intro A B C _ _ _ t F0
    induction t using Finset.induction with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rfl
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (F0 a).2.2 + (∑ α ∈ t, F0 α).2.2 = (F0 a).2.2 + ∑ α ∈ t, (F0 α).2.2
        rw [ih]
  have hw_restrict : (masterBorelRestrictionHom X.over I g w).2.2 =
      ∑ α ∈ s, Polynomial.aeval (localizedLambda FXt) (P α) *
        (masterBorelRestrictionHom X.over I g (f α)).2.2 := by
    rw [hw_eq]
    let res := masterBorelRestrictionHom X.over I g
    have hmap := map_sum res (fun α => Polynomial.aeval (localizedLambda Wpt) (P α) * f α) s
    have hmap_proj := congrArg (fun z => z.2.2) hmap
    have hp := hproj s (fun α => res (Polynomial.aeval (localizedLambda Wpt) (P α) * f α))
    have h2 : (res (∑ α ∈ s, Polynomial.aeval (localizedLambda Wpt) (P α) * f α)).2.2 =
        ∑ α ∈ s, (res (Polynomial.aeval (localizedLambda Wpt) (P α) * f α)).2.2 :=
      hmap_proj.trans hp
    refine h2.trans ?_
    apply Finset.sum_congr rfl
    intro α _
    exact hterm_restrict (P α) (f α)
  let Dclass : OrdinaryCohomologyRing FXt ℂ :=
    DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
  have hDcenter : ∀ y : OrdinaryCohomologyRing FXt ℂ, y * Dclass = Dclass * y :=
    (masterExceptionalClass_central_nilpotent X.over I g).1
  have hCD : ∀ b : LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ),
      Commute b (LaurentPolynomial.C Dclass) := by
    intro b
    induction b using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
        have hp' : p * LaurentPolynomial.C Dclass = LaurentPolynomial.C Dclass * p := hp
        have hq' : q * LaurentPolynomial.C Dclass = LaurentPolynomial.C Dclass * q := hq
        show (p + q) * LaurentPolynomial.C Dclass =
          LaurentPolynomial.C Dclass * (p + q)
        rw [add_mul, mul_add, hp', hq']
    | C_mul_T n a =>
        have hCa : LaurentPolynomial.C a * LaurentPolynomial.C Dclass =
            LaurentPolynomial.C Dclass * LaurentPolynomial.C a := by
          rw [← map_mul (LaurentPolynomial.C) a Dclass,
            ← map_mul (LaurentPolynomial.C) Dclass a, hDcenter a]
        calc
          (LaurentPolynomial.C a * LaurentPolynomial.T n) * LaurentPolynomial.C Dclass =
              LaurentPolynomial.C a *
                (LaurentPolynomial.T n * LaurentPolynomial.C Dclass) := by rw [mul_assoc]
          _ = LaurentPolynomial.C a *
                (LaurentPolynomial.C Dclass * LaurentPolynomial.T n) := by
              rw [LaurentPolynomial.commute_T n (LaurentPolynomial.C Dclass)]
          _ = (LaurentPolynomial.C a * LaurentPolynomial.C Dclass) *
                LaurentPolynomial.T n := by rw [← mul_assoc]
          _ = (LaurentPolynomial.C Dclass * LaurentPolynomial.C a) *
                LaurentPolynomial.T n := by rw [hCa]
          _ = LaurentPolynomial.C Dclass *
                (LaurentPolynomial.C a * LaurentPolynomial.T n) := by rw [mul_assoc]
  have hscalar_comm : ∀ (c : ℂ) (b : LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)),
      Commute b (c • LaurentPolynomial.T (1 : ℤ)) := by
    intro c b
    rw [show c • LaurentPolynomial.T (1 : ℤ) =
        algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) c *
          LaurentPolynomial.T (1 : ℤ) from (Algebra.smul_def c _)]
    have hbC : b * algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) c =
        algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) c * b :=
      (Algebra.commutes c b).symm
    have hbT : b * LaurentPolynomial.T (1 : ℤ) = LaurentPolynomial.T (1 : ℤ) * b :=
      (LaurentPolynomial.commute_T (1 : ℤ) b).symm
    calc b * (algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) c *
          LaurentPolynomial.T (1 : ℤ))
        = (b * algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) c) *
            LaurentPolynomial.T (1 : ℤ) := by rw [mul_assoc]
      _ = (algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) c * b) *
            LaurentPolynomial.T (1 : ℤ) := by rw [hbC]
      _ = algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) c *
            (b * LaurentPolynomial.T (1 : ℤ)) := by rw [mul_assoc]
      _ = algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) c *
            (LaurentPolynomial.T (1 : ℤ) * b) := by rw [hbT]
      _ = (algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) c *
            LaurentPolynomial.T (1 : ℤ)) * b := by rw [mul_assoc]
  have hroot : ∀ k : ℕ+, ∀ b : LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ),
      Commute b (LaurentPolynomial.C Dclass - ((k.val : ℤ) : ℂ) • LaurentPolynomial.T (1 : ℤ)) := by
    intro k b
    have hD : Commute b (LaurentPolynomial.C Dclass) := hCD b
    have hs : Commute b (((k.val : ℤ) : ℂ) • LaurentPolynomial.T (1 : ℤ)) :=
      hscalar_comm ((k.val : ℤ) : ℂ) b
    have hD' : b * LaurentPolynomial.C Dclass = LaurentPolynomial.C Dclass * b := hD
    have hs' : b * (((k.val : ℤ) : ℂ) • LaurentPolynomial.T (1 : ℤ)) =
        (((k.val : ℤ) : ℂ) • LaurentPolynomial.T (1 : ℤ)) * b := hs
    show b * (LaurentPolynomial.C Dclass - ((k.val : ℤ) : ℂ) • LaurentPolynomial.T (1 : ℤ)) =
      (LaurentPolynomial.C Dclass - ((k.val : ℤ) : ℂ) • LaurentPolynomial.T (1 : ℤ)) * b
    rw [mul_sub, sub_mul, hD', hs']
  have hT1 : fixedDivisorBorelLaurentEvaluation FXt (LaurentPolynomial.T (1 : ℤ)) =
      localizedZ FXt := by
    change fixedDivisorBorelLaurentEvaluation FXt (LaurentPolynomial.T ((1 : ℕ) : ℤ)) =
      localizedZ FXt
    rw [(fixedDivisorBorelLaurentEvaluation_spec FXt).2.2 1, pow_one]
    exact (localizedZ_def FXt).symm
  have hden : ∀ k : ℕ+,
      masterNormalFactorXt X.over I g (k.val : ℤ) =
        localizedLambda FXt - fixedDivisorBorelLaurentEvaluation FXt
          (LaurentPolynomial.C Dclass - ((k.val : ℤ) : ℂ) • LaurentPolynomial.T (1 : ℤ)) := by
    intro k
    have hfactor := (embedOrdinaryToLocalized_spec).2.2 X.over I g (k.val : ℤ)
    rw [hfactor]
    rw [map_sub, (fixedDivisorBorelLaurentEvaluation_spec FXt).1]
    rw [fixedDivisorBorelLaurentEvaluation_smul FXt (((k.val : ℤ) : ℂ))
      (LaurentPolynomial.T (1 : ℤ))]
    rw [hT1]
    abel
  have hunit : ∀ k : ℕ+,
      IsUnit (masterNormalFactorXt X.over I g (k.val : ℤ)) := by
    intro k
    obtain ⟨h, hu⟩ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g (k.val : ℤ)).2.2.2
    exact hu.map (Subring.subtype (Subring.center (LocalizedBorelLoopCohomology FXt ℂ)))
  have hresult := fixedDivisorBorelPartialFractions_finset_aeval_mul FXt
    (fun k => masterNormalFactorXt X.over I g (k.val : ℤ))
    (fun k => LaurentPolynomial.C Dclass - ((k.val : ℤ) : ℂ) • LaurentPolynomial.T (1 : ℤ))
    hroot hden hunit s P (fun α => (masterBorelRestrictionHom X.over I g (f α)).2.2)
    (fun α hα => blowupFixedDivisorShiftedPoleExpansion X I r hr codimension g d (f α) (hfMaster α hα))
  rw [← hw_restrict] at hresult
  exact hresult

end HodgeAtoms
