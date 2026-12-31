module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniGiventalShift
import all HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniGiventalShift
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component_public.MasterGeometricSectionData.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped AlgebraicGeometry BigOperators MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Coefficients of a monomial times a coefficient change depend additively on the series. -/
private theorem coeff_single_mul_map_add {A R R' Q : Type*} [Add A] [Semiring R] [Semiring R']
    [AddCommMonoid Q] [IsLeftCancelAdd Q] {N : Q →+ ℝ} (σ : A → TauCeti.NovikovSeries R Q N)
    (hσ : ∀ a b, σ (a + b) = σ a + σ b) (φ : R →+* R')
    (hid : ∃ c > (0 : ℝ), ∀ q, N (AddMonoidHom.id Q q) = c * N q) (rel : Q) (m : R') (q : Q)
    (a b : A) :
    (TauCeti.NovikovSeries.single rel m * TauCeti.NovikovSeries.mapRingHom (N := N) (N' := N) φ
        (AddMonoidHom.id Q) hid (σ (a + b))).coeff q =
      (TauCeti.NovikovSeries.single rel m * TauCeti.NovikovSeries.mapRingHom (N := N) (N' := N) φ
        (AddMonoidHom.id Q) hid (σ a)).coeff q +
      (TauCeti.NovikovSeries.single rel m * TauCeti.NovikovSeries.mapRingHom (N := N) (N' := N) φ
        (AddMonoidHom.id Q) hid (σ b)).coeff q := by
  rw [hσ, map_add, mul_add, TauCeti.NovikovSeries.coeff_add]

/-- A series whose coefficients are recovered from three additive components is additive. -/
private theorem recovered_add {A R Q U V J : Type*} [Add A] [Ring R] [AddCommMonoid Q]
    [Add U] [Add V] [Add J] {N : Q →+ ℝ} (F : A → TauCeti.NovikovSeries R Q N)
    (e : R → U × V × J) (he : Function.Injective e) (headd : ∀ x y, e (x + y) = e x + e y)
    (u : Q → A → U) (v : Q → A → V) (j : Q → A → J) (hF : ∀ q a, e ((F a).coeff q) = (u q a, v q a, j q a))
    (hu : ∀ q a b, u q (a + b) = u q a + u q b) (hv : ∀ q a b, v q (a + b) = v q a + v q b)
    (hj : ∀ q a b, j q (a + b) = j q a + j q b) (a b : A) : F (a + b) = F a + F b := by
  refine TauCeti.NovikovSeries.ext fun q => he ?_
  rw [TauCeti.NovikovSeries.coeff_add, headd, hF, hF, hF, hu, hv, hj]
  rfl

/-- A multiplier of trivial shift order is one. -/
private theorem chernMultiplier_zero_val {R : Type*} [Ring R] (φ : ℤ → (Subring.center R)ˣ) :
    (iritaniChernMultiplier φ 0).1.1 = 1 := by
  rw [iritaniChernMultiplier_zero]
  rfl

/-- A multiplier of trivial shift order is one, for the inverse order. -/
private theorem chernMultiplier_neg_zero_val {R : Type*} [Ring R] (φ : ℤ → (Subring.center R)ˣ) :
    (iritaniChernMultiplier φ (-0)).1.1 = 1 := by
  rw [neg_zero, iritaniChernMultiplier_zero]
  rfl

/-- The product of two multipliers of trivial shift order is one. -/
private theorem chernMultiplier_zero_mul_val {R : Type*} [Ring R]
    (φ ψ : ℤ → (Subring.center R)ˣ) :
    (iritaniChernMultiplier φ 0 * iritaniChernMultiplier ψ (-0)).1.1 = 1 := by
  rw [neg_zero, iritaniChernMultiplier_zero, iritaniChernMultiplier_zero, one_mul]
  rfl

/-- An ordinary coordinate vector with zero entries is zero. -/
private theorem ordinaryCoordinate_zero (N : Type*) [AddCommGroup N] (v : Fin 3 → ℤ)
    (hv : ∀ i, v i = 0) (h : (0, v) ∈ masterOrdinaryCoordinateSubgroup N) :
    (⟨(0, v), h⟩ : masterOrdinaryCoordinateSubgroup N) = 0 :=
  Subtype.ext (Prod.ext rfl (funext hv))

variable (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  (I : X.left.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)

/-- The normalized Givental shift series is additive in the input. -/
private theorem iritaniNormalizedShiftSeries_add
    (β : letI : ModObj (Grp.X T) W[X,I] := g.action
      letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
      EquivariantNumericalCurveGroup W[X,I])
    (f f' : localizedRationalGiventalSpace X I r hr hcodim g ω) :
    iritaniNormalizedShiftSeries X I r hr hcodim g ω β (f + f') =
      iritaniNormalizedShiftSeries X I r hr hcodim g ω β f +
        iritaniNormalizedShiftSeries X I r hr hcodim g ω β f' := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  have hσ : ∀ a b, localizedRationalGiventalToSeries X I r hr hcodim g ω (a + b) =
      localizedRationalGiventalToSeries X I r hr hcodim g ω a +
        localizedRationalGiventalToSeries X I r hr hcodim g ω b := fun a b => map_add _ a b
  exact recovered_add (iritaniNormalizedShiftSeries X I r hr hcodim g ω β)
    (masterBorelRestrictionEquiv X I r hr hcodim g)
    (masterBorelRestrictionEquiv X I r hr hcodim g).injective
    (fun x y => map_add (masterBorelRestrictionEquiv X I r hr hcodim g) x y) _ _ _
    (fun q a => (masterBorelRestrictionEquiv X I r hr hcodim g).apply_symm_apply _)
    (fun q => coeff_single_mul_map_add _ hσ _ _ _ _ q)
    (fun q => coeff_single_mul_map_add _ hσ _ _ _ _ q)
    (fun q => coeff_single_mul_map_add _ hσ _ _ _ _ q) f f'

/-- The normalized Givental shift series is homogeneous for integer scalars. -/
theorem iritaniNormalizedShiftSeries_zsmul
    (β : letI : ModObj (Grp.X T) W[X,I] := g.action
      letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
      EquivariantNumericalCurveGroup W[X,I])
    (n : ℤ) (f : localizedRationalGiventalSpace X I r hr hcodim g ω) :
    iritaniNormalizedShiftSeries X I r hr hcodim g ω β (n • f) =
      n • iritaniNormalizedShiftSeries X I r hr hcodim g ω β f := by
  exact map_zsmul (AddMonoidHom.mk' (iritaniNormalizedShiftSeries X I r hr hcodim g ω β)
    (iritaniNormalizedShiftSeries_add X I r hr hcodim g ω β)) n f

/-- The value of the pure-cocharacter Givental shift is the offset monomial
times the ambient image of the element whose series is the normalized shift
series. -/
theorem iritaniGiventalShift_val_pure (k : ℤ)
    (f : localizedRationalGiventalSpace X I r hr hcodim g ω) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    ∃ h : localizedRationalGiventalSpace X I r hr hcodim g ω,
      (iritaniGiventalShift X I r hr hcodim g ω
        ((masterCurveCoordinates X I r hr hcodim g).symm
          (MasterCurveCoordinate.mk 0 0 0 k)) f).val =
        TauCeti.NovikovSeries.single
          (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X]) 1 *
          intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω h ∧
      localizedRationalGiventalToSeries X I r hr hcodim g ω h =
        iritaniNormalizedShiftSeries X I r hr hcodim g ω
          ((masterCurveCoordinates X I r hr hcodim g).symm
            (MasterCurveCoordinate.mk 0 0 0 k)) f := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  have hβ : masterCurveCoordinates X I r hr hcodim g
      ((masterCurveCoordinates X I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) =
      MasterCurveCoordinate.mk 0 0 0 k := AddEquiv.apply_symm_apply _ _
  have hM : (masterSectionAndMaximalComponent X I r hr hcodim g (-k)).sigmaMax =
      MasterCurveCoordinate.mk 0 (min (-(-k)) 0) 0 (-k) :=
    (masterSectionAndMaximalComponent_formulas X I r hr hcodim g (-k)).2.2.2.1
  obtain ⟨oM, hoM, hout⟩ : ∃ oM : masterOrdinaryCoordinateSubgroup N₁[X],
      oM.val = MasterCurveCoordinate.finAddEquiv _ (masterCurveCoordinates X I r hr hcodim g
          ((masterCurveCoordinates X I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) +
        (masterSectionAndMaximalComponent X I r hr hcodim g
          (-masterCocharacter (masterCurveCoordinates X I r hr hcodim g
            ((masterCurveCoordinates X I r hr hcodim g).symm
              (MasterCurveCoordinate.mk 0 0 0 k))))).sigmaMax) ∧
      (iritaniGiventalShift X I r hr hcodim g ω
        ((masterCurveCoordinates X I r hr hcodim g).symm
          (MasterCurveCoordinate.mk 0 0 0 k)) f).val =
        TauCeti.NovikovSeries.single oM 1 *
          intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω
            (iritaniNormalizedShiftSeries_mem_range X I r hr hcodim g ω _ f).choose :=
    ⟨_, rfl, rfl⟩
  have hb : masterCocharacter (MasterCurveCoordinate.mk (0 : N₁[X]) 0 0 k) = k := rfl
  have ho : oM = ⟨(0, ![min 0 k, 0, 0]), rfl⟩ := by
    refine Subtype.ext (hoM.trans ?_)
    rw [hβ, hb, hM, neg_neg, min_comm, map_add, MasterCurveCoordinate.finAddEquiv_apply,
      MasterCurveCoordinate.finAddEquiv_apply]
    refine Prod.ext (add_zero _) ?_
    funext i
    fin_cases i <;> simp
  rw [ho] at hout
  exact ⟨_, hout, (iritaniNormalizedShiftSeries_mem_range X I r hr hcodim g ω _ f).choose_spec⟩

/-- The normalized shift at the zero cocharacter is the identity series. -/
theorem iritaniNormalizedShiftSeries_pure_zero
    (f : localizedRationalGiventalSpace X I r hr hcodim g ω) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    iritaniNormalizedShiftSeries X I r hr hcodim g ω
        ((masterCurveCoordinates X I r hr hcodim g).symm
          (MasterCurveCoordinate.mk 0 0 0 0)) f =
      localizedRationalGiventalToSeries X I r hr hcodim g ω f := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  obtain ⟨h, hval, hser⟩ := iritaniGiventalShift_val_pure X I r hr hcodim g ω 0 f
  have hres := ((masterPureCocharacterFixedRestrictionsSpec_def X I r hr hcodim g ω 0 f _).1
    (masterPureCocharacterFixedRestrictions X I r hr hcodim g ω 0 f)).2
  have hzero (i : Fin 3) : (![0, 0, 0] : Fin 3 → ℤ) i = 0 := by fin_cases i <;> rfl
  have hmin (i : Fin 3) : (![min 0 0, 0, 0] : Fin 3 → ℤ) i = 0 := by fin_cases i <;> rfl
  have hsub (d : masterOrdinaryCoordinateSubgroup N₁[X]) (v : Fin 3 → ℤ) (hv : ∀ i, v i = 0)
      (hm : (0, v) ∈ masterOrdinaryCoordinateSubgroup N₁[X]) : d - ⟨(0, v), hm⟩ = d := by
    rw [ordinaryCoordinate_zero N₁[X] v hv hm, sub_zero]
  -- the shift at zero has the coefficients of the input
  have hcoeff (d : masterOrdinaryCoordinateSubgroup N₁[X]) :
      (iritaniGiventalShift X I r hr hcodim g ω
        ((masterCurveCoordinates X I r hr hcodim g).symm
          (MasterCurveCoordinate.mk 0 0 0 0)) f).val.coeff d =
      (intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f).coeff d := by
    refine (masterBorelRestrictionHom_bijective X I r hr hcodim g).1 ?_
    obtain ⟨h1, h2, h3⟩ := hres d
    refine Prod.ext (h1.trans ?_) (Prod.ext (h2.trans ?_) (h3.trans ?_))
    · refine (congrArg₂ (· * ·) (chernMultiplier_zero_val _)
        ((trivialActionLocalizedHom_spec (ComplexPoint X) (fun _ _ => rfl)).2.2.2.1 _)).trans
        ((one_mul _).trans ?_)
      exact congrArg (fun q => (masterBorelRestrictionHom X I g
        ((intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f).coeff q)).1) (hsub d _ hzero _)
    · refine (congrArg₂ (· * ·) (chernMultiplier_zero_mul_val _ _)
        ((trivialActionLocalizedHom_spec (ComplexPoint Z[X,I]) (fun _ _ => rfl)).2.2.2.1 _)).trans
        ((one_mul _).trans ?_)
      exact congrArg (fun q => (masterBorelRestrictionHom X I g
        ((intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f).coeff q)).2.1) (hsub d _ hzero _)
    · exact (congrArg₂ (· * ·) (chernMultiplier_neg_zero_val _)
        ((trivialActionLocalizedHom_spec (ComplexPoint Bl[X,I])
          (fun _ _ => rfl)).2.2.2.1 _)).trans (one_mul _)
  have hinto (d : masterOrdinaryCoordinateSubgroup N₁[X]) :
      (intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω h).coeff d =
        (intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f).coeff d := by
    have hone (e : masterOrdinaryCoordinateSubgroup N₁[X]) (he : e = 0) :
        (TauCeti.NovikovSeries.single e 1 *
          intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω h).coeff d =
        (intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω h).coeff d := by
      subst he
      rw [TauCeti.NovikovSeries.coeff_single_mul, one_mul, neg_zero, zero_add]
    exact ((hcoeff d).symm.trans ((congrArg (fun s => s.coeff d) hval).trans
      (hone _ (ordinaryCoordinate_zero N₁[X] _ hmin _)))).symm
  rw [← hser]
  refine TauCeti.NovikovSeries.ext fun q => ?_
  have hq : q.val ∈ masterOrdinaryCoordinateSubgroup N₁[X] := by
    obtain ⟨δ, -, hδ⟩ := q.property
    rw [← hδ]
    rfl
  have hon (a : localizedRationalGiventalSpace X I r hr hcodim g ω) :
      (intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω a).coeff ⟨q.val, hq⟩ =
        (localizedRationalGiventalToSeries X I r hr hcodim g ω a).coeff q :=
    (intoAmbientLocalizedGiventalSpace_coeff X I r hr hcodim g ω a ⟨q.val, hq⟩).trans
      (dite_eq_left q.property)
  rw [← hon, ← hon, hinto]

end HodgeAtoms
