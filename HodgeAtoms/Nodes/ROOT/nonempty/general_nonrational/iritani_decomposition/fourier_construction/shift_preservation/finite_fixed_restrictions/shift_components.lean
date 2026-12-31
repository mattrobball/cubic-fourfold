module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniGiventalShift
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api

public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped AlgebraicGeometry BigOperators MonObj

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "vec(" a ")" => (MasterCurveCoordinate.finAddEquiv _ (a))

/-- Coefficients, extended by zero to a group, of a monomial times a series with changed
coefficients. -/
private theorem extended_coeff_single_mul {R R' Q L : Type*} [Semiring R] [Semiring R']
    [AddCommMonoid Q] [IsLeftCancelAdd Q] [AddCommGroup L] {N : Q →+ ℝ} (inc : Q →+ L)
    (hinc : Function.Injective inc) (φ : R →+* R')
    (hid : ∃ c > (0 : ℝ), ∀ q, N (AddMonoidHom.id Q q) = c * N q)
    (s : TauCeti.NovikovSeries R Q N) (rel : Q) (mult : R') (a : L → R)
    (ha : ∀ q, a (inc q) = s.coeff q) (ha0 : ∀ l, l ∉ Set.range inc → a l = 0) (c : L → R')
    (hc : ∀ q, c (inc q) = (TauCeti.NovikovSeries.single rel mult *
      TauCeti.NovikovSeries.mapRingHom (N := N) (N' := N) φ (AddMonoidHom.id Q) hid s).coeff q)
    (hc0 : ∀ l, l ∉ Set.range inc → c l = 0) (e : L) :
    c e = mult * φ (a (e - inc rel)) := by
  by_cases he : e ∈ Set.range inc
  · obtain ⟨q, rfl⟩ := he
    rw [hc]
    by_cases h : inc q - inc rel ∈ Set.range inc
    · obtain ⟨q', hq'⟩ := h
      obtain rfl : q = rel + q' := hinc (by rw [map_add, hq']; abel)
      rw [← hq', ha, TauCeti.NovikovSeries.coeff_single_mul_add,
        TauCeti.NovikovSeries.mapRingHom_apply, TauCeti.NovikovSeries.coeff_map_id_right]
      rfl
    · rw [ha0 _ h, map_zero, mul_zero, TauCeti.NovikovSeries.coeff_mul_eq_sum (s := ∅)
        (fun p hp => absurd hp (Finset.notMem_empty p)) fun u v huv hu _ => ?_, Finset.sum_empty]
      have hu' : u = rel := by_contra fun hne =>
        hu (TauCeti.NovikovSeries.coeff_single_of_ne hne mult)
      subst hu'
      exact absurd ⟨v, by rw [← huv, map_add]; abel⟩ h
  · have h : e - inc rel ∉ Set.range inc := by
      rintro ⟨q', hq'⟩
      exact he ⟨q' + rel, by rw [map_add, hq']; abel⟩
    rw [hc0 e he, ha0 _ h, map_zero, mul_zero]

variable (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (β :
      letI : ModObj (Grp.X T) W[X,I] := g.action
      letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
      EquivariantNumericalCurveGroup W[X,I])
    (f : localizedRationalGiventalSpace X I r hr hcodim g ω)

/-- The Givental shift of any equivariant curve class is the monomial of the maximal section times
a series of the rational space, and its restrictions to the three fixed components are the normal
Chern multipliers times the translated restrictions of the input, moved by the section offsets. -/
@[blueprint "iritani_givental_shift_components"]
theorem iritaniGiventalShift_components (b : ℤ)
    (hb : masterCocharacter (masterCurveCoordinates X I r hr hcodim g β) = b)
    (oX oZ oXt oM : masterOrdinaryCoordinateSubgroup N₁[X])
    (hX : oX.val = vec(masterCurveCoordinates X I r hr hcodim g β +
      (masterSectionAndMaximalComponent X I r hr hcodim g (-b)).sigmaX))
    (hZ : oZ.val = vec(masterCurveCoordinates X I r hr hcodim g β +
      (masterSectionAndMaximalComponent X I r hr hcodim g (-b)).sigmaZ))
    (hXt : oXt.val = vec(masterCurveCoordinates X I r hr hcodim g β +
      (masterSectionAndMaximalComponent X I r hr hcodim g (-b)).sigmaXt))
    (hM : oM.val = vec(masterCurveCoordinates X I r hr hcodim g β +
      (masterSectionAndMaximalComponent X I r hr hcodim g (-b)).sigmaMax)) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let factorX (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).1.choose_spec.unit
    let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec.unit
    let factorZPos (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.1.choose_spec.unit
    let factorXt (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.2.choose_spec.unit
    let multX : LocalizedBorelLoopCohomology (ComplexPoint X) ℂ :=
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ)) factorX b).1.1
    let multZ : LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ :=
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)) factorZNeg b *
       iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))
        factorZPos (-b)).1.1
    let multXt : LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ :=
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ)) factorXt (-b)).1.1
    let input := intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f
    let output := (iritaniGiventalShift X I r hr hcodim g ω β f).val
    let restriction := masterBorelRestrictionHom X I g
    (∃ h : localizedRationalGiventalSpace X I r hr hcodim g ω,
      output = TauCeti.NovikovSeries.single oM 1 *
        intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω h) ∧
    ∀ d : masterOrdinaryCoordinateSubgroup N₁[X],
      (restriction (output.coeff d)).1 = multX *
        localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) b
          (restriction (input.coeff (d - oX))).1 ∧
      (restriction (output.coeff d)).2.1 = multZ *
        localizedBorelTranslate (ComplexPoint Z[X,I]) (fun _ _ => rfl) b
          (restriction (input.coeff (d - oZ))).2.1 ∧
      (restriction (output.coeff d)).2.2 = multXt *
        localizedBorelTranslate (ComplexPoint Bl[X,I]) (fun _ _ => rfl) b
          (restriction (input.coeff (d - oXt))).2.2 := by
  subst hb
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
  intro factorX factorZNeg factorZPos factorXt multX multZ multXt input output restriction
  let QW := (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1
  have hQW : ∀ q ∈ QW, q ∈ masterOrdinaryCoordinateSubgroup N₁[X] := by
    rintro q ⟨δ, -, hδ⟩
    rw [← hδ]
    rfl
  let inc : QW →+ masterOrdinaryCoordinateSubgroup N₁[X] :=
    { toFun := fun q => ⟨q.val, hQW q.val q.property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hincval (q : QW) : (inc q).val = q.val := rfl
  have hinc : Function.Injective inc := fun a b hab =>
    Subtype.ext ((hincval a).symm.trans ((congrArg Subtype.val hab).trans (hincval b)))
  let n := (iritaniNormalizedShiftSeries_mem_range X I r hr hcodim g ω β f).choose
  have hn : localizedRationalGiventalToSeries X I r hr hcodim g ω n =
      iritaniNormalizedShiftSeries X I r hr hcodim g ω β f :=
    (iritaniNormalizedShiftSeries_mem_range X I r hr hcodim g ω β f).choose_spec
  obtain ⟨oM', hoM', hout⟩ : ∃ oM' : masterOrdinaryCoordinateSubgroup N₁[X],
      oM'.val = vec(masterCurveCoordinates X I r hr hcodim g β +
        (masterSectionAndMaximalComponent X I r hr hcodim g
          (-masterCocharacter (masterCurveCoordinates X I r hr hcodim g β))).sigmaMax) ∧
      output = TauCeti.NovikovSeries.single oM' 1 *
        intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω n := ⟨_, rfl, rfl⟩
  have hoM : oM' = oM := Subtype.ext (hoM'.trans hM.symm)
  rw [hoM] at hout
  -- coefficients of the ambient series, on and off the effective monoid
  have hon (h : localizedRationalGiventalSpace X I r hr hcodim g ω) (q : QW) :
      (intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω h).coeff (inc q) =
        (localizedRationalGiventalToSeries X I r hr hcodim g ω h).coeff q :=
    (intoAmbientLocalizedGiventalSpace_coeff X I r hr hcodim g ω h (inc q)).trans
      ((dite_eq_left ((hincval q).symm ▸ q.property)).trans
        (congrArg (localizedRationalGiventalToSeries X I r hr hcodim g ω h).coeff
          (Subtype.ext (hincval q))))
  have hoff (h : localizedRationalGiventalSpace X I r hr hcodim g ω)
      (l : masterOrdinaryCoordinateSubgroup N₁[X]) (hl : l ∉ Set.range inc) :
      (intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω h).coeff l = 0 :=
    (intoAmbientLocalizedGiventalSpace_coeff X I r hr hcodim g ω h l).trans
      (dite_eq_right fun hq => hl ⟨⟨l.val, hq⟩, Subtype.ext (hincval _)⟩)
  have hres (v : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ) :
      masterBorelRestrictionEquiv X I r hr hcodim g v = restriction v :=
    masterBorelRestrictionEquiv_apply X I r hr hcodim g v
  have hcoeff (d : masterOrdinaryCoordinateSubgroup N₁[X]) : output.coeff d =
      (intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω n).coeff (-oM + d) := by
    rw [hout, TauCeti.NovikovSeries.coeff_single_mul, one_mul]
  have hrel := giventalShift_relativeOffsets X I r hr hcodim g
    (masterCurveCoordinates X I r hr hcodim g β)
  dsimp only at hrel
  have hoff' (d oF : masterOrdinaryCoordinateSubgroup N₁[X]) (rel : QW)
      (h : rel.val = oF.val - oM.val) : -oM + d - inc rel = d - oF := by
    have h' : inc rel = oF - oM := Subtype.ext h
    rw [h']
    abel
  have hinput (q : QW) : input.coeff (inc q) =
      (localizedRationalGiventalToSeries X I r hr hcodim g ω f).coeff q := hon f q
  have hshift (q : QW) : restriction
      ((intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω n).coeff (inc q)) =
      masterBorelRestrictionEquiv X I r hr hcodim g
        ((iritaniNormalizedShiftSeries X I r hr hcodim g ω β f).coeff q) :=
    (congrArg restriction ((hon n q).trans (congrArg (fun s => s.coeff q) hn))).trans (hres _).symm
  have hzero (l : masterOrdinaryCoordinateSubgroup N₁[X]) (hl : l ∉ Set.range inc) :
      restriction ((intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω n).coeff l) = 0 :=
    (congrArg restriction (hoff n l hl)).trans (map_zero restriction)
  refine ⟨⟨n, hout⟩, fun d => ?_⟩
  rw [hcoeff d]
  refine ⟨?_, ?_, ?_⟩
  · have key := extended_coeff_single_mul inc hinc
      ((localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl)
        (masterCocharacter (masterCurveCoordinates X I r hr hcodim g β))).toRingHom.comp
        ((RingHom.fst _ _).comp (masterBorelRestrictionEquiv X I r hr hcodim g).toRingHom))
      ⟨1, one_pos, fun _ => (one_mul _).symm⟩
      (localizedRationalGiventalToSeries X I r hr hcodim g ω f) ⟨_, hrel.2.2.2.2.1⟩ multX
      input.coeff hinput (hoff f)
      (fun l => (restriction
        ((intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω n).coeff l)).1)
      (fun q => (congrArg Prod.fst (hshift q)).trans
        (congrArg Prod.fst ((masterBorelRestrictionEquiv X I r hr hcodim g).apply_symm_apply _)))
      (fun l hl => congrArg Prod.fst (hzero l hl)) (-oM + d)
    rw [hoff' d oX _ (by rw [hX, hM]; exact map_sub _ _ _)] at key
    refine key.trans (congrArg (fun v => multX * localizedBorelTranslate (ComplexPoint X)
      (fun _ _ => rfl) (masterCocharacter (masterCurveCoordinates X I r hr hcodim g β)) v) ?_)
    exact congrArg Prod.fst (hres _)
  · have key := extended_coeff_single_mul inc hinc
      ((localizedBorelTranslate (ComplexPoint Z[X,I]) (fun _ _ => rfl)
        (masterCocharacter (masterCurveCoordinates X I r hr hcodim g β))).toRingHom.comp
        (((RingHom.fst _ _).comp (RingHom.snd _ _)).comp
          (masterBorelRestrictionEquiv X I r hr hcodim g).toRingHom))
      ⟨1, one_pos, fun _ => (one_mul _).symm⟩
      (localizedRationalGiventalToSeries X I r hr hcodim g ω f) ⟨_, hrel.2.2.2.2.2.1⟩ multZ
      input.coeff hinput (hoff f)
      (fun l => (restriction
        ((intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω n).coeff l)).2.1)
      (fun q => (congrArg (fun v => v.2.1) (hshift q)).trans
        (congrArg (fun v => v.2.1)
          ((masterBorelRestrictionEquiv X I r hr hcodim g).apply_symm_apply _)))
      (fun l hl => congrArg (fun v => v.2.1) (hzero l hl)) (-oM + d)
    rw [hoff' d oZ _ (by rw [hZ, hM]; exact map_sub _ _ _)] at key
    refine key.trans (congrArg (fun v => multZ * localizedBorelTranslate (ComplexPoint Z[X,I])
      (fun _ _ => rfl) (masterCocharacter (masterCurveCoordinates X I r hr hcodim g β)) v) ?_)
    exact congrArg (fun v => v.2.1) (hres _)
  · have key := extended_coeff_single_mul inc hinc
      ((localizedBorelTranslate (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
        (masterCocharacter (masterCurveCoordinates X I r hr hcodim g β))).toRingHom.comp
        (((RingHom.snd _ _).comp (RingHom.snd _ _)).comp
          (masterBorelRestrictionEquiv X I r hr hcodim g).toRingHom))
      ⟨1, one_pos, fun _ => (one_mul _).symm⟩
      (localizedRationalGiventalToSeries X I r hr hcodim g ω f) ⟨_, hrel.2.2.2.2.2.2⟩ multXt
      input.coeff hinput (hoff f)
      (fun l => (restriction
        ((intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω n).coeff l)).2.2)
      (fun q => (congrArg (fun v => v.2.2) (hshift q)).trans
        (congrArg (fun v => v.2.2)
          ((masterBorelRestrictionEquiv X I r hr hcodim g).apply_symm_apply _)))
      (fun l hl => congrArg (fun v => v.2.2) (hzero l hl)) (-oM + d)
    rw [hoff' d oXt _ (by rw [hXt, hM]; exact map_sub _ _ _)] at key
    refine key.trans (congrArg (fun v => multXt * localizedBorelTranslate (ComplexPoint Bl[X,I])
      (fun _ _ => rfl) (masterCocharacter (masterCurveCoordinates X I r hr hcodim g β)) v) ?_)
    exact congrArg (fun v => v.2.2) (hres _)

end HodgeAtoms
