module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.affine
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.shift
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.translation
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.linear
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import TauCeti.Algebra.BigOperators.Finprod

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Translating a master family by an effective curve class translates its three Fourier images by
the coordinates of that class. -/
@[blueprint "master_fourier_images_translate"]
theorem masterFourierImages_translate
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (M : Type) :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let F := ComplexPoint W[X.over,I]
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    ∀ (δ : D) (f v : D → M → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      (∀ d m, v (δ + d) m = f d m) →
      (∀ d, (∀ d', d ≠ δ + d') → ∀ m, v d m = 0) →
      MasterFourierImages X I r hr codimension g M v (fun l => bx (l - coord δ))
        (fun l => bt (l - coord δ)) (fun j l => cz j (l.1 - coord δ, l.2)) := by
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let coord : D → Λ := fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  let FX := ComplexPoint X.over
  let Ft := ComplexPoint Bl[X.over,I]
  let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
  letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
  letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
  letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  refine fun δ f v bx bt cz him hv hv0 => ?_
  rw [masterFourierImages_def] at him ⊢
  obtain ⟨exc, hexc, hX, hT, series, hs, hcz⟩ := him
  classical
  have hcoord_add : ∀ a b : D, coord (a + b) = coord a + coord b := by
    intro a b
    show lat.1.2.1 (masterBlowupCurveEquiv X.over I (a + b).val) =
      lat.1.2.1 (masterBlowupCurveEquiv X.over I a.val) +
        lat.1.2.1 (masterBlowupCurveEquiv X.over I b.val)
    have hval : (a + b).val = a.val + b.val := rfl
    rw [hval, map_add, map_add]
  have hcoordX : ∀ d, coord (δ + d) = coord d + coord δ := fun d => by
    rw [hcoord_add, add_comm]
  obtain ⟨unitsX, -, huX, -, -⟩ :=
    (fixedDivisorFourierImage_def FX coord _ true _ _ _ _).mp hX
  obtain ⟨unitsT, -, huT, -, -⟩ :=
    (fixedDivisorFourierImage_def Ft coord _ false _ _ _ _).mp hT
  have hfixX : ∀ (a : LaurentPolynomial (OrdinaryCohomologyRing FX ℂ)) (b : ℤ),
      localizedBorelTranslate FX (fun _ _ => rfl) b (fixedDivisorBorelLaurentEvaluation FX a) =
        fixedDivisorBorelLaurentEvaluation FX a :=
    fun a b => (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation FX b).1 a
  have hfixT : ∀ (a : LaurentPolynomial (OrdinaryCohomologyRing Ft ℂ)) (b : ℤ),
      localizedBorelTranslate Ft (fun _ _ => rfl) b (fixedDivisorBorelLaurentEvaluation Ft a) =
        fixedDivisorBorelLaurentEvaluation Ft a :=
    fun a b => (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation Ft b).1 a
  have hevTX : fixedDivisorBorelLaurentEvaluation FX (LaurentPolynomial.T (1 : ℤ)) =
      localizedZ FX := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec FX).2.2 1
    simp only [Nat.cast_one, pow_one] at h
    exact h.trans (localizedZ_def FX).symm
  have hevTT : fixedDivisorBorelLaurentEvaluation Ft (LaurentPolynomial.T (1 : ℤ)) =
      localizedZ Ft := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec Ft).2.2 1
    simp only [Nat.cast_one, pow_one] at h
    exact h.trans (localizedZ_def Ft).symm
  have hzX : ∀ b, localizedBorelTranslate FX (fun _ _ => rfl) b (localizedZ FX) =
      localizedZ FX := by
    intro b
    rw [← hevTX]
    exact hfixX _ b
  have hzT : ∀ b, localizedBorelTranslate Ft (fun _ _ => rfl) b (localizedZ Ft) =
      localizedZ Ft := by
    intro b
    rw [← hevTT]
    exact hfixT _ b
  have hembX : ∀ (a : OrdinaryCohomologyRing FX ℂ) (b : ℤ),
      localizedBorelTranslate FX (fun _ _ => rfl) b (embedOrdinaryToLocalized FX a) =
        embedOrdinaryToLocalized FX a := by
    intro a b
    rw [← (fixedDivisorBorelLaurentEvaluation_spec FX).1]
    exact hfixX _ b
  have hembT : ∀ (a : OrdinaryCohomologyRing Ft ℂ) (b : ℤ),
      localizedBorelTranslate Ft (fun _ _ => rfl) b (embedOrdinaryToLocalized Ft a) =
        embedOrdinaryToLocalized Ft a := by
    intro a b
    rw [← (fixedDivisorBorelLaurentEvaluation_spec Ft).1]
    exact hfixT _ b
  have hlamX : ∀ b, localizedBorelTranslate FX (fun _ _ => rfl) b (localizedLambda FX) =
      localizedLambda FX - (b : ℂ) • localizedZ FX :=
    fun b => (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation FX b).2
  have hlamT : ∀ b, localizedBorelTranslate Ft (fun _ _ => rfl) b (localizedLambda Ft) =
      localizedLambda Ft - (b : ℂ) • localizedZ Ft :=
    fun b => (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation Ft b).2
  have hnormalX : ∀ a c, localizedBorelTranslate FX (fun _ _ => rfl) a
      (masterNormalFactorX X.over c) = masterNormalFactorX X.over (c + a) := by
    intro a c
    simp only [masterNormalFactorX_def]
    rw [map_add, map_sub, map_zero, hlamX a, map_smul, hzX a, Int.cast_add, add_smul]
    abel
  have hnormalT : ∀ a c, localizedBorelTranslate Ft (fun _ _ => rfl) a
      (masterNormalFactorXt X.over I g c) = masterNormalFactorXt X.over I g (c + -a) := by
    intro a c
    simp only [(embedOrdinaryToLocalized_spec).2.2]
    rw [map_add, map_add, map_neg, hembT _ a, hlamT a, map_smul, hzT a, Int.cast_add,
      Int.cast_neg, add_smul, neg_smul]
    abel
  have htr0X : ∀ x : LocalizedBorelLoopCohomology FX ℂ,
      localizedBorelTranslate FX (fun _ _ => rfl) 0 x = x :=
    (trivialActionLocalizedHom_spec FX (fun _ _ => rfl)).2.2.2.1
  have htr0T : ∀ x : LocalizedBorelLoopCohomology Ft ℂ,
      localizedBorelTranslate Ft (fun _ _ => rfl) 0 x = x :=
    (trivialActionLocalizedHom_spec Ft (fun _ _ => rfl)).2.2.2.1
  have hvX : ∀ d m, (masterBorelRestrictionHom X.over I g (v (δ + d) m)).1 =
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ)) unitsX
        (if true then (0 : ℤ) else -(0 : ℤ))).1.1 *
        localizedBorelTranslate FX (fun _ _ => rfl) 0
          ((masterBorelRestrictionHom X.over I g (f d m)).1) := by
    intro d m
    rw [hv d m, htr0X]
    simp [iritaniChernMultiplier_zero]
  have hvT : ∀ d m, (masterBorelRestrictionHom X.over I g (v (δ + d) m)).2.2 =
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Ft ℂ)) unitsT
        (if false then (0 : ℤ) else -(0 : ℤ))).1.1 *
        localizedBorelTranslate Ft (fun _ _ => rfl) 0
          ((masterBorelRestrictionHom X.over I g (f d m)).2.2) := by
    intro d m
    rw [hv d m, htr0T]
    simp [iritaniChernMultiplier_zero]
  have hvX0 : ∀ d', d' ∉ Set.range (δ + ·) → ∀ m,
      (masterBorelRestrictionHom X.over I g (v d' m)).1 = 0 := by
    intro d' hd' m
    have hv0' : v d' m = 0 := hv0 d' (fun d hd => hd' ⟨d, hd.symm⟩) m
    simp [hv0']
  have hvT0 : ∀ d', d' ∉ Set.range (δ + ·) → ∀ m,
      (masterBorelRestrictionHom X.over I g (v d' m)).2.2 = 0 := by
    intro d' hd' m
    have hv0' : v d' m = 0 := hv0 d' (fun d hd => hd' ⟨d, hd.symm⟩) m
    simp [hv0']
  have kX := fixedDivisorFourierImage_shift FX coord coord (0, ![-1, 0, 1]) (coord δ) true
    (δ + ·) (fun a b hab => add_left_cancel hab) hcoordX 0 id 0 (masterNormalFactorX X.over)
    unitsX (fun d m => (masterBorelRestrictionHom X.over I g (f d m)).1)
    (fun d m => (masterBorelRestrictionHom X.over I g (v d m)).1) bx huX hnormalX hvX hvX0 hX
  have kT := fixedDivisorFourierImage_shift Ft coord coord (0, ![0, 0, 1]) (coord δ) false
    (δ + ·) (fun a b hab => add_left_cancel hab) hcoordX 0 id exc (masterNormalFactorXt X.over I g)
    unitsT (fun d m => (masterBorelRestrictionHom X.over I g (f d m)).2.2)
    (fun d m => (masterBorelRestrictionHom X.over I g (v d m)).2.2) bt huT hnormalT hvT hvT0 hT
  have hGzero : ∀ j, masterCenterChernGaussian X I r hr codimension j 0 = 0 := by
    intro j
    rw [masterCenterChernGaussian_def]
    show cohomologicalCenterChernGaussian
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) r hr j
        (fun i => ⟨LaurentPolynomial.C (algebraicBundleChernClass
          (masterCenterNormalData X I r hr codimension).1.over r
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
          (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
          algebraicBundleChernLaurentCentral _ r _ i⟩) 0 = 0
    rw [show (0 : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))) =
        (0 : ℂ) • 0 from by simp,
      (cohomologicalCenterChernGaussian_linear _ r hr j _).2]
    simp
  refine ⟨exc, hexc, ?_, ?_, fun d m =>
    if hd : ∃ d', d = δ + d' then series hd.choose m else 0, ?_, ?_⟩
  · simpa only [zero_zsmul, add_zero, id_eq] using kX
  · simpa only [zero_zsmul, add_zero, id_eq] using kT
  · intro d m
    dsimp only
    by_cases hd : ∃ d', d = δ + d'
    · obtain ⟨d', rfl⟩ := hd
      rw [dite_eq_left ⟨d', rfl⟩,
        show (⟨d', rfl⟩ : ∃ d'', δ + d' = δ + d'').choose = d' from
          add_left_cancel (⟨d', rfl⟩ : ∃ d'', δ + d' = δ + d'').choose_spec.symm, hv d' m]
      exact hs d' m
    · rw [dite_eq_right hd, hv0 d (fun d' hdd => hd ⟨d', hdd⟩) m, map_zero]
      show CenterInverseLambdaExpansion FZ 0 0
      exact centerInverseLambdaExpansion_zero FZ
  · intro j l m z
    obtain ⟨hfin', heq'⟩ := hcz j (l.1 - coord δ, l.2) m z
    have hfin'' : (Function.support (fun d => if coord d = l.1 - coord δ then
        ((masterCenterChernGaussian X I r hr codimension j (series d m)).coeff l.2).coeff z
        else 0)).Finite := hfin'
    have heq'' : cz j (l.1 - coord δ, l.2) m z =
        ∑ᶠ d, (if coord d = l.1 - coord δ then
          ((masterCenterChernGaussian X I r hr codimension j (series d m)).coeff l.2).coeff z
          else 0) := heq'
    have hterm_eq : ∀ d', (if coord (δ + d') = l.1 then
        ((masterCenterChernGaussian X I r hr codimension j
          (if hd : ∃ d'', δ + d' = δ + d'' then series hd.choose m else 0)).coeff l.2).coeff z
          else 0) =
        (if coord d' = l.1 - coord δ then
          ((masterCenterChernGaussian X I r hr codimension j (series d' m)).coeff l.2).coeff z
          else 0) := by
      intro d'
      have hseries_eq : (if hd : ∃ d'', δ + d' = δ + d'' then series hd.choose m else 0) =
          series d' m := by
        rw [dite_eq_left ⟨d', rfl⟩]
        exact congrArg (fun x => series x m)
          (add_left_cancel (⟨d', rfl⟩ : ∃ d'', δ + d' = δ + d'').choose_spec.symm)
      have hiff : coord (δ + d') = l.1 ↔ coord d' = l.1 - coord δ := by
        rw [hcoordX d', eq_sub_iff_add_eq]
      exact if_congr hiff (congrArg (fun e =>
        ((masterCenterChernGaussian X I r hr codimension j e).coeff l.2).coeff z) hseries_eq) rfl
    have hterm0 : ∀ d, d ∉ Set.range (δ + ·) → (if coord d = l.1 then
        ((masterCenterChernGaussian X I r hr codimension j
          (if hd : ∃ d', d = δ + d' then series hd.choose m else 0)).coeff l.2).coeff z
          else 0) = 0 := by
      intro d hd
      have hdi : (if hd : ∃ d', d = δ + d' then series hd.choose m else 0) = 0 :=
        dite_eq_right (fun h : ∃ d', d = δ + d' => hd ⟨h.choose, h.choose_spec.symm⟩)
      by_cases hc : coord d = l.1
      · rw [ite_eq_left hc]
        exact (congrArg (fun e =>
          ((masterCenterChernGaussian X I r hr codimension j e).coeff l.2).coeff z) hdi).trans
          ((congrArg (fun e => (e.coeff l.2).coeff z) (hGzero j)).trans (by simp))
      · rw [ite_eq_right hc]
    constructor
    · show (Function.support (fun d => if coord d = l.1 then
        ((masterCenterChernGaussian X I r hr codimension j
          (if hd : ∃ d', d = δ + d' then series hd.choose m else 0)).coeff l.2).coeff z
        else 0)).Finite
      refine (hfin''.image (δ + ·)).subset fun u hu => ?_
      by_contra hmem
      refine hu ?_
      by_cases hr : u ∈ Set.range (δ + ·)
      · obtain ⟨x, rfl⟩ := hr
        by_contra hx
        exact hmem ⟨x, fun h => hx ((hterm_eq x).trans h), rfl⟩
      · exact hterm0 u hr
    · show cz j (l.1 - coord δ, l.2) m z =
        ∑ᶠ d, (if coord d = l.1 then
          ((masterCenterChernGaussian X I r hr codimension j
            (if hd : ∃ d', d = δ + d' then series hd.choose m else 0)).coeff l.2).coeff z
          else 0)
      rw [heq'', ← TauCeti.finsum_comp_eq_of_injective
        (fun a b hab => add_left_cancel hab) _ hterm0]
      exact finsum_congr fun d => (hterm_eq d).symm

end HodgeAtoms
