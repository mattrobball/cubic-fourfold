module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.degeneration_infinity_divisor_effective_cartier
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_point_factor_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_infinity_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I


/-- The lift of a vertical fibre outside the centre is contracted on X, has degree
one against the infinity component and misses the exceptional divisor. -/
@[blueprint "master_outside_fibre_coordinates"]
theorem masterOutsideFibreCoordinates
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (x : S[K] ⟶ X.left) (hx : ∀ p, x p ∉ Set.range I.subschemeι)
    (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp)
    (h₁ : f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left =
        ProjectiveSpace.toBase (Fin 2) S[K] ≫ x)
    (h₂ : f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left = 𝟙 _) :
    let hpr1 : IsProper (fst X Pline[S[K]]).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper (X ⊗ Pline[S[K]]).hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let hphi : IsProper C[X,I].blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ Pline[S[K]]).hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom
    let hw : IsProper w := inferInstance
    let hn : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left :=
      Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S[K])
    let δ := numericalCurveClassOfMap w f
    (blowupCurveCoordinateHomomorphism (K := K) R X I r hr hcodim model g).1 δ =
      (0, ![1, 0, 0]) := by
  intro hpr1 hXP1 hphi w hw hn δ
  let XP1 : Over S[K] := X ⊗ Pline[S[K]]
  let pushPhi :=
    properNumericalCurvePushforward (V := C[X,I].blowUp) (W := XP1.left)
      (v := w) (w := XP1.hom) C[X,I].blowUpπ rfl
  let pushPr1 :=
    properNumericalCurvePushforward (V := XP1.left) (W := X.left)
      (v := XP1.hom) (w := X.hom) (fst X Pline[S[K]]).left
      (Over.w (fst X Pline[S[K]]))
  let q := C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left
  have hbaseq : q ≫ X.hom = w := by
    rfl
  have hcompose :
      pushPr1 (pushPhi δ) =
      properNumericalCurvePushforward q hbaseq δ := by
    exact properNumericalCurvePushforward_comp_apply
      (f := C[X,I].blowUpπ) (hfw := rfl)
      (g := (fst X Pline[S[K]]).left)
      (hgu := Over.w (fst X Pline[S[K]])) δ
  have hzero : properNumericalCurvePushforward q hbaseq δ = 0 := by
    exact properNumericalCurvePushforward_pointFactorZero
      (v := w) (w := X.hom) (g := q) hbaseq (f := f)
      (z := x) (by simpa [q, Category.assoc] using h₁)
  have hinf := blowupStrictFiberInfinityDegree X I model g f h₂
  have hExc : degreeOnNumericalQuotient w g.deformationCartier.toInvertibleSheaf.dual δ = 0 := by
    let : IsProper w := hw
    let : (C[X,I].blowUp).Over S[K] := ⟨w⟩
    let : IsProper (C[X,I].blowUp ↘ S[K]) := by
      change IsProper w
      exact hw
    let : (Pline[S[K]].left).Over S[K] := ⟨ProjectiveSpace.toBase (Fin 2) S[K]⟩
    let : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left := hn
    let : (Pline[S[K]]).left.IsCurveOver K := blowupStrictFiberProjectiveLineIsCurve
    have h₂' : f ≫ (C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left) = 𝟙 _ := by
      simpa [Category.assoc] using h₂
    have hbase : f ≫ (C[X,I].blowUp ↘ S[K]) = (Pline[S[K]].left ↘ S[K]) := by
      change f ≫ (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom) = _
      rw [← Over.w (snd X Pline[S[K]])]
      calc
        f ≫ (C[X,I].blowUpπ ≫ ((snd X Pline[S[K]]).left ≫
            (Pline[S[K]].left ↘ S[K]))) =
            (f ≫ (C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left)) ≫
              (Pline[S[K]].left ↘ S[K]) := by simp [Category.assoc]
        _ = (𝟙 _) ≫ (Pline[S[K]].left ↘ S[K]) := by rw [h₂']
        _ = (Pline[S[K]].left ↘ S[K]) := by simp
    have hpair := HodgeAtoms.BlowupCoefficientRings.properCyclePairing_generalImageCyclePairing
      (k := K) f hbase g.deformationCartier.toInvertibleSheaf.dual
    have hempty : C[X,I].exceptionalDivisor.comap f = ⊤ := by
      change (C[X,I].comap C[X,I].blowUpπ).comap f = ⊤
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.support_eq_bot_iff,
        Scheme.IdealSheafData.support_comap]
      ext y
      constructor
      · intro hy
        have hmem : (f ≫ C[X,I].blowUpπ) y ∈ Set.range C[X,I].subschemeι := by
          rw [Scheme.IdealSheafData.range_subschemeι]
          exact hy
        obtain ⟨v, hv⟩ := hmem
        exfalso
        apply hx (ProjectiveSpace.toBase (Fin 2) S[K] y)
        refine ⟨(masterBlowupCentreSubschemeIso X I).inv v, ?_⟩
        have h := congrArg (fun u => u ((masterBlowupCentreSubschemeIso X I).inv v))
          (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X I)
        simp only [Scheme.Hom.comp_apply] at h
        have he : (masterBlowupCentreSubschemeIso X I).hom
            ((masterBlowupCentreSubschemeIso X I).inv v) = v := by
          rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
          rfl
        rw [← h, he]
        change (fst X Pline[S[K]]).left (C[X,I].subschemeι v) = _
        rw [hv]
        exact congrArg (fun u => u y) h₁
      · simp
    have hd : (C[X,I].exceptionalDivisor.comap f).IsEffectiveCartier := by
      rw [hempty]
      exact Scheme.IdealSheafData.isEffectiveCartier_top _
    have hunit : LineBundleClass.mk hd.toInvertibleSheaf = 1 := by
      have ht : ∀ (D : (Pline[S[K]]).left.IdealSheafData) (hD : D.IsEffectiveCartier),
          D = ⊤ → LineBundleClass.mk hD.toInvertibleSheaf = 1 := by
        rintro _ hD rfl
        exact LineBundleClass.mk_toInvertibleSheaf_top
      exact ht _ hd hempty
    change HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        (C[X,I].blowUp ↘ S[K]) g.deformationCartier.toInvertibleSheaf.dual
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle f) = 0
    rw [hpair, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      g.deformationCartier.pullback_mk_toInvertibleSheaf hd, hunit, inv_one,
      LineBundleClass.eulerDegree_one]
  let hXinf := HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g
  change (pushPr1 (pushPhi δ),
      ![(degreeOnNumericalQuotient w hXinf.toInvertibleSheaf.dual) δ,
        -(degreeOnNumericalQuotient w g.deformationCartier.toInvertibleSheaf.dual) δ,
        0]) =
    (0, ![1, 0, 0])
  rw [hcompose, hzero, hExc, neg_zero, show
    (degreeOnNumericalQuotient w hXinf.toInvertibleSheaf.dual) δ = 1 from hinf]

end HodgeAtoms.BlowupCoefficientRings
