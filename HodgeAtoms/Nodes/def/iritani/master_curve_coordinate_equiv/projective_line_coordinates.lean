module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap.chart_data.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.ComplexProjectiveSpace
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "ℤᵘ" => ULift.{0} ℤ
set_option hygiene false in
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) ℤᵘ
local notation "hT" => TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
  (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "𝒰" => (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
  (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤᵘ) (fun i => MvPolynomial.isHomogeneous_X _ i)
  (fun _ => Nat.zero_lt_one)
  (AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 2) ℤᵘ)).openCover
local notation "qP" => (pullback.snd (Grp.X Ttor).hom (Pline).hom ≫
  pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))
local notation "𝒱" => (𝒰).pullback₁ qP

/-- Global sections pull back along a composite in two steps. -/
private theorem appTop_appTop {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (s : Γ(Z, ⊤)) :
    a.appTop.hom (b.appTop.hom s) = (a ≫ b).appTop.hom s := by
  have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop a b)) s
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h.symm

/-- The first torus character takes the value `t` at the torus point of `t`. -/
private theorem torusPoint_character (t : ℂˣ) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
      (((ClosedPointAction.pointsEquiv.symm t : 𝟙_ (Over S) ⟶ Grp.X Ttor).left ≫
          eqToHom hT).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (Finsupp.single (default : Fin 1) 1)) 1))) = (t : ℂ) := by
  have hpt : (ClosedPointAction.pointsEquiv.symm t : 𝟙_ (Over S) ⟶ Grp.X Ttor).left ≫
        eqToHom hT =
      Spec.map (CommRingCat.ofHom (ClosedPointAction.firstStage
        (ClosedPointAction.pointsEquiv.symm t)).ofConv.toRingHom) := by
    have hp := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
      (TauCeti.SplitTorus.characterGroup (Fin 1))
      (ClosedPointAction.baseIso.hom ≫ ClosedPointAction.pointsEquiv.symm t)
    rw [Over.comp_left, show ClosedPointAction.baseIso.hom.left = 𝟙 S from rfl] at hp
    exact hp
  rw [hpt]
  have hnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom
      (ClosedPointAction.firstStage
        (ClosedPointAction.pointsEquiv.symm t)).ofConv.toRingHom)))
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (Finsupp.single (default : Fin 1) 1)) 1))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
  refine hnat.trans ?_
  have hinv : (Scheme.ΓSpecIso (CommRingCat.of
        (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of
        (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (Finsupp.single (default : Fin 1) 1)) 1)) =
      MonoidAlgebra.single (Multiplicative.ofAdd
        (Finsupp.single (default : Fin 1) 1)) 1 := by
    have e := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of
        (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ)))))))
      (MonoidAlgebra.single (Multiplicative.ofAdd
        (Finsupp.single (default : Fin 1) 1)) 1)
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply,
      RingHom.id_apply] using e
  rw [hinv]
  show (ClosedPointAction.firstStage (ClosedPointAction.pointsEquiv.symm t)).ofConv
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) 1)) 1) = (t : ℂ)
  rw [ClosedPointAction.monomial_pullback, Finsupp.single_eq_same, zpow_one]

/-- On the chart `v₀ ≠ 0`, the scaling morphism sends the pair (torus point `t`, `[v₀:v₁]`) to
`[v₀ : t v₁]`. -/
private theorem scaling_chart_zero (t : ℂˣ) (v : Fin 2 → ℂ) (hv : v ≠ 0) (h0 : v 0 ≠ 0) :
    (lift (ClosedPointAction.pointsEquiv.symm t : 𝟙_ (Over S) ⟶ Grp.X Ttor)
        (vectorToComplexPoint v hv)).left ≫
      (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
      chartIntegralProjAt (![v 0, t * v 1] : Fin 2 → ℂ) 0 h0 := by
  set L := (lift (ClosedPointAction.pointsEquiv.symm t : 𝟙_ (Over S) ⟶ Grp.X Ttor)
    (vectorToComplexPoint v hv)).left with hL
  have hL1 : L ≫ pullback.fst (Grp.X Ttor).hom (Pline).hom =
      (ClosedPointAction.pointsEquiv.symm t : 𝟙_ (Over S) ⟶ Grp.X Ttor).left :=
    congrArg (·.left) (lift_fst (ClosedPointAction.pointsEquiv.symm t : 𝟙_ (Over S) ⟶ Grp.X Ttor)
      (vectorToComplexPoint v hv))
  have hL2 : L ≫ pullback.snd (Grp.X Ttor).hom (Pline).hom = vectorToProjectiveSpace v hv :=
    congrArg (·.left) (lift_snd (ClosedPointAction.pointsEquiv.symm t : 𝟙_ (Over S) ⟶ Grp.X Ttor)
      (vectorToComplexPoint v hv))
  have hq : L ≫ qP = Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation v 0 h0)) ≫
      (𝒰).f (0 : Fin 2) := by
    refine (Category.assoc L _ _).symm.trans ((congrArg (· ≫ pullback.snd (terminal.from S)
      (terminal.from (Proj 𝒜))) hL2).trans ?_)
    exact (vectorToProjectiveSpace_toProj v hv).trans
      (chartIntegralProj_eq_chartIntegralProjAt v hv 0 h0)
  let l : S ⟶ (𝒱).X (0 : Fin 2) :=
    pullback.lift L (Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation v 0 h0))) hq
  have hl1 : l ≫ (𝒱).f (0 : Fin 2) = L := pullback.lift_fst _ _ _
  have hl2 : l ≫ (𝒰).pullbackHom qP (0 : Fin 2) =
      Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation v 0 h0)) := pullback.lift_snd _ _ _
  have hdata := scalingActionChartData (k := ℂ) (index := Fin 1) (0 : Fin 2)
  refine (congrArg (· ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫
    pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) hl1.symm).trans ?_
  refine (Category.assoc l _ _).trans ?_
  refine (congrArg (l ≫ ·) ((projectiveLineScaling_on_chart (k := ℂ) (index := Fin 1)
    (0 : Fin 2)).trans hdata.1)).trans ?_
  refine (Category.assoc l _ _).symm.trans ((Category.assoc (l ≫ ((𝒱).X (0 : Fin 2)).toSpecΓ)
    _ _).symm.trans ?_)
  refine congrArg (· ≫ (𝒰).f (0 : Fin 2)) ?_
  rw [← Spec.map_preimage ((l ≫ ((𝒱).X (0 : Fin 2)).toSpecΓ) ≫ Spec.map (CommRingCat.ofHom
    (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0)))]
  refine congrArg Spec.map (CommRingCat.hom_ext ?_)
  -- value of the ring map of the composite
  have hval : ∀ x : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)),
      (Spec.preimage ((l ≫ ((𝒱).X (0 : Fin 2)).toSpecΓ) ≫ Spec.map (CommRingCat.ofHom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0)))).hom x =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom (l.appTop.hom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 x)) := by
    intro x
    refine (specPreimage_apply (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜
      (MvPolynomial.X (0 : Fin 2)))) _ x).trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom ?_)
    have h1 : (Spec.map (CommRingCat.ofHom
          (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0))).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of
            (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0)))).inv.hom x) =
        (Scheme.ΓSpecIso (CommRingCat.of Γ((𝒱).X (0 : Fin 2), ⊤))).inv.hom
          (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 x) := by
      have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0))).symm) x
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h2
      exact h2
    have h2 : ((𝒱).X (0 : Fin 2)).toSpecΓ.appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of Γ((𝒱).X (0 : Fin 2), ⊤))).inv.hom
            (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 x)) =
        scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 x := by
      have e := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Iso.inv_hom_id (Scheme.ΓSpecIso Γ((𝒱).X (0 : Fin 2), ⊤))))
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0 x)
      simpa only [Scheme.toSpecΓ_appTop, CommRingCat.of_carrier, CommRingCat.hom_comp,
        CommRingCat.hom_id, RingHom.comp_apply, RingHom.id_apply] using e
    exact (appTop_appTop (l ≫ ((𝒱).X (0 : Fin 2)).toSpecΓ) _ _).symm.trans
      ((congrArg _ h1).trans ((appTop_appTop l _ _).symm.trans (congrArg l.appTop.hom h2)))
  apply awayRingHom_ext (n := 1) 0
  · intro a
    exact DFunLike.congr_fun (degreeZero_ringHom_unique (n := 1)
      (((Spec.preimage ((l ≫ ((𝒱).X (0 : Fin 2)).toSpecΓ) ≫ Spec.map (CommRingCat.ofHom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) 0)))).hom).comp
        (HomogeneousLocalization.fromZeroRingHom (UniversalGrading 1)
          (Submonoid.powers (MvPolynomial.X 0 : UniversalRing 1))))
      ((awayCoordinateEvaluation (![v 0, t * v 1] : Fin 2 → ℂ) 0 h0).comp
        (HomogeneousLocalization.fromZeroRingHom (UniversalGrading 1)
          (Submonoid.powers (MvPolynomial.X 0 : UniversalRing 1))))) a
  · intro j
    refine (hval _).trans ?_
    have hR : awayCoordinateEvaluation (![v 0, t * v 1] : Fin 2 → ℂ) 0 h0 (chartCoordinate 0 j) =
        (![v 0, t * v 1] : Fin 2 → ℂ) j * (v 0)⁻¹ := by
      unfold chartCoordinate
      refine (awayCoordinateEvaluation_mk (![v 0, t * v 1] : Fin 2 → ℂ) 0 h0 1 _
        (MvPolynomial.isHomogeneous_X (ULift ℤ) j)).trans ?_
      rw [coordinateEvaluationHom_X, pow_one]
      rfl
    refine Eq.trans ?_ hR.symm
    have hA := hdata.2 1 (MvPolynomial.X j)
      (by simpa using MvPolynomial.isHomogeneous_X ℤᵘ j)
    have hA' := hA.trans (MvPolynomial.eval₂Hom_X' _ _ j)
    refine (congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom (l.appTop.hom z))
      hA').trans ?_
    match j with
    | 0 =>
      dsimp only
      rw [ite_eq_left rfl, map_one, map_one]
      exact (mul_inv_cancel₀ h0).symm
    | 1 =>
      dsimp only
      rw [ite_eq_right (by decide), map_mul, map_mul]
      refine (congrArg₂ (· * ·) (x' := (t : ℂ)) (y' := v 1 * (v 0)⁻¹) ?_ ?_).trans
        (mul_assoc _ _ _).symm
      · refine (congrArg _ (appTop_appTop l _ _)).trans ?_
        have he : l ≫ (𝒱).f (0 : Fin 2) ≫ pullback.fst (Grp.X Ttor).hom (Pline).hom ≫
            eqToHom hT = (ClosedPointAction.pointsEquiv.symm t : 𝟙_ (Over S) ⟶ Grp.X Ttor).left ≫
              eqToHom hT := by
          rw [← Category.assoc, hl1, ← Category.assoc, hL1]
        rw [he, ite_eq_left rfl]
        exact torusPoint_character t
      · refine (congrArg _ (appTop_appTop l _ _)).trans ?_
        rw [hl2]
        have hnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          (Scheme.ΓSpecIso_naturality
            (CommRingCat.ofHom (awayCoordinateEvaluation v 0 h0))))
          ((Scheme.ΓSpecIso (CommRingCat.of
            (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
              (HomogeneousLocalization.Away.mk 𝒜
                (MvPolynomial.isHomogeneous_X _ (0 : Fin 2)) 1
                (MvPolynomial.X (1 - (0 : Fin 2)))
                (by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) (1 - (0 : Fin 2)))))
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
        refine hnat.trans ?_
        have hinv : (Scheme.ΓSpecIso (CommRingCat.of
              (HomogeneousLocalization.Away 𝒜
                (MvPolynomial.X (0 : Fin 2))))).hom.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (HomogeneousLocalization.Away 𝒜
                (MvPolynomial.X (0 : Fin 2))))).inv.hom
                (HomogeneousLocalization.Away.mk 𝒜
                  (MvPolynomial.isHomogeneous_X _ (0 : Fin 2)) 1
                  (MvPolynomial.X (1 - (0 : Fin 2)))
                  (by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) (1 - (0 : Fin 2))))) =
            HomogeneousLocalization.Away.mk 𝒜
              (MvPolynomial.isHomogeneous_X _ (0 : Fin 2)) 1
              (MvPolynomial.X (1 - (0 : Fin 2)))
              (by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) (1 - (0 : Fin 2))) := by
          have e := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
            (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of
              (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))))))
            (HomogeneousLocalization.Away.mk 𝒜
              (MvPolynomial.isHomogeneous_X _ (0 : Fin 2)) 1
              (MvPolynomial.X (1 - (0 : Fin 2)))
              (by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) (1 - (0 : Fin 2))))
          simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply,
            RingHom.id_apply] using e
        rw [hinv]
        show awayCoordinateEvaluation v 0 h0 _ = _
        refine (awayCoordinateEvaluation_mk _ 0 h0 1 _
          (MvPolynomial.isHomogeneous_X (ULift ℤ) (1 - (0 : Fin 2)))).trans ?_
        rw [coordinateEvaluationHom_X, pow_one]
        rfl

/-- The endpoint `i` of the scaling action is the point whose only nonzero coordinate is the
`i`-th one. -/
theorem scalingActionEndpoint_eq_vector (i : Fin 2) :
    (scalingActionEndpoint (B := S) i : ComplexPoint Pline) =
      vectorToComplexPoint (n := 1) (Pi.single i (1 : ℂ))
        (Pi.single_ne_zero_iff.mpr one_ne_zero) := by
  obtain ⟨⟨v, hv⟩, hz⟩ := surjective_vectorToComplexPoint (n := 1)
    (scalingActionEndpoint (B := S) i : ComplexPoint Pline)
  have hz' : vectorToComplexPoint v hv = (scalingActionEndpoint (B := S) i : ComplexPoint Pline) := hz
  have hj : ∀ j : Fin 2, j ≠ i → v j = 0 := by
    intro j hji
    by_contra hvj
    have h1 := scalingActionEndpoint_preimage_basicOpen (B := S) i j
    rw [ite_eq_right hji] at h1
    have h2 := chartIntegralProj_preimage_basicOpen (n := 1) v hv (MvPolynomial.X j) zero_lt_one
      (MvPolynomial.isHomogeneous_X _ _)
    rw [coordinateEvaluationHom_X, ite_eq_right hvj, ← vectorToProjectiveSpace_toProj v hv] at h2
    have h3 : vectorToProjectiveSpace v hv = (scalingActionEndpoint (B := S) i).left :=
      congrArg (·.left) hz'
    rw [h3] at h2
    have h4 := h2.symm.trans h1
    rw [Scheme.basicOpen_zero] at h4
    exact top_ne_bot h4
  have hvi : v i ≠ 0 := by
    intro h
    refine hv (funext fun j => ?_)
    by_cases hji : j = i
    · rw [hji]; exact h
    · exact hj j hji
  have hsm : v = v i • (Pi.single i (1 : ℂ) : Fin 2 → ℂ) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hj j hji, hji]
  rw [← hz']
  have h := vectorToComplexPoint_smul (n := 1) (Pi.single i (1 : ℂ))
    (Pi.single_ne_zero_iff.mpr one_ne_zero) (v i) hvi
  rw [← h]
  congr 1

/-- The scaling action on complex points of the projective line in homogeneous coordinates:
`t • [v₀ : v₁] = [v₀ : t v₁]`. The point `[0 : 1]` is covered by its being fixed. -/
theorem projectiveLineChartAction_vector :
    letI : ModObj (Grp.X Ttor) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let pt : ∀ v : Fin 2 → ℂ, v ≠ 0 → ComplexPoint Pline :=
      fun v hv => vectorToComplexPoint (n := 1) v hv
    let pInf : ComplexPoint Pline := scalingActionEndpoint (B := S) (1 : Fin 2)
    ∀ (_ : ∀ t : ℂˣ, t • pInf = pInf)
      (t : ℂˣ) (v : Fin 2 → ℂ) (hv : v ≠ 0) (hv' : (![v 0, t * v 1] : Fin 2 → ℂ) ≠ 0),
      t • pt v hv = pt (![v 0, t * v 1] : Fin 2 → ℂ) hv' := by
  refine fun hfix t v hv hv' => ?_
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      refine hv (funext fun j => ?_)
      match j with
      | 0 => exact h0
      | 1 => exact h1
    have hpt : ∀ (w : Fin 2 → ℂ) (hw : w ≠ 0) (_ : w 0 = 0) (_ : w 1 ≠ 0),
        vectorToComplexPoint (n := 1) w hw =
          (scalingActionEndpoint (B := S) (1 : Fin 2) : ComplexPoint Pline) := by
      intro w hw hw0 hw1
      rw [scalingActionEndpoint_eq_vector]
      rw [← vectorToComplexPoint_smul (n := 1) (Pi.single 1 (1 : ℂ))
        (Pi.single_ne_zero_iff.mpr one_ne_zero) (w 1) hw1]
      congr 1
      funext j
      match j with
      | 0 => simpa using hw0
      | 1 => simp
    exact (congrArg _ (hpt v hv h0 h1)).trans
      ((hfix t).trans (hpt _ hv' h0 (mul_ne_zero t.ne_zero h1)).symm)
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (Over.w _).trans (Over.w _).symm
    · refine Eq.trans ?_ ((vectorToProjectiveSpace_toProj (n := 1) _ hv').trans
        (chartIntegralProj_eq_chartIntegralProjAt _ hv' 0 h0)).symm
      refine Eq.trans ?_ (scaling_chart_zero t v hv h0)
      rw [← projectiveLineChartAction_smul (k := ℂ) (index := Fin 1)]
      exact Category.assoc _ _ _

end HodgeAtoms
