module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import Hironaka.Scheme.BlowUp.Glue.Trivial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.CategoryTheory.Discrete.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open one_cycle_group
open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The curve coordinates of the two fixed components of the degeneration: a class `x` pushed
in from `X` at infinity has coordinate `(x, 0, 0, 0)`, and a class `x̃` pushed in from the
strict transform `X̃` has coordinate `(φ_* x̃, 0, -D · x̃, 0)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates"]
theorem kirwanFixedComponentCoordinates
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline :=
      standardProjectiveLineScalingAction S)
    (g : degenerationGeometry X I model) :
    let XP1 : Over S := X ⊗ Pline
    let hpr1 : IsProper (fst X Pline).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline)]
      infer_instance
    let hphiHat : IsProper C[X,I].blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let W : Over S := Over.mk (C[X,I].blowUpπ ≫ XP1.hom)
    let hW : IsProper W.hom := inferInstanceAs (IsProper (C[X,I].blowUpπ ≫ XP1.hom))
    let hphi : IsProper I.blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian X.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let Xt : Over S := Over.mk (I.blowUpπ ≫ X.hom)
    let hXt : IsProper Xt.hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.hom))
    let infW : X ⟶ W :=
      Over.homMk (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)) (by
        change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫
          C[X,I].blowUpπ ≫ XP1.hom = X.hom
        rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
          ← masterBlowup_hom]
        exact Over.w g.infinityComponent)
    let spW : Xt ⟶ W :=
      Over.homMk (g.special.left ≫ eqToHom (masterBlowup_left X I)) (by
        change (g.special.left ≫ eqToHom (masterBlowup_left X I)) ≫
          C[X,I].blowUpπ ≫ XP1.hom = Xt.hom
        rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
          ← masterBlowup_hom]
        exact Over.w g.special)
    let hiX : IsProper infW.left := by
      let : IsProper (infW.left ≫ W.hom) := by
        rw [show infW.left ≫ W.hom = X.hom from Over.w infW]
        infer_instance
      exact IsProper.of_comp infW.left W.hom
    let hiXt : IsProper spW.left := by
      let : IsProper (spW.left ≫ W.hom) := by
        rw [show spW.left ≫ W.hom = Xt.hom from Over.w spW]
        infer_instance
      exact IsProper.of_comp spW.left W.hom
    let phiPush := properNumericalCurvePushforward I.blowUpπ
      (rfl : I.blowUpπ ≫ X.hom = Xt.hom)
    let iXPush := properNumericalCurvePushforward infW.left (Over.w infW)
    let iXtPush := properNumericalCurvePushforward spW.left (Over.w spW)
    let excDegree := degreeOnNumericalQuotient Xt.hom g.ordinaryCartier.toInvertibleSheaf.dual
    let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
    let coord := lat.1.2.1
    (∀ x, coord (iXPush x) = (x, 0)) ∧
      ∀ x, coord (iXtPush x) = (phiPush x, ![0, -excDegree x, 0]) := by
  intro XP1 hpr1 hXP1 hphiHat W hW hphi Xt hXt infW spW hiX hiXt phiPush iXPush iXtPush
    excDegree lat coord
  let push :=
    (properNumericalCurvePushforward (fst X Pline).left (Over.w (fst X Pline))).comp
      (properNumericalCurvePushforward C[X,I].blowUpπ
        (rfl : C[X,I].blowUpπ ≫ XP1.hom = W.hom))
  let degInf := degreeOnNumericalQuotient W.hom
    (degenerationInfinityDivisorEffectiveCartier X I model
      g).toInvertibleSheaf.dual
  let degExc := degreeOnNumericalQuotient W.hom g.deformationCartier.toInvertibleSheaf.dual
  have project {A B : Over S} [IsProper A.hom] [IsProper B.hom]
      (f : A ⟶ B) [IsProper f.left] (L : InvertibleSheaf B.left) (x) :
      degreeOnNumericalQuotient B.hom L
          (properNumericalCurvePushforward f.left (Over.w f) x) =
        degreeOnNumericalQuotient A.hom ((InvertibleSheaf.pullback f.left).obj L) x := by
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      exact properCyclePairing_projection_formula f.left (Over.w f) L z
  have sameDegree {A : Over S} [IsProper A.hom] {L M : InvertibleSheaf A.left}
      (h : LineBundleClass.mk L = LineBundleClass.mk M) (x) :
      degreeOnNumericalQuotient A.hom L x = degreeOnNumericalQuotient A.hom M x := by
    obtain ⟨d, hd⟩ := oneCyclePairing_picardHom A.hom
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      change oneCyclePairing A.hom L z = oneCyclePairing A.hom M z
      rw [← hd L, ← hd M, h]
  have zeroDegree {A : Over S} [IsProper A.hom] {L : InvertibleSheaf A.left}
      (h : LineBundleClass.mk L = 1) (x) : degreeOnNumericalQuotient A.hom L x = 0 := by
    obtain ⟨d, hd⟩ := oneCyclePairing_picardHom A.hom
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      change oneCyclePairing A.hom L z = 0
      rw [← hd L, h]
      change d 0 z = 0
      rw [map_zero, AddMonoidHom.zero_apply]
  have separate (x y : oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker))
      (h : ∀ L, degreeOnNumericalQuotient X.hom L x =
        degreeOnNumericalQuotient X.hom L y) : x = y := by
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      induction y using QuotientAddGroup.induction_on with
      | H b =>
        apply (QuotientAddGroup.eq_iff_sub_mem).2
        apply AddSubgroup.mem_iInf.mpr
        intro L
        have hL : oneCyclePairing X.hom L a = oneCyclePairing X.hom L b := h L
        rw [AddMonoidHom.mem_ker, map_sub, hL, sub_self]
  let blowdown : W ⟶ XP1 := Over.homMk C[X,I].blowUpπ rfl
  let ordinaryBlowdown : Xt ⟶ X := Over.homMk I.blowUpπ rfl
  have : IsProper blowdown.left := hphiHat
  have : IsProper ordinaryBlowdown.left := hphi
  have hInfBd : infW ≫ blowdown = g.infinityComponent ≫ masterBlowupBlowdown X I := by
    apply Over.OverMorphism.ext
    change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫ C[X,I].blowUpπ =
      g.infinityComponent.left ≫ (masterBlowupBlowdown X I).left
    rw [masterBlowupBlowdown_left, Category.assoc]
  have hSpBd : spW ≫ blowdown = g.special ≫ masterBlowupBlowdown X I := by
    apply Over.OverMorphism.ext
    change (g.special.left ≫ eqToHom (masterBlowup_left X I)) ≫ C[X,I].blowUpπ =
      g.special.left ≫ (masterBlowupBlowdown X I).left
    rw [masterBlowupBlowdown_left, Category.assoc]
  have hInfLeftEq : infW.left = g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I) := rfl
  have hSpLeftEq : spW.left = g.special.left ≫ eqToHom (masterBlowup_left X I) := rfl
  have infOver : infW.left ≫ blowdown.left ≫ (fst X Pline).left =
      𝟙 X.left := by
    have h : infW ≫ blowdown ≫ fst X Pline = 𝟙 X := by
      rw [← Category.assoc, hInfBd, g.infinity_over]
      simp
    exact congrArg (fun f : X ⟶ X => f.left) h
  have specialOver : spW.left ≫ blowdown.left ≫ (fst X Pline).left =
      ordinaryBlowdown.left := by
    have h : spW ≫ blowdown ≫ fst X Pline = ordinaryBlowdown := by
      rw [← Category.assoc, hSpBd, g.special_over, Category.assoc]
      simp [ordinaryBlowdown]
    exact congrArg (fun f : Xt ⟶ X => f.left) h
  -- Test the two composite pushforwards against every line-bundle class.
  have hInfPush (x) : push (iXPush x) = x := by
    apply separate
    intro L
    change degreeOnNumericalQuotient X.hom L
      (properNumericalCurvePushforward (fst X Pline).left (Over.w (fst X Pline))
        (properNumericalCurvePushforward blowdown.left (Over.w blowdown)
          (properNumericalCurvePushforward infW.left (Over.w infW) x))) = _
    rw [project (fst X Pline), project blowdown, project infW]
    apply sameDegree
    simp only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
      infOver, LineBundleClass.pullback_id]
  have hSpecialPush (x) : push (iXtPush x) = phiPush x := by
    apply separate
    intro L
    change degreeOnNumericalQuotient X.hom L
      (properNumericalCurvePushforward (fst X Pline).left (Over.w (fst X Pline))
        (properNumericalCurvePushforward blowdown.left (Over.w blowdown)
          (properNumericalCurvePushforward spW.left (Over.w spW) x))) =
      degreeOnNumericalQuotient X.hom L
        (properNumericalCurvePushforward ordinaryBlowdown.left (Over.w ordinaryBlowdown) x)
    rw [project (fst X Pline), project blowdown, project spW, project ordinaryBlowdown]
    apply sameDegree
    simp only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, specialOver]
  let P : Over S := Pline
  let endpoint (j : Fin 2) := (scalingActionEndpoint (B := S) j).left
  let toLine := blowdown.left ≫ (snd X Pline).left
  have infinityToLine : infW.left ≫ toLine =
      X.hom ≫ endpoint 1 := by
    have h : infW ≫ blowdown ≫ snd X Pline =
        toUnit X ≫ scalingActionEndpoint (1 : Fin 2) := by
      rw [← Category.assoc, hInfBd, g.infinity_over]
      simp
    exact congrArg (fun f : X ⟶ Pline => f.left) h
  have specialToLine : spW.left ≫ toLine =
      Xt.hom ≫ endpoint 0 := by
    have h : spW ≫ blowdown ≫ snd X Pline =
        toUnit Xt ≫ scalingActionEndpoint (0 : Fin 2) := by
      rw [← Category.assoc, hSpBd, g.special_over, Category.assoc]
      simp [← Category.assoc, Xt]
    exact congrArg (fun f : Xt ⟶ Pline => f.left) h
  let infinityCartier := degenerationInfinityDivisorEffectiveCartier X I
    model g
  let slice (j : Fin 2) : X ⟶ XP1 :=
    CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint j)
  have sliceFst (j : Fin 2) : (slice j).left ≫ (fst X Pline).left = 𝟙 X.left := by
    have h : slice j ≫ fst X Pline = 𝟙 X := by simp [slice]
    exact congrArg (fun f : X ⟶ X => f.left) h
  have sliceSnd (j : Fin 2) : (slice j).left ≫ (snd X Pline).left = X.hom ≫ endpoint j := by
    have h : slice j ≫ snd X Pline = toUnit X ≫ scalingActionEndpoint j := by simp [slice]
    exact congrArg (fun f : X ⟶ P => f.left) h
  have infinityOverBase : infW.left ≫ blowdown.left = (slice 1).left := by
    have h : infW ≫ blowdown = slice 1 := by
      rw [hInfBd]
      exact g.infinity_over
    exact congrArg (fun f : X ⟶ XP1 => f.left) h
  have endpointsApart (x y : S) : endpoint 0 x ≠ endpoint 1 y := by
    classical
    let grading := MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)
    let ev (j : Fin 2) : MvPolynomial (Fin 2) (ULift ℤ) →+* Γ(S, ⊤) :=
      MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        (fun i => if i = j then 1 else 0)
    have hEv (j : Fin 2) : Ideal.map (ev j) (HomogeneousIdeal.irrelevant grading).toIdeal = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← show ev j (MvPolynomial.X j) = 1 by simp [ev]]
      exact Ideal.mem_map_of_mem (ev j)
        (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (MvPolynomial.isHomogeneous_X _ j))
    let toProj := pullback.snd (terminal.from S) (terminal.from (Proj grading))
    have preimageChart (j : Fin 2) :
        (endpoint j ≫ toProj) ⁻¹ᵁ Proj.basicOpen grading (MvPolynomial.X (0 : Fin 2)) =
          Scheme.basicOpen S (ev j (MvPolynomial.X 0)) := by
      have h : endpoint j ≫ toProj = Proj.fromOfGlobalSections grading (ev j) (hEv j) :=
        pullback.lift_snd _ _ _
      rw [h, Proj.fromOfGlobalSections_preimage_basicOpen grading (ev j) (hEv j)
        Nat.zero_lt_one (MvPolynomial.isHomogeneous_X _ _)]
    intro h
    have hx : x ∈ (endpoint 0 ≫ toProj) ⁻¹ᵁ Proj.basicOpen grading (MvPolynomial.X (0 : Fin 2)) := by
      rw [preimageChart]
      simp [ev]
    have hy : y ∉ (endpoint 1 ≫ toProj) ⁻¹ᵁ Proj.basicOpen grading (MvPolynomial.X (0 : Fin 2)) := by
      rw [preimageChart]
      simp [ev]
    change toProj (endpoint 0 x) ∈ Proj.basicOpen grading (MvPolynomial.X (0 : Fin 2)) at hx
    apply hy
    change toProj (endpoint 1 y) ∈ Proj.basicOpen grading (MvPolynomial.X (0 : Fin 2))
    rwa [← h]
  have hAvoidCenter (x : X.left) :
      blowdown.left (infW.left x) ∉ C[X,I].support := by
    intro hx
    change blowdown.left (infW.left x) ∈ (C[X,I].support : Set XP1.left) at hx
    rw [← Scheme.IdealSheafData.range_subschemeι] at hx
    obtain ⟨z, hz⟩ := hx
    have centerToLine : C[X,I].subschemeι ≫ (snd X Pline).left =
        g.centerIso.hom ≫ I.subschemeι ≫ X.hom ≫ endpoint 0 := by
      rw [← g.centerIso_over, Category.assoc, Category.assoc, sliceSnd]
    have hz' : (C[X,I].subschemeι ≫ (snd X Pline).left) z =
        (infW.left ≫ toLine) x := by
      simpa only [toLine, Scheme.Hom.comp_apply] using
        congrArg (fun y : XP1.left => (snd X Pline).left y) hz
    rw [centerToLine, infinityToLine] at hz'
    exact endpointsApart _ _ (by simpa only [endpoint, Scheme.Hom.comp_apply] using hz')
  have hFromLine : ∃ L : LineBundleClass P.left,
      LineBundleClass.pullback toLine L =
        LineBundleClass.mk infinityCartier.toInvertibleSheaf.dual := by
    -- The blowup is an isomorphism over the open complement of its center.
    let U : XP1.left.Opens := C[X,I].support.compl
    let V : W.left.Opens := blowdown.left ⁻¹ᵁ U
    have hsU : Set.range (slice 1).left ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      change (slice 1).left x ∉ C[X,I].support
      rw [← infinityOverBase, Scheme.Hom.comp_apply]
      exact hAvoidCenter x
    have hiV : Set.range infW.left ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact hAvoidCenter x
    let iOpen := IsOpenImmersion.lift V.ι infW.left hiV
    let sOpen := IsOpenImmersion.lift U.ι (slice 1).left hsU
    have : IsIso (blowdown.left ∣_ U) :=
      Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support C[X,I]
    have hiOpen : iOpen ≫ V.ι = infW.left := IsOpenImmersion.lift_fac _ _ _
    have hsOpen : sOpen ≫ U.ι = (slice 1).left := IsOpenImmersion.lift_fac _ _ _
    have openSquare : IsPullback iOpen (𝟙 X.left) (blowdown.left ∣_ U) sOpen := by
      apply IsPullback.of_vert_isIso
      constructor
      rw [Category.id_comp, ← cancel_mono U.ι, Category.assoc, morphismRestrict_ι,
        ← Category.assoc]
      change (iOpen ≫ V.ι) ≫ blowdown.left = sOpen ≫ U.ι
      rw [hiOpen, hsOpen]
      exact infinityOverBase
    have blowupSquare :
        IsPullback infW.left (𝟙 X.left) blowdown.left (slice 1).left := by
      have pasted := openSquare.paste_horiz (isPullback_morphismRestrict blowdown.left U).flip
      change IsPullback (iOpen ≫ V.ι) (𝟙 X.left) blowdown.left (sOpen ≫ U.ι) at pasted
      rwa [hiOpen, hsOpen] at pasted
    have endpointOver : endpoint 1 ≫ P.hom = 𝟙 S := Over.w (scalingActionEndpoint (1 : Fin 2))
    have productSquare : IsPullback (snd X Pline).left (fst X Pline).left P.hom X.hom :=
      (IsPullback.of_hasPullback X.hom P.hom).flip
    have sliceSquare : IsPullback (slice 1).left X.hom (snd X Pline).left (endpoint 1) := by
      refine IsPullback.of_right ?_ (sliceSnd 1) productSquare.flip
      rw [sliceFst, endpointOver]
      exact IsPullback.id_horiz X.hom
    have square : IsPullback infW.left X.hom toLine (endpoint 1) := by
      simpa only [Category.id_comp] using blowupSquare.paste_vert sliceSquare
    have : IsSeparated P.hom :=
      inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
    have : IsClosedImmersion (endpoint 1) :=
      Scheme.Hom.isClosedImmersion_of_comp_eq_id _ endpointOver
    have hKer : (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker =
        (endpoint 1).ker.comap toLine := by
      rw [← hInfLeftEq]
      exact Scheme.IdealSheafData.ker_eq_comap_of_isPullback (endpoint 1) square
    have : SmoothOfRelativeDimension 1 P.hom := projective_space_smooth_relative_dimension 1
    have : SmoothOfRelativeDimension 1 ((⊤ : P.left.Opens).ι ≫ P.hom) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) ((⊤ : P.left.Opens).ι ≫ P.hom))
    have hPoint : (endpoint 1).ker.IsEffectiveCartier :=
      Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id _ endpointOver ⊤ (Set.subset_univ _)
    have hPullback : ((endpoint 1).ker.comap toLine).IsEffectiveCartier := hKer ▸ infinityCartier
    refine ⟨LineBundleClass.mk hPoint.toInvertibleSheaf.dual, ?_⟩
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      hPoint.pullback_mk_toInvertibleSheaf hPullback,
      LineBundleClass.mk_toInvertibleSheaf_congr hPullback infinityCartier hKer.symm]
  obtain ⟨L, hL⟩ := hFromLine
  -- Both components map to the projective line through a point over the base field.
  have endpointPicard (j : Fin 2) : LineBundleClass.pullback (endpoint j) L = 1 :=
    @Subsingleton.elim (LineBundleClass S) inferInstance _ _
  have hInfDegInf (x) : degInf (iXPush x) = 0 := by
    dsimp only [degInf, iXPush]
    rw [project infW]
    apply zeroDegree (A := X)
    change LineBundleClass.mk
      ((InvertibleSheaf.pullback infW.left).obj
        infinityCartier.toInvertibleSheaf.dual) = 1
    rw [← LineBundleClass.pullback_mk, ← hL, LineBundleClass.pullback_comp,
      infinityToLine, ← LineBundleClass.pullback_comp, endpointPicard, LineBundleClass.pullback_one]
  have hInfDegExc (x) : degExc (iXPush x) = 0 := by
    dsimp only [degExc, iXPush]
    rw [project infW]
    apply zeroDegree (A := X)
    have hTop : C[X,I].exceptionalDivisor.comap infW.left = ⊤ := by
      rw [Scheme.IdealSheafData.exceptionalDivisor, ← Scheme.IdealSheafData.comap_comp,
        Scheme.IdealSheafData.comap_eq_top_iff]
      apply top_unique
      intro x _
      exact hAvoidCenter x
    have hCartier : (C[X,I].exceptionalDivisor.comap infW.left).IsEffectiveCartier :=
      hTop.symm ▸ Scheme.IdealSheafData.isEffectiveCartier_top X.left
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      g.deformationCartier.pullback_mk_toInvertibleSheaf hCartier,
      LineBundleClass.mk_toInvertibleSheaf_congr hCartier
        (Scheme.IdealSheafData.isEffectiveCartier_top X.left) hTop,
      LineBundleClass.mk_toInvertibleSheaf_top, inv_one]
  have hSpecialDegInf (x) : degInf (iXtPush x) = 0 := by
    dsimp only [degInf, iXtPush]
    rw [project spW]
    apply zeroDegree (A := Xt)
    change LineBundleClass.mk
      ((InvertibleSheaf.pullback spW.left).obj infinityCartier.toInvertibleSheaf.dual) = 1
    rw [← LineBundleClass.pullback_mk, ← hL, LineBundleClass.pullback_comp,
      specialToLine, ← LineBundleClass.pullback_comp, endpointPicard, LineBundleClass.pullback_one]
  have hSpecialDegExc (x) : degExc (iXtPush x) = excDegree x := by
    dsimp only [degExc, iXtPush, excDegree]
    rw [project spW]
    apply sameDegree (A := Xt)
    have hSpExc : C[X,I].exceptionalDivisor.comap spW.left = I.exceptionalDivisor := by
      rw [hSpLeftEq]; exact g.special_exceptional
    have hCartier : (C[X,I].exceptionalDivisor.comap spW.left).IsEffectiveCartier :=
      hSpExc.symm ▸ g.ordinaryCartier
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk,
      LineBundleClass.pullback_inv, g.deformationCartier.pullback_mk_toInvertibleSheaf hCartier,
      LineBundleClass.mk_toInvertibleSheaf_congr hCartier g.ordinaryCartier hSpExc]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · change (push (iXPush x), ![degInf (iXPush x), -degExc (iXPush x), 0]) = (x, 0)
    rw [hInfPush, hInfDegInf, hInfDegExc, neg_zero]
    congr 1
    funext j
    fin_cases j <;> rfl
  · change (push (iXtPush x), ![degInf (iXtPush x), -degExc (iXtPush x), 0]) =
      (phiPush x, ![0, -excDegree x, 0])
    rw [hSpecialPush, hSpecialDegInf, hSpecialDegExc]

end HodgeAtoms
