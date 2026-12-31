module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.«def».iritani.master_fixed_components_disjoint
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_complex_point_in_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_sigma_pullback_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open one_cycle_group
open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

/-- The component at infinity and the centre component of the master blowup have no common point:
the ideal of the first pulls back to the unit ideal on the second. -/
theorem masterInfinity_comap_center
    (X : Over S) [IsProper X.hom] (I : X.left.IdealSheafData)
    [IsProper (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)]
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker.comap
      (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)) = ⊤ := by
  have hw : eqToHom (masterBlowup_left X I) ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline).hom = (W[X,I]).hom := by
    rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
  let f := g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)
  let c := g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)
  have hf : f ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline).hom = X.hom := by
    rw [Category.assoc, hw]
    exact Over.w g.infinityComponent
  have hc : c ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline).hom = I.subschemeι ≫ X.hom := by
    rw [Category.assoc, hw]
    exact Over.w g.centerComponent
  have hfp : IsProper f := by
    have : IsProper (f ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline).hom) := hf ▸ inferInstance
    exact IsProper.of_comp f (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)
  have hct : LocallyOfFiniteType c := by
    have : LocallyOfFiniteType (c ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline).hom) := by
      rw [hc]
      infer_instance
    exact locallyOfFiniteType_of_comp c (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)
  have hP : IsEmpty (pullback f c : Scheme) := by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨p⟩ := hne
    let PO : Over S := Over.mk (pullback.fst f c ≫ X.hom)
    have : LocallyOfFiniteType PO.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.fst f c ≫ X.hom))
    obtain ⟨s, -⟩ := finiteTypeComplexPointInComponent PO p
    let a : PO ⟶ X := Over.homMk (pullback.fst f c) rfl
    let b : PO ⟶ Z[X,I] := Over.homMk (pullback.snd f c) (by
      change pullback.snd f c ≫ I.subschemeι ≫ X.hom = pullback.fst f c ≫ X.hom
      rw [← hc, ← hf]
      exact (pullback.condition_assoc _).symm)
    refine masterInfinity_ne_center g (s ≫ a) (s ≫ b) ?_
    rw [Category.assoc, Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    apply (cancel_mono (eqToHom (masterBlowup_left X I))).mp
    change (pullback.fst f c ≫ g.infinityComponent.left) ≫ _ =
      (pullback.snd f c ≫ g.centerComponent.left) ≫ _
    rw [Category.assoc, Category.assoc]
    exact pullback.condition
  change f.ker.comap c = ⊤
  rw [Scheme.IdealSheafData.comap_eq_top_iff]
  apply top_unique
  intro x _ hx
  have hx' : c x ∈ closure (Set.range f) := by
    have h := Scheme.Hom.support_ker f
    have hx2 : c x ∈ (f.ker.support : Set _) := hx
    rwa [h] at hx2
  rw [f.isClosedMap.isClosed_range.closure_eq] at hx'
  obtain ⟨y, hy⟩ := hx'
  obtain ⟨p, -⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
  exact hP.false p

/-- The exceptional divisor of the master blowup is trivial on the centre component. -/
theorem masterExceptional_center_trivial
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    LineBundleClass.pullback (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I))
      (LineBundleClass.mk g.deformationCartier.toInvertibleSheaf) = 1 := by
  let σ : Z[X,I] ⟶ Over.mk ((C[X,I]).exceptionalDivisor.subschemeι ≫ (C[X,I]).blowUpπ ≫
      (X ⊗ Pline).hom) := Over.homMk g.zeroSection (by
    change g.zeroSection ≫ (C[X,I]).exceptionalDivisor.subschemeι ≫ (C[X,I]).blowUpπ ≫
        (X ⊗ Pline).hom = (Z[X,I]).hom
    rw [← Category.assoc, ← Category.assoc, ← g.center_eq]
    change (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫
        (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom = (Z[X,I]).hom
    have hw : eqToHom (masterBlowup_left X I) ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom =
        (W[X,I]).hom := by
      rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
    rw [Category.assoc, hw]
    exact g.centerComponent.w)
  have hσ : σ ≫ masterBlowupExceptionalι X I = g.centerComponent := by
    apply Over.OverMorphism.ext
    change g.zeroSection ≫ (masterBlowupExceptionalι X I).left = g.centerComponent.left
    rw [masterBlowupExceptionalι_left X I, ← Category.assoc, ← g.center_eq]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have ht := exceptionalSigmaPullbackTrivial g σ hσ
  rw [g.center_eq, ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk,
    LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_one_iff.mpr ht

/-- The curve coordinates of the centre component of the degeneration: a class `z` pushed in from
the centre `Z` has coordinate `(i_* z, 0, 0, 0)`. -/
theorem masterCentreComponentCoordinates
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let XP1 : Over S := X ⊗ Pline
    let hpr1 : IsProper (fst X Pline).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline)]
      infer_instance
    let _ : IsProper C[X,I].blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let W : Over S := Over.mk (C[X,I].blowUpπ ≫ XP1.hom)
    let hW : IsProper W.hom := inferInstanceAs (IsProper (C[X,I].blowUpπ ≫ XP1.hom))
    let Zo : Over S := Over.mk (I.subschemeι ≫ X.hom)
    let hZo : IsProper Zo.hom := inferInstanceAs (IsProper (I.subschemeι ≫ X.hom))
    let ceW : Zo ⟶ W :=
      Over.homMk (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)) (by
        change (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫
          C[X,I].blowUpπ ≫ XP1.hom = Zo.hom
        rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
          ← masterBlowup_hom]
        exact Over.w g.centerComponent)
    let hiZ : IsProper ceW.left := by
      let : IsProper (ceW.left ≫ W.hom) := by
        rw [show ceW.left ≫ W.hom = Zo.hom from Over.w ceW]
        infer_instance
      exact IsProper.of_comp ceW.left W.hom
    let inclPush := properNumericalCurvePushforward I.subschemeι
      (rfl : I.subschemeι ≫ X.hom = Zo.hom)
    let iZPush := properNumericalCurvePushforward ceW.left (Over.w ceW)
    let lat := equivariantCurveLattice ℂ X I r hr hcodim
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
    let coord := lat.1.2.1
    ∀ z, coord (iZPush z) = (inclPush z, 0) := by
  intro XP1 hpr1 hXP1 hphiHat W hW Zo hZo ceW hiZ inclPush iZPush lat coord
  let push :=
    (properNumericalCurvePushforward (fst X Pline).left (Over.w (fst X Pline))).comp
      (properNumericalCurvePushforward C[X,I].blowUpπ
        (rfl : C[X,I].blowUpπ ≫ XP1.hom = W.hom))
  let degInf := degreeOnNumericalQuotient W.hom
    (degenerationInfinityDivisorEffectiveCartier X I _ g).toInvertibleSheaf.dual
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
  let incl : Zo ⟶ X := Over.homMk I.subschemeι rfl
  have : IsProper blowdown.left := hphiHat
  have : IsProper incl.left := inferInstanceAs (IsProper I.subschemeι)
  have hCeBd : ceW ≫ blowdown = g.centerComponent ≫ masterBlowupBlowdown X I := by
    apply Over.OverMorphism.ext
    change (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫ C[X,I].blowUpπ =
      g.centerComponent.left ≫ (masterBlowupBlowdown X I).left
    rw [masterBlowupBlowdown_left, Category.assoc]
  have centreOver : ceW.left ≫ blowdown.left ≫ (fst X Pline).left = incl.left := by
    have hc : g.centerComponent ≫ masterBlowupBlowdown X I =
        incl ≫ CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :=
      Over.OverMorphism.ext g.center_over
    have h : ceW ≫ blowdown ≫ fst X Pline = incl := by
      rw [← Category.assoc, hCeBd, hc, Category.assoc, lift_fst, Category.comp_id]
    exact congrArg (fun f : Zo ⟶ X => f.left) h
  have hPush (z) : push (iZPush z) = inclPush z := by
    apply separate
    intro L
    change degreeOnNumericalQuotient X.hom L
      (properNumericalCurvePushforward (fst X Pline).left (Over.w (fst X Pline))
        (properNumericalCurvePushforward blowdown.left (Over.w blowdown)
          (properNumericalCurvePushforward ceW.left (Over.w ceW) z))) =
      degreeOnNumericalQuotient X.hom L
        (properNumericalCurvePushforward incl.left (Over.w incl) z)
    rw [project (fst X Pline), project blowdown, project ceW, project incl]
    apply sameDegree
    simp only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, centreOver]
  have hInf (z) : degInf (iZPush z) = 0 := by
    dsimp only [degInf, iZPush]
    rw [project ceW]
    apply zeroDegree (A := Zo)
    have hTop : (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker.comap
        ceW.left = ⊤ := masterInfinity_comap_center X I g
    have hCartier := hTop.symm ▸ Scheme.IdealSheafData.isEffectiveCartier_top Zo.left
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      (degenerationInfinityDivisorEffectiveCartier X I _ g).pullback_mk_toInvertibleSheaf hCartier,
      LineBundleClass.mk_toInvertibleSheaf_congr hCartier
        (Scheme.IdealSheafData.isEffectiveCartier_top Zo.left) hTop,
      LineBundleClass.mk_toInvertibleSheaf_top, inv_one]
  have hExc (z) : degExc (iZPush z) = 0 := by
    dsimp only [degExc, iZPush]
    rw [project ceW]
    apply zeroDegree (A := Zo)
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv]
    exact inv_eq_one.mpr (masterExceptional_center_trivial X I g)
  intro z
  change (push (iZPush z), ![degInf (iZPush z), -degExc (iZPush z), 0]) = (inclPush z, 0)
  rw [hPush, hInf, hExc, neg_zero]
  congr 1
  funext j
  fin_cases j <;> rfl

end HodgeAtoms
