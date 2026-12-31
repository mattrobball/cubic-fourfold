module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I
set_option quotPrecheck false in
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
set_option quotPrecheck false in
local notation "Cen[" X "," I "]" => masterBlowupCentre X I
set_option quotPrecheck false in
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)

/-- The parametrized vertical fibre over a point outside the centre lifts equivariantly.
The blowdown is the original fibre and the two indicated endpoints are preserved. -/
@[blueprint "master_special_vertical_fibre"]
theorem masterSpecialVerticalFibre
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Ttor) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ModObj (Grp.X Ttor) Pline :=
      projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (x' : ComplexPoint Bl[X,I]),
      (Point.continuousMap φ[X,I] x').underlying ∉ Set.range I.subschemeι →
      let a : ComplexPoint Pline := scalingActionEndpoint (B := Base) (0 : Fin 2)
      let a' : ComplexPoint Pline := scalingActionEndpoint (B := Base) (1 : Fin 2)
      ∃ f : Pline ⟶ W[X,I],
        f ≫ masterBlowupBlowdown X I =
          CartesianMonoidalCategory.lift (toUnit Pline ≫ (x' ≫ φ[X,I])) (𝟙 Pline) ∧
        (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
        (∀ (t : ℂˣ) (c : ComplexPoint Pline),
          Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
        Point.continuousMap f a = Point.continuousMap g.special x' ∧
        Point.continuousMap f a' =
          Point.continuousMap g.infinityComponent (Point.continuousMap φ[X,I] x') := by
  letI : ModObj (Grp.X Ttor) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ModObj (Grp.X Ttor) Pline :=
    projectiveLineChartAction (k := ℂ) (index := Fin 1)
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ModObj (Grp.X Ttor) (X ⊗ Pline) :=
    projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  haveI : IsModHom (Grp.X Ttor) (masterBlowupBlowdown X I) := g.blowdown_equivariant
  intro x' hx
  have hx' : Point.underlying (x' ≫ φ[X,I]) ∉ Set.range I.subschemeι := hx
  -- A complex point's underlying scheme point is its value at the closed point.
  have hund : ∀ {Y : Over Base} (z : ComplexPoint Y),
      z.underlying = z.left (IsLocalRing.closedPoint ℂ) := by
    intro Y z
    exact SpecToEquivOfLocalRing_apply_fst Y.left (CommRingCat.of ℂ) z.left
  -- `Spec ℂ` has one point, so every point of `W` (the unit) agrees there.
  have hspec : ∀ p q : Base, p = q := fun p q => Subsingleton.elim p q
  -- Maps into the monoidal unit are unique.
  have hunit_eq : ∀ {A : Over Base} (u : A ⟶ 𝟙_ (Over Base)), u = toUnit A :=
    fun u => SemiCartesianMonoidalCategory.toUnit_unique u (toUnit _)
  -- The first projection of a centre point lies in the centre of `X`.
  have hcentre_fst : ∀ w : (masterBlowupCentre X I).subscheme,
      (fst X Pline).left ((masterBlowupCentre X I).subschemeι w) ∈
        Set.range I.subschemeι := by
    intro w
    refine ⟨(masterBlowupCentreSubschemeIso X I).inv w, ?_⟩
    have h1 := masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X I
    have h2 := congrArg (fun h => h ((masterBlowupCentreSubschemeIso X I).inv w)) h1
    simp only [Scheme.Hom.comp_apply] at h2
    rw [← h2]
    have hw : (masterBlowupCentreSubschemeIso X I).hom
        ((masterBlowupCentreSubschemeIso X I).inv w) = w := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    rw [hw]
  -- A map into `X × ℙ¹` whose first projection always misses the centre of `X`
  -- pulls the centre ideal back to the unit ideal, hence invertibly.
  have hinv_of : ∀ {Y : Scheme} (h : Y ⟶ (X ⊗ Pline).left),
      (∀ y, (fst X Pline).left (h y) ∉ Set.range I.subschemeι) →
      ((masterBlowupCentre X I).comap h).IsInvertible := by
    intro Y h hh
    have htop : (masterBlowupCentre X I).comap h = ⊤ := by
      rw [← Scheme.IdealSheafData.support_eq_bot_iff,
        Scheme.IdealSheafData.support_comap]
      ext y
      constructor
      · intro hy
        exfalso
        apply hh y
        have hmem : h y ∈ Set.range (masterBlowupCentre X I).subschemeι := by
          rw [Scheme.IdealSheafData.range_subschemeι]
          exact hy
        obtain ⟨w, hw⟩ := hmem
        rw [← hw]
        exact hcentre_fst w
      · intro hy
        simp at hy
    rw [htop]
    exact Scheme.IdealSheafData.isInvertible_top
  -- The fibre `{x} × ℙ¹` over the point `x` under `x'`.
  set fibre : Pline ⟶ X ⊗ Pline :=
    CartesianMonoidalCategory.lift (toUnit Pline ≫ (x' ≫ φ[X,I])) (𝟙 Pline) with hfibre_def
  have hfibre_fst : fibre ≫ fst X Pline = toUnit Pline ≫ (x' ≫ φ[X,I]) := by
    rw [hfibre_def]
    exact CartesianMonoidalCategory.lift_fst _ _
  have hfibre_snd : fibre ≫ snd X Pline = 𝟙 Pline := by
    rw [hfibre_def]
    exact CartesianMonoidalCategory.lift_snd _ _
  have hfibre_fst_apply : ∀ p : (Over.mk (ProjectiveSpace.toBase (Fin 2) Base)).left,
      (fst X Pline).left (fibre.left p) = Point.underlying (x' ≫ φ[X,I]) := by
    intro p
    have e : (fst X Pline).left (fibre.left p) =
        (x' ≫ φ[X,I]).left ((toUnit Pline).left p) := by
      change ((fibre ≫ fst X Pline).left) p = _
      rw [hfibre_fst]
      rfl
    rw [e, hund, hspec ((toUnit Pline).left p) (IsLocalRing.closedPoint ℂ)]
  -- The fibre misses the centre, so it lifts to the master blowup.
  have hinv_fibre : ((masterBlowupCentre X I).comap fibre.left).IsInvertible := by
    apply hinv_of
    intro p
    rw [hfibre_fst_apply]
    exact hx'
  obtain ⟨l, hl⟩ := Scheme.IdealSheafData.blowUp.exists_lift (masterBlowupCentre X I)
    fibre.left hinv_fibre
  set liftOver : Pline ⟶ Over.mk ((masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom) :=
    Over.homMk l (by
      show l ≫ (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom =
        (Over.mk (ProjectiveSpace.toBase (Fin 2) Base)).hom
      rw [← Category.assoc, hl]
      exact Over.w fibre) with hliftOver_def
  set f : Pline ⟶ W[X,I] := liftOver ≫ (masterBlowupIso X I).inv with hf_def
  have hf_bd : f ≫ masterBlowupBlowdown X I = fibre := by
    have hiso : (masterBlowupIso X I).inv ≫ masterBlowupBlowdown X I =
        (Over.homMk (masterBlowupCentre X I).blowUpπ rfl :
          Over.mk ((masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom) ⟶ X ⊗ Pline) := by
      conv_lhs => rw [← masterBlowupIso_hom_comp_blowdown]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have e : f ≫ masterBlowupBlowdown X I = liftOver ≫
        (Over.homMk (masterBlowupCentre X I).blowUpπ rfl :
          Over.mk ((masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom) ⟶ X ⊗ Pline) := by
      rw [hf_def, Category.assoc, hiso]
    rw [e]
    apply Over.OverMorphism.ext
    simp only [hliftOver_def, Over.comp_left, Over.homMk_left]
    exact hl
  -- Two maps into `W` with the same blowdown composite are equal, by uniqueness
  -- of blowup lifts.
  have hunique : ∀ (p q : 𝟙_ (Over Base) ⟶ W[X,I]) (F : 𝟙_ (Over Base) ⟶ X ⊗ Pline),
      p ≫ masterBlowupBlowdown X I = F → q ≫ masterBlowupBlowdown X I = F →
      ((masterBlowupCentre X I).comap F.left).IsInvertible → p = q := by
    intro p q F hp hq hF
    have hp' : (p.left ≫ (eqToIso (masterBlowup_left X I)).hom) ≫
        (masterBlowupCentre X I).blowUpπ = F.left := by
      have h := congrArg (fun h => h.left) hp
      rw [Over.comp_left, masterBlowupBlowdown_left, ← Category.assoc] at h
      exact h
    have hq' : (q.left ≫ (eqToIso (masterBlowup_left X I)).hom) ≫
        (masterBlowupCentre X I).blowUpπ = F.left := by
      have h := congrArg (fun h => h.left) hq
      rw [Over.comp_left, masterBlowupBlowdown_left, ← Category.assoc] at h
      exact h
    apply Over.OverMorphism.ext
    have hpq := Scheme.IdealSheafData.blowUp.hom_ext (masterBlowupCentre X I) F.left hF
      _ _ hp' hq'
    have hcan := congrArg (· ≫ (eqToIso (masterBlowup_left X I)).inv) hpq
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hcan
    exact hcan
  -- Admissibility of the slices at the endpoints.
  have hinv_slice : ∀ i : Fin 2,
      ((masterBlowupCentre X I).comap
        (((x' ≫ φ[X,I]) ≫ slice[X, scalingActionEndpoint (B := Base) i]).left)).IsInvertible := by
    intro i
    apply hinv_of
    intro y
    have e : (fst X Pline).left
        (((x' ≫ φ[X,I]) ≫ slice[X, scalingActionEndpoint (B := Base) i]).left y) =
        (x' ≫ φ[X,I]).left y := by
      change ((((x' ≫ φ[X,I]) ≫ slice[X, scalingActionEndpoint (B := Base) i]) ≫
        fst X Pline).left) y = _
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    rw [e, hspec y (IsLocalRing.closedPoint ℂ), ← hund]
    exact hx'
  -- The endpoints of the fibre are the two slices.
  have hendpoint_fibre : ∀ i : Fin 2,
      scalingActionEndpoint (B := Base) i ≫ fibre =
        (x' ≫ φ[X,I]) ≫ slice[X, scalingActionEndpoint (B := Base) i] := by
    intro i
    rw [CartesianMonoidalCategory.hom_ext_iff]
    constructor
    · rw [Category.assoc, hfibre_fst, Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.comp_id,
        ← Category.assoc (scalingActionEndpoint (B := Base) i) (toUnit Pline)
          (x' ≫ φ[X,I]),
        hunit_eq (scalingActionEndpoint (B := Base) i ≫ toUnit Pline),
        toUnit_unit, Category.id_comp]
    · rw [Category.assoc, hfibre_snd, Category.comp_id, Category.assoc,
        CartesianMonoidalCategory.lift_snd,
        ← Category.assoc (x' ≫ φ[X,I]) (toUnit X)
          (scalingActionEndpoint (B := Base) i),
        hunit_eq ((x' ≫ φ[X,I]) ≫ toUnit X),
        show toUnit (Over.mk (𝟙 Base)) = 𝟙 (Over.mk (𝟙 Base)) from toUnit_unit,
        Category.id_comp]
  -- The fibre map is equivariant for the product action.
  have hfibre_mod : IsModHom (Grp.X Ttor) fibre := by
    refine ⟨?_⟩
    rw [projectiveLineScalingProductAction_smul,
      projectiveLineScalingProductMorphism_def,
      CartesianMonoidalCategory.hom_ext_iff]
    constructor
    · have hunit_fst : γ[Grp.X Ttor, Pline] ≫ toUnit Pline =
          toUnit (Grp.X Ttor ⊗ Pline) :=
        SemiCartesianMonoidalCategory.toUnit_unique _ _
      have hunit_snd : snd (Grp.X Ttor) Pline ≫ toUnit Pline =
          toUnit (Grp.X Ttor ⊗ Pline) :=
        SemiCartesianMonoidalCategory.toUnit_unique _ _
      calc (γ[Grp.X Ttor, Pline] ≫ fibre) ≫ fst X Pline
          = toUnit (Grp.X Ttor ⊗ Pline) ≫ (x' ≫ φ[X,I]) := by
            rw [Category.assoc, hfibre_fst,
              ← Category.assoc γ[Grp.X Ttor, Pline] (toUnit Pline) (x' ≫ φ[X,I]),
              hunit_fst]
        _ = ((Grp.X Ttor ◁ fibre) ≫ (CartesianMonoidalCategory.lift
              (snd (Grp.X Ttor) (X ⊗ Pline) ≫ fst X Pline)
              (CartesianMonoidalCategory.lift (fst (Grp.X Ttor) (X ⊗ Pline))
                (snd (Grp.X Ttor) (X ⊗ Pline) ≫ snd X Pline) ≫
                γ[Grp.X Ttor, Pline]))) ≫ fst X Pline := by
            conv_rhs =>
              rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
                CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, hfibre_fst,
                ← Category.assoc, hunit_snd]
    · have hwhisk : (Grp.X Ttor ◁ fibre) ≫ CartesianMonoidalCategory.lift
          (fst (Grp.X Ttor) (X ⊗ Pline))
          (snd (Grp.X Ttor) (X ⊗ Pline) ≫ snd X Pline) =
          𝟙 (Grp.X Ttor ⊗ Pline) := by
        rw [CartesianMonoidalCategory.hom_ext_iff]
        constructor
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.whiskerLeft_fst, Category.id_comp]
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, hfibre_snd,
            Category.comp_id, Category.id_comp]
      calc (γ[Grp.X Ttor, Pline] ≫ fibre) ≫ snd X Pline
          = γ[Grp.X Ttor, Pline] := by
            rw [Category.assoc, hfibre_snd, Category.comp_id]
        _ = ((Grp.X Ttor ◁ fibre) ≫ (CartesianMonoidalCategory.lift
              (snd (Grp.X Ttor) (X ⊗ Pline) ≫ fst X Pline)
              (CartesianMonoidalCategory.lift (fst (Grp.X Ttor) (X ⊗ Pline))
                (snd (Grp.X Ttor) (X ⊗ Pline) ≫ snd X Pline) ≫
                γ[Grp.X Ttor, Pline]))) ≫ snd X Pline := by
            rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
              hwhisk, Category.id_comp]
  haveI : IsModHom (Grp.X Ttor) fibre := hfibre_mod
  -- Equivariance of the fibre and the blowdown in `lift` form, avoiding the
  -- scalar-action instance on points.
  have hfibre_lift : ∀ (t₀ : 𝟙_ (Over Base) ⟶ Grp.X Ttor) (c : 𝟙_ (Over Base) ⟶ Pline),
      (CartesianMonoidalCategory.lift t₀ c ≫ γ[Grp.X Ttor, Pline]) ≫ fibre =
        CartesianMonoidalCategory.lift t₀ (c ≫ fibre) ≫ γ[Grp.X Ttor, X ⊗ Pline] := by
    intro t₀ c
    exact IsModHom.map_smul fibre t₀ c
  have hbd_lift : ∀ (t₀ : 𝟙_ (Over Base) ⟶ Grp.X Ttor) (y : 𝟙_ (Over Base) ⟶ W[X,I]),
      (CartesianMonoidalCategory.lift t₀ y ≫ γ[Grp.X Ttor, W[X,I]]) ≫
          masterBlowupBlowdown X I =
        CartesianMonoidalCategory.lift t₀ (y ≫ masterBlowupBlowdown X I) ≫
          γ[Grp.X Ttor, X ⊗ Pline] := by
    intro t₀ y
    exact IsModHom.map_smul (masterBlowupBlowdown X I) t₀ y
  -- Hence the lift is equivariant on complex points, by uniqueness.
  have hf_equiv : ∀ (t : ℂˣ) (c : ComplexPoint Pline),
      Point.continuousMap f (t • c) = t • Point.continuousMap f c := by
    intro t c
    change (CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t) c ≫
        γ[Grp.X Ttor, Pline]) ≫ f =
      CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t) (c ≫ f) ≫
        γ[Grp.X Ttor, W[X,I]]
    apply hunique _ _ (CartesianMonoidalCategory.lift
      (ClosedPointAction.pointsEquiv.symm t) (c ≫ fibre) ≫ γ[Grp.X Ttor, X ⊗ Pline])
    · rw [Category.assoc, hf_bd]
      exact hfibre_lift _ c
    · rw [hbd_lift, Category.assoc, hf_bd]
    · apply hinv_of
      intro y
      rw [← hfibre_lift (ClosedPointAction.pointsEquiv.symm t) c]
      change (fst X Pline).left (fibre.left
        ((CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t) c ≫
          γ[Grp.X Ttor, Pline]).left y)) ∉ _
      rw [hfibre_fst_apply]
      exact hx'
  -- The two endpoints of `ℙ¹` are fixed complex points.
  have hfixed : ∀ (i : Fin 2) (t : ℂˣ),
      CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t)
          (scalingActionEndpoint (B := Base) i) ≫
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul =
        scalingActionEndpoint (B := Base) i := by
    intro i t
    rw [projectiveLineChartAction_smul]
    have h1 : CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t)
          (𝟙 (𝟙_ (Over Base))) ≫ (Grp.X Ttor ◁ scalingActionEndpoint (B := Base) i) =
        CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t)
          (scalingActionEndpoint (B := Base) i) := by
      rw [CartesianMonoidalCategory.lift_whiskerLeft]
      simp
    calc CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t)
          (scalingActionEndpoint (B := Base) i) ≫
          projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)
        = CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t)
            (𝟙 (𝟙_ (Over Base))) ≫
            ((Grp.X Ttor ◁ scalingActionEndpoint (B := Base) i) ≫
              projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)) := by
          rw [← h1, Category.assoc]
      _ = CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t)
            (𝟙 (𝟙_ (Over Base))) ≫
            (snd (Grp.X Ttor) (𝟙_ (Over Base)) ≫
              scalingActionEndpoint (B := Base) i) := by
          rw [scalingActionEndpoint_fixed]
      _ = scalingActionEndpoint (B := Base) i := by
          rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  -- The endpoints of the lift are the special and infinity points.
  have hspecial_end : Point.continuousMap f
        (scalingActionEndpoint (B := Base) (0 : Fin 2) : ComplexPoint Pline) =
      Point.continuousMap g.special x' := by
    change scalingActionEndpoint (B := Base) (0 : Fin 2) ≫ f = x' ≫ g.special
    apply hunique _ _ ((x' ≫ φ[X,I]) ≫
      slice[X, scalingActionEndpoint (B := Base) (0 : Fin 2)])
    · rw [Category.assoc, hf_bd]
      exact hendpoint_fibre 0
    · rw [Category.assoc, g.special_over, ← Category.assoc]
    · exact hinv_slice 0
  have hinfinity_end : Point.continuousMap f
        (scalingActionEndpoint (B := Base) (1 : Fin 2) : ComplexPoint Pline) =
      Point.continuousMap g.infinityComponent (Point.continuousMap φ[X,I] x') := by
    change scalingActionEndpoint (B := Base) (1 : Fin 2) ≫ f =
      (x' ≫ φ[X,I]) ≫ g.infinityComponent
    apply hunique _ _ ((x' ≫ φ[X,I]) ≫
      slice[X, scalingActionEndpoint (B := Base) (1 : Fin 2)])
    · rw [Category.assoc, hf_bd]
      exact hendpoint_fibre 1
    · rw [Category.assoc, g.infinity_over]
    · exact hinv_slice 1
  exact ⟨f, hf_bd, hfixed 0, hfixed 1, hf_equiv, hspecial_end, hinfinity_end⟩

/-- A special-component complex point lying over a point of `X` outside the
centre is joined to the corresponding infinity-component point by one
equivariant projective-line fibre step: the fibre `{x} × ℙ¹` misses the
blowup centre, so it lifts to `W`; the lift is equivariant by uniqueness of
blowup lifts, and its two endpoints are the special point and the infinity
point by the same uniqueness. -/
@[blueprint "master_special_fibre_step"]
theorem masterSpecialFibreStep
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Ttor) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ModObj (Grp.X Ttor) Pline :=
      projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (x' : ComplexPoint Bl[X,I]),
      (Point.continuousMap φ[X,I] x').underlying ∉ Set.range I.subschemeι →
      ∃ (f : Pline ⟶ W[X,I]) (a a' : ComplexPoint Pline),
        (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
        (∀ (t : ℂˣ) (c : ComplexPoint Pline),
          Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
        Point.continuousMap f a = Point.continuousMap g.special x' ∧
        Point.continuousMap f a' =
          Point.continuousMap g.infinityComponent (Point.continuousMap φ[X,I] x') := by
  intro x' hx
  obtain ⟨f, -, h⟩ := masterSpecialVerticalFibre X I g x' hx
  exact ⟨f, scalingActionEndpoint (B := Base) (0 : Fin 2),
    scalingActionEndpoint (B := Base) (1 : Fin 2), h⟩

end HodgeAtoms
