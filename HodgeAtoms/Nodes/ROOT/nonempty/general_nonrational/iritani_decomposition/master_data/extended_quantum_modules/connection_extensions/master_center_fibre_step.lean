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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_center_family_lift
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.InvertibleSheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I
set_option quotPrecheck false in
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- The parametrized vertical fibre over a centre point lifts equivariantly.
The blowdown is the original fibre and the two indicated endpoints are preserved. -/
@[blueprint "master_center_vertical_fibre"]
theorem masterCenterVerticalFibre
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
    ∀ (z : ComplexPoint Z[X,I]),
      let a : ComplexPoint Pline := scalingActionEndpoint (B := Base) (0 : Fin 2)
      let a' : ComplexPoint Pline := scalingActionEndpoint (B := Base) (1 : Fin 2)
      ∃ f : Pline ⟶ W[X,I],
        f ≫ masterBlowupBlowdown X I =
          CartesianMonoidalCategory.lift (toUnit Pline ≫ (z ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X))) (𝟙 Pline) ∧
        (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
        (∀ (t : ℂˣ) (c : ComplexPoint Pline),
          Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
        Point.continuousMap f a = Point.continuousMap g.centerComponent z ∧
        Point.continuousMap f a' =
          Point.continuousMap g.infinityComponent
            (Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) z) := by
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
  intro z
  -- The inclusion `Z × ℙ¹ → X × ℙ¹` lifts equivariantly to `W`, and the lift
  -- takes the zero slice to the centre component.
  obtain ⟨liftZP, hliftOver, hliftMod, hliftZero, -, -⟩ :=
    exceptionalCenterFamilyLift g
  letI : ModObj (Grp.X Ttor) (Z[X,I] ⊗ Pline) :=
    projectiveLineScalingProductAction Z[X,I]
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  haveI : IsModHom (Grp.X Ttor) liftZP := hliftMod
  -- The fibre over `z`, as a map into `Z × ℙ¹`.
  let τ : Pline ⟶ Z[X,I] ⊗ Pline :=
    CartesianMonoidalCategory.lift (toUnit Pline ≫ z) (𝟙 Pline)
  have hτfst : τ ≫ fst Z[X,I] Pline = toUnit Pline ≫ z :=
    CartesianMonoidalCategory.lift_fst _ _
  have hτsnd : τ ≫ snd Z[X,I] Pline = 𝟙 Pline :=
    CartesianMonoidalCategory.lift_snd _ _
  let f : Pline ⟶ W[X,I] := τ ≫ liftZP
  -- `τ` is equivariant for the scaling action on `Pline` and the product
  -- action (trivial on `Z`, scaling on `Pline`) on `Z × Pline`.
  have hτfstL : τ.left ≫ (fst Z[X,I] Pline).left =
      (toUnit Pline).left ≫ z.left := by
    have h := congrArg CommaMorphism.left hτfst
    simpa using h
  have hτsndL : τ.left ≫ (snd Z[X,I] Pline).left = 𝟙 (Pline).left := by
    have h := congrArg CommaMorphism.left hτsnd
    simpa using h
  have hτmod : IsModHom (Grp.X Ttor) τ := by
    refine ⟨?_⟩
    change projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) ≫ τ =
      (Grp.X Ttor ◁ τ) ≫ projectiveLineScalingProductMorphism Z[X,I]
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    rw [projectiveLineScalingProductMorphism_def]
    apply CartesianMonoidalCategory.hom_ext <;> simp [hτfst, hτsnd]
    have h1 : (Grp.X Ttor ◁ τ) ≫
          lift (fst (Grp.X Ttor) (Z[X,I] ⊗ Pline))
            (snd (Grp.X Ttor) (Z[X,I] ⊗ Pline) ≫ snd Z[X,I] Pline) =
        𝟙 (Grp.X Ttor ⊗ Pline) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [whiskerLeft_fst, whiskerLeft_snd, hτsnd]
    rw [← Category.assoc, h1, Category.id_comp]
    rfl
  haveI : IsModHom (Grp.X Ttor) τ := hτmod
  haveI : IsModHom (Grp.X Ttor) f :=
    inferInstanceAs (IsModHom (Grp.X Ttor) (τ ≫ liftZP))
  -- At `0`, the fibre map lands on the centre component.
  have hz0 : (scalingActionEndpoint (B := Base) (0 : Fin 2) : ComplexPoint Pline) ≫ f =
      z ≫ g.centerComponent := by
    have hτ0 : (scalingActionEndpoint (B := Base) (0 : Fin 2)) ≫ τ =
        z ≫ CartesianMonoidalCategory.lift (𝟙 Z[X,I])
          (toUnit Z[X,I] ≫ scalingActionEndpoint (B := Base) (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, hτfst, CartesianMonoidalCategory.lift_fst,
          Category.comp_id]
        rw [← Category.assoc,
          show (scalingActionEndpoint (B := Base) (0 : Fin 2)) ≫ toUnit Pline =
            𝟙 (𝟙_ (Over Base)) from Subsingleton.elim _ _,
          Category.id_comp]
      · simp only [Category.assoc, hτsnd, CartesianMonoidalCategory.lift_snd,
          Category.comp_id]
        rw [← Category.assoc,
          show z ≫ toUnit Z[X,I] = 𝟙 (𝟙_ (Over Base)) from
            Subsingleton.elim _ _,
          Category.id_comp]
    calc (scalingActionEndpoint (B := Base) (0 : Fin 2) : ComplexPoint Pline) ≫ f
        = ((scalingActionEndpoint (B := Base) (0 : Fin 2)) ≫ τ) ≫ liftZP := by
          show (scalingActionEndpoint (B := Base) (0 : Fin 2)) ≫ (τ ≫ liftZP) = _
          rw [← Category.assoc]
      _ = (z ≫ CartesianMonoidalCategory.lift (𝟙 Z[X,I])
            (toUnit Z[X,I] ≫ scalingActionEndpoint (B := Base) (0 : Fin 2))) ≫
            liftZP := by rw [hτ0]
      _ = z ≫ g.centerComponent := by
          rw [Category.assoc]
          exact congrArg (z ≫ ·) hliftZero
  -- At `∞`, the fibre map lands on the infinity component, by uniqueness of
  -- blowup lifts: the infinity point misses the blowup centre.
  have hinf : (scalingActionEndpoint (B := Base) (1 : Fin 2) : ComplexPoint Pline) ≫ f =
      (z ≫ Over.homMk I.subschemeι rfl) ≫ g.infinityComponent := by
    let σ1 : Base ⟶ (X ⊗ Pline).left :=
      (z ≫ Over.homMk I.subschemeι rfl).left ≫
        (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := Base) (1 : Fin 2))).left
    have hσ1fst : σ1 ≫ (fst X Pline).left = z.left ≫ I.subschemeι := by
      have h2 : (CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := Base) (1 : Fin 2))).left ≫
          (fst X Pline).left = 𝟙 X.left := by
        have h1 := congrArg CommaMorphism.left
          (CartesianMonoidalCategory.lift_fst (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := Base) (1 : Fin 2)))
        simpa using h1
      calc σ1 ≫ (fst X Pline).left
          = (z ≫ Over.homMk I.subschemeι rfl).left ≫
              ((CartesianMonoidalCategory.lift (𝟙 X)
                (toUnit X ≫ scalingActionEndpoint (B := Base) (1 : Fin 2))).left ≫
                (fst X Pline).left) := Category.assoc _ _ _
        _ = z.left ≫ I.subschemeι := by rw [h2, Category.comp_id]; rfl
    have hσ1snd : σ1 ≫ (snd X Pline).left =
        (scalingActionEndpoint (B := Base) (1 : Fin 2)).left := by
      have h2 : (CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := Base) (1 : Fin 2))).left ≫
          (snd X Pline).left =
          (toUnit X).left ≫ (scalingActionEndpoint (B := Base) (1 : Fin 2)).left := by
        have h1 := congrArg CommaMorphism.left
          (CartesianMonoidalCategory.lift_snd (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := Base) (1 : Fin 2)))
        simpa using h1
      have hw : (z ≫ Over.homMk I.subschemeι rfl).left ≫ X.hom = 𝟙 Base :=
        Over.w _
      calc σ1 ≫ (snd X Pline).left
          = (z ≫ Over.homMk I.subschemeι rfl).left ≫
              ((CartesianMonoidalCategory.lift (𝟙 X)
                (toUnit X ≫ scalingActionEndpoint (B := Base) (1 : Fin 2))).left ≫
                (snd X Pline).left) := Category.assoc _ _ _
        _ = (scalingActionEndpoint (B := Base) (1 : Fin 2)).left := by
            rw [h2, ← Category.assoc, Over.toUnit_left, hw]
            exact Category.id_comp _
    -- The infinity point misses the blowup centre, so `σ1` is admissible.
    have hadm1 : ((masterBlowupCentre X I).comap σ1).IsInvertible := by
      have htop : (masterBlowupCentre X I).comap σ1 = ⊤ := by
        rw [Scheme.IdealSheafData.comap_eq_top_iff, eq_top_iff]
        intro x _hx
        rw [Scheme.Hom.mem_preimage]
        show σ1 x ∉ ((masterBlowupCentre X I).support : Set (X ⊗ Pline).left)
        rw [← Scheme.IdealSheafData.range_subschemeι]
        rintro ⟨w, hw⟩
        have hfstC : (fst X Pline).left ((masterBlowupCentre X I).subschemeι w) =
            I.subschemeι ((masterBlowupCentreSubschemeIso X I).inv w) := by
          have h := congrArg (fun m : I.subscheme ⟶ X.left =>
            m ((masterBlowupCentreSubschemeIso X I).inv w))
            (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X I)
          simpa [Scheme.Hom.comp_apply] using h
        have hsndC : (snd X Pline).left ((masterBlowupCentre X I).subschemeι w) =
            (scalingActionEndpoint (B := Base) (0 : Fin 2)).left
              (X.hom (I.subschemeι ((masterBlowupCentreSubschemeIso X I).inv w))) := by
          have h := congrArg (fun m : I.subscheme ⟶ (Pline).left =>
            m ((masterBlowupCentreSubschemeIso X I).inv w))
            (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X I)
          simpa [Scheme.Hom.comp_apply] using h
        have hfstx : I.subschemeι ((masterBlowupCentreSubschemeIso X I).inv w) =
            I.subschemeι (z.left x) := by
          have h1 := congrArg (fun y => (fst X Pline).left y) hw
          rw [hfstC] at h1
          have h2 : (fst X Pline).left (σ1 x) = I.subschemeι (z.left x) := by
            have h3 := congrArg (fun m : Base ⟶ X.left => m x) hσ1fst
            simpa [Scheme.Hom.comp_apply] using h3
          rw [h2] at h1
          exact h1
        have heq : (scalingActionEndpoint (B := Base) (1 : Fin 2)).left x =
            (scalingActionEndpoint (B := Base) (0 : Fin 2)).left x := by
          have h1 := congrArg (fun y => (snd X Pline).left y) hw
          rw [hsndC] at h1
          have h2 : (snd X Pline).left (σ1 x) =
              (scalingActionEndpoint (B := Base) (1 : Fin 2)).left x := by
            have h3 := congrArg (fun m : Base ⟶ (Pline).left => m x) hσ1snd
            simpa [Scheme.Hom.comp_apply] using h3
          rw [h2] at h1
          rw [hfstx] at h1
          have h4 : X.hom (I.subschemeι (z.left x)) = x := by
            have h5 : (z.left ≫ I.subschemeι ≫ X.hom) x = x := by
              have h6 := congrArg (fun m : Base ⟶ Base => m x) (Over.w z)
              simpa using h6
            simpa [Scheme.Hom.comp_apply] using h5
          rw [h4] at h1
          exact h1.symm
        have hmem1 : x ∈ ((scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
            pullback.snd (terminal.from Base)
              (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
                (ULift.{0} ℤ))))) ⁻¹ᵁ
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (1 : Fin 2)) := by
          rw [scalingActionEndpoint_preimage_basicOpen]
          simp [Scheme.basicOpen_one]
        have hmem0 : x ∈ ((scalingActionEndpoint (B := Base) (0 : Fin 2)).left ≫
            pullback.snd (terminal.from Base)
              (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
                (ULift.{0} ℤ))))) ⁻¹ᵁ
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (1 : Fin 2)) := by
          rw [Scheme.Hom.mem_preimage] at hmem1 ⊢
          have happ : ((scalingActionEndpoint (B := Base) (0 : Fin 2)).left ≫
                pullback.snd (terminal.from Base)
                  (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
                    (ULift.{0} ℤ))))) x =
              ((scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
                pullback.snd (terminal.from Base)
                  (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
                    (ULift.{0} ℤ))))) x := by
            exact congrArg _ heq.symm
          rw [happ]
          exact hmem1
        rw [scalingActionEndpoint_preimage_basicOpen] at hmem0
        simp at hmem0
      rw [htop]
      exact Scheme.IdealSheafData.isInvertible_top
    -- Both sides are lifts of `σ1` to the blowup, so they agree.
    have hL : (((scalingActionEndpoint (B := Base) (1 : Fin 2) : ComplexPoint Pline) ≫
          f).left ≫ eqToHom (masterBlowup_left X I)) ≫
        (masterBlowupCentre X I).blowUpπ = σ1 := by
      have hJfst : ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
            𝟙 Pline).left ≫ (fst X Pline).left =
          (fst Z[X,I] Pline).left ≫ I.subschemeι := by
        have h := congrArg CommaMorphism.left
          (CartesianMonoidalCategory.tensorHom_fst
            (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) (𝟙 Pline))
        exact h
      have hJsnd : ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
            𝟙 Pline).left ≫ (snd X Pline).left =
          (snd Z[X,I] Pline).left := by
        have h := congrArg CommaMorphism.left
          (CartesianMonoidalCategory.tensorHom_snd
            (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) (𝟙 Pline))
        exact h
      have hliftL : liftZP.left ≫ (masterBlowupBlowdown X I).left =
          ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline).left := by
        have h := congrArg CommaMorphism.left hliftOver
        simpa using h
      calc (((scalingActionEndpoint (B := Base) (1 : Fin 2) : ComplexPoint Pline) ≫
              f).left ≫ eqToHom (masterBlowup_left X I)) ≫
            (masterBlowupCentre X I).blowUpπ
          = (scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫ τ.left ≫
              liftZP.left ≫ (masterBlowupBlowdown X I).left := by
            show (((scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
                (τ ≫ liftZP).left) ≫ eqToHom (masterBlowup_left X I)) ≫
              (masterBlowupCentre X I).blowUpπ = _
            simp only [Over.comp_left, masterBlowupBlowdown_left, Category.assoc]
        _ = (scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫ τ.left ≫
              ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline).left := by
            rw [← Category.assoc, hliftL, Category.assoc]
        _ = σ1 := by
            apply pullback.hom_ext
            · have hu : (scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
                    (toUnit Pline).left = 𝟙 Base :=
                congrArg CommaMorphism.left (Subsingleton.elim
                  ((scalingActionEndpoint (B := Base) (1 : Fin 2)) ≫
                    toUnit Pline) (𝟙 (𝟙_ (Over Base))))
              calc ((scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫ τ.left ≫
                      ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
                        𝟙 Pline).left) ≫ (fst X Pline).left
                  = (scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
                      (τ.left ≫
                        (((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
                            𝟙 Pline).left ≫ (fst X Pline).left)) := by
                    simp only [Category.assoc]
                _ = (scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
                      (τ.left ≫ ((fst Z[X,I] Pline).left ≫ I.subschemeι)) := by
                    rw [hJfst]
                _ = (scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
                      ((τ.left ≫ (fst Z[X,I] Pline).left) ≫ I.subschemeι) := by
                    rw [← Category.assoc τ.left (fst Z[X,I] Pline).left
                      I.subschemeι]
                _ = (scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
                      (((toUnit Pline).left ≫ z.left) ≫ I.subschemeι) := by
                    rw [hτfstL]
                _ = (((scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
                        (toUnit Pline).left) ≫ z.left) ≫ I.subschemeι := by
                    rw [← Category.assoc
                      (scalingActionEndpoint (B := Base) (1 : Fin 2)).left
                      ((toUnit Pline).left ≫ z.left) I.subschemeι,
                      ← Category.assoc
                        (scalingActionEndpoint (B := Base) (1 : Fin 2)).left
                        (toUnit Pline).left z.left]
                _ = z.left ≫ I.subschemeι := by
                    rw [hu]
                    exact congrArg (· ≫ I.subschemeι) (Category.id_comp z.left)
                _ = σ1 ≫ (fst X Pline).left := hσ1fst.symm
            · calc ((scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫ τ.left ≫
                      ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
                        𝟙 Pline).left) ≫ (snd X Pline).left
                  = (scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
                      (τ.left ≫
                        (((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
                            𝟙 Pline).left ≫ (snd X Pline).left)) := by
                    simp only [Category.assoc]
                _ = (scalingActionEndpoint (B := Base) (1 : Fin 2)).left ≫
                      (τ.left ≫ (snd Z[X,I] Pline).left) := by
                    rw [hJsnd]
                _ = (scalingActionEndpoint (B := Base) (1 : Fin 2)).left := by
                    rw [hτsndL, Category.comp_id]
                _ = σ1 ≫ (snd X Pline).left := hσ1snd.symm
    have hR : (((z ≫ Over.homMk I.subschemeι rfl) ≫ g.infinityComponent).left ≫
          eqToHom (masterBlowup_left X I)) ≫ (masterBlowupCentre X I).blowUpπ =
        σ1 := by
      calc (((z ≫ Over.homMk I.subschemeι rfl) ≫ g.infinityComponent).left ≫
            eqToHom (masterBlowup_left X I)) ≫ (masterBlowupCentre X I).blowUpπ
          = ((z ≫ Over.homMk I.subschemeι rfl) ≫ g.infinityComponent ≫
              masterBlowupBlowdown X I).left := by
            simp only [Over.comp_left, masterBlowupBlowdown_left, Category.assoc]
        _ = σ1 := by
            rw [g.infinity_over]
            rfl
    apply Over.OverMorphism.ext
    apply (cancel_mono (eqToHom (masterBlowup_left X I))).mp
    exact Scheme.IdealSheafData.blowUp.hom_ext (masterBlowupCentre X I) σ1 hadm1
      _ _ hL hR
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold f
    rw [Category.assoc, hliftOver]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [Category.assoc, τ]
  · intro t
    show (ClosedPointAction.pointsEquiv.symm t) •
        (scalingActionEndpoint (B := Base) (0 : Fin 2) : ComplexPoint Pline) = _
    have h := congrArg
      (fun m => lift (ClosedPointAction.pointsEquiv.symm t)
        (𝟙 (𝟙_ (Over Base))) ≫ m)
      (scalingActionEndpoint_fixed (k := ℂ) (index := Fin 1) 0)
    rw [Hom.smul_def]
    change lift (ClosedPointAction.pointsEquiv.symm t) _ ≫
        projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) = _
    simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc,
      Category.id_comp, Category.comp_id] using h
  · intro t
    show (ClosedPointAction.pointsEquiv.symm t) •
        (scalingActionEndpoint (B := Base) (1 : Fin 2) : ComplexPoint Pline) = _
    have h := congrArg
      (fun m => lift (ClosedPointAction.pointsEquiv.symm t)
        (𝟙 (𝟙_ (Over Base))) ≫ m)
      (scalingActionEndpoint_fixed (k := ℂ) (index := Fin 1) 1)
    rw [Hom.smul_def]
    change lift (ClosedPointAction.pointsEquiv.symm t) _ ≫
        projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) = _
    simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc,
      Category.id_comp, Category.comp_id] using h
  · intro t c
    exact IsModHom.map_smul f (ClosedPointAction.pointsEquiv.symm t) c
  · exact hz0
  · exact hinf

/-- A centre-component complex point is joined to the corresponding
infinity-component point by one equivariant projective-line fibre step: the
strict transform of the fibre over the centre point lifts to `W`, is
equivariant, and its endpoints are the centre point (the strict transform
meets the exceptional divisor in the centre section) and the infinity point. -/
@[blueprint "master_center_fibre_step"]
theorem masterCenterFibreStep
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
    ∀ (z : ComplexPoint Z[X,I]),
      ∃ (f : Pline ⟶ W[X,I]) (a a' : ComplexPoint Pline),
        (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
        (∀ (t : ℂˣ) (c : ComplexPoint Pline),
          Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
        Point.continuousMap f a = Point.continuousMap g.centerComponent z ∧
        Point.continuousMap f a' =
          Point.continuousMap g.infinityComponent
            (Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) z) := by
  intro z
  obtain ⟨f, -, h⟩ := masterCenterVerticalFibre X I g z
  exact ⟨f, scalingActionEndpoint (B := Base) (0 : Fin 2),
    scalingActionEndpoint (B := Base) (1 : Fin 2), h⟩

end HodgeAtoms
