module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.infinity_normal_function
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import Hironaka.Scheme.BlowUp.Glue.Global

import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.pullback_basis
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.act_minus_one_chart

import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.strict_time

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

local notation "J[" X "," I "]" =>
  ((Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline)
local notation "slice0[" X "," I "]" =>
  CartesianMonoidalCategory.lift (𝟙 Z[X,I])
    (toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2))

attribute [local instance] MvPolynomial.gradedAlgebra
set_option hygiene false in
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "D0" => (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) ⁻¹ᵁ
  Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))

/-- For the master space action in the standard degeneration geometry, let
s and h be the pullbacks to an open of the blowdown target of time on the zero
chart and any function on an open of X. After pullback along the blowdown, s
has weight one and h is invariant wherever both evaluations are defined. -/
theorem strictTransform_actionValues
    (X : Over S) (I : X.left.IdealSheafData) (g : G[X,I])
    (A : X.left.Opens) (U : (X ⊗ Pline).left.Opens)
    (ha : U ≤ (fst X Pline).left ⁻¹ᵁ A) (hd : U ≤ (snd X Pline).left ⁻¹ᵁ D0)
    (u : Γ(X.left, A)) (V : W[X,I].left.Opens)
    (hv : V ≤ (masterBlowupBlowdown X I).left ⁻¹ᵁ U) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let b := (masterBlowupBlowdown X I).left.appLE U V hv
    let s := b ((snd X Pline).left.appLE D0 U hd plChartS0)
    let h := b ((fst X Pline).left.appLE A U ha u)
    ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]), w.underlying ∈ V → (t • w).underlying ∈ V →
      Point.evaluate V s (t • w) = (t : ℂ) * Point.evaluate V s w ∧
      Point.evaluate V h (t • w) = Point.evaluate V h w := by
  let := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro b s h t w hw htw
  let τ : ComplexPoint (Grp.X T) := ClosedPointAction.pointsEquiv.symm t
  let bd := masterBlowupBlowdown X I
  let y : ComplexPoint (X ⊗ Pline) := Point.map bd w
  let y' : ComplexPoint (X ⊗ Pline) := Point.map bd (t • w)
  let r : ComplexPoint Pline := Point.map (snd X Pline) y
  let a := projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)
  have hy : y.underlying ∈ U := hv hw
  have hy' : y'.underlying ∈ U := hv htw
  have hbd : y' = lift τ y ≫ projectiveLineScalingProductMorphism X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1)) := by
    show (lift τ w ≫ g.action.smul) ≫ bd = _
    have hc : g.action.smul ≫ bd = (Grp.X T ◁ bd) ≫
        (projectiveLineScalingProductAction X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul :=
      g.blowdown_equivariant.smul_hom
    rw [Category.assoc, hc, lift_whiskerLeft_assoc, projectiveLineScalingProductAction_smul]
    rfl
  have hfst : Point.map (fst X Pline) y' = Point.map (fst X Pline) y := by
    show y' ≫ fst X Pline = y ≫ fst X Pline
    rw [hbd, Category.assoc, projectiveLineScalingProductMorphism_fst, lift_snd_assoc]
  let v : ComplexPoint (Grp.X T ⊗ Pline) := lift τ r
  have hsnd : Point.map (snd X Pline) y' = Point.map a v := by
    show y' ≫ snd X Pline = lift τ (y ≫ snd X Pline) ≫ a
    rw [hbd, Category.assoc, projectiveLineScalingProductMorphism_def, lift_snd,
      comp_lift_assoc, lift_fst, lift_snd_assoc, projectiveLineChartAction_smul]
  have heval (v₀ : ComplexPoint W[X,I]) (hv₀ : v₀.underlying ∈ V) :
      Point.evaluate V h v₀ = Point.evaluate A u (Point.map (fst X Pline) (Point.map bd v₀)) ∧
      Point.evaluate V s v₀ = Point.evaluate D0 plChartS0 (Point.map (snd X Pline) (Point.map bd v₀)) :=
    ⟨(complexPoint_evaluate_appLE bd hv _ v₀ hv₀).trans
      (complexPoint_evaluate_appLE _ ha u (Point.map bd v₀) (hv hv₀)),
     (complexPoint_evaluate_appLE bd hv _ v₀ hv₀).trans
      (complexPoint_evaluate_appLE _ hd plChartS0 (Point.map bd v₀) (hv hv₀))⟩
  rw [(heval _ htw).1, (heval _ hw).1, (heval _ htw).2, (heval _ hw).2]
  refine ⟨?_, congrArg (Point.evaluate A u) hfst⟩
  change Point.evaluate D0 plChartS0 (Point.map (snd X Pline) y') = (t : ℂ) *
    Point.evaluate D0 plChartS0 r
  rw [hsnd]
  exact evaluate_plChartS0_scaling t r (hd hy)

end HodgeAtoms
