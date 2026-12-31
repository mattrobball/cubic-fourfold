module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_index
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.divisorIndex
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.componentValues
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityFiber
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityAction
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- The master projection to the projective line intertwines the
lifted action with the chart scaling action. -/
theorem masterProjection_scaling (X : Over S) (I : X.left.IdealSheafData) (g : G[X,I]) :
    letI := g.action
    let ψ := masterBlowupBlowdown X I ≫ snd X Pline
    (ModObj.smul (M := Grp.X T) (X := W[X,I])).left ≫ ψ.left =
      (Grp.X T ◁ ψ).left ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left := by
  let := g.action
  let a := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  let : ModObj (Grp.X T) (X ⊗ Pline) := projectiveLineScalingProductAction X a
  let b := masterBlowupBlowdown X I
  have hb : IsModHom (Grp.X T) b := g.blowdown_equivariant
  have hp : (ModObj.smul (M := Grp.X T) (X := W[X,I])) ≫ b =
      (Grp.X T ◁ b) ≫ (projectiveLineScalingProductAction X a).smul := hb.smul_hom
  have he : (ModObj.smul (M := Grp.X T) (X := W[X,I])) ≫ (b ≫ snd X Pline) =
      (Grp.X T ◁ (b ≫ snd X Pline)) ≫ a.smul := by
    rw [← Category.assoc, hp, Category.assoc, projectiveLineScalingProductAction_smul,
      projectiveLineScalingProductMorphism_def, lift_snd, ← Category.assoc]
    apply congrArg (fun k => k ≫ a.smul)
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, whiskerLeft_fst, whiskerLeft_fst]
    · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, whiskerLeft_snd]
  exact congrArg CommaMorphism.left he

/-- The section index at the actual infinity immersion is the
reciprocal of the two negative-weight factors. -/
theorem seidelInfinityIndex
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    letI := g.action
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) :=
      trivialTorusAction_continuousSMul (ComplexPoint X)
    let normal := seidelMasterFixedNormalData X I r hr hcodim g
    (seidelSectionInverseEuler X W[X,I] g.infinityComponent normal.1).val.val =
      Ring.inverse ((-localizedLambda (ComplexPoint X)) *
        (-localizedLambda (ComplexPoint X) - localizedZ (ComplexPoint X))) := by
  let := g.action
  let normal := seidelMasterFixedNormalData X I r hr hcodim g
  let : ModObj (Grp.X T) X := ModObj.trivialAction _ _
  let : IsClosedImmersion g.infinityComponent.left := normal.1.choose
  let : IsModHom (Grp.X T) g.infinityComponent := normal.1.choose_spec.1
  let ψ := masterBlowupBlowdown X I ≫ snd X Pline
  obtain ⟨V, he, hz, hv⟩ := seidelSectionIndex_pure X W[X,I] g.infinityComponent normal.1 1
    (by
      intro flat
      exact infinityFiber_inverseConormal g.infinityComponent ψ
        (masterInfinityComponent_isPullback X I g) (masterProjection_scaling X I g))
  obtain ⟨e⟩ := hv (-1) (by norm_num)
  obtain ⟨u⟩ := masterInfinityNormalFree X I r hr hcodim g
  dsimp only
  erw [he]
  exact seidelWeightSplitInverseEulerIndex_val_eq_X_of_iso_free_punit
    { scheme := X.left, structureMap := X.hom } V (fun α ha => hz α (by
      intro h
      have : α = -1 := by omega
      norm_num [this] at ha)) (e ≪≫ u)

end HodgeAtoms
