module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

universe u

local notation "Pline[" B "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I

/-- The deformation center Z × {0} is invariant under the product of the trivial action
on X and the standard scaling action on the relative projective line. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.deformation_center_invariance"]
theorem deformationCenterInvariance
    {k : Type u} [CommRing k] {index : Type u} [Subsingleton index] [Inhabited index]
    (X : Over (Spec (CommRingCat.of k))) (Z : X.left.IdealSheafData) :
    letI := projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := k) (index := index))
    Cn[X,Z].comap (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme k index))
      (X := X ⊗ Pline[Spec (CommRingCat.of k)])).left =
    Cn[X,Z].comap (snd (Grp.X (TauCeti.SplitTorus.groupScheme k index))
      (X ⊗ Pline[Spec (CommRingCat.of k)])).left := by
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := k) (index := index))
  letI chart : ModObj (Grp.X (TauCeti.SplitTorus.groupScheme k index))
      (Pline[Spec (CommRingCat.of k)]) :=
    projectiveLineChartAction (k := k) (index := index)
  let S : Scheme.{u} := Spec (CommRingCat.of k)
  let T : Over S := Grp.X (TauCeti.SplitTorus.groupScheme k index)
  let P : Over S := Pline[S]
  let Y : Over S := X ⊗ P
  let D : Over S := T ⊗ Y
  let μOver : D ⟶ Y := ModObj.smul (M := T) (X := Y)
  let πOver : D ⟶ Y := snd T Y
  let I : Y.left.IdealSheafData := Cn[X, Z]
  let e0 : 𝟙_ (Over S) ⟶ P := scalingActionEndpoint (B := S) (0 : Fin 2)
  let iso := masterBlowupCentreSubschemeIso X Z
  have hY : (fst X P).left ≫ X.hom = Y.hom := by
    simp only [Y, Over.tensorObj_hom, Over.fst_left]
  have chart_smul : chart.smul = projectiveLineScalingMorphism (k := k) (index := index) :=
    projectiveLineChartAction_smul (k := k) (index := index)
  have μ_def : μOver =
      lift (snd T Y ≫ fst X P)
        (lift (fst T Y) (snd T Y ≫ snd X P) ≫ chart.smul) := by
    rw [show μOver = projectiveLineScalingProductMorphism X chart by
      simpa [μOver] using projectiveLineScalingProductAction_smul X chart,
      projectiveLineScalingProductMorphism_def]
  have fixed {W : Over S} (m : W ⟶ T) :
      m • (toUnit W ≫ e0) = toUnit W ≫ e0 := by
    rw [CategoryTheory.Hom.smul_def, chart_smul]
    rw [← lift_whiskerLeft, Category.assoc, scalingActionEndpoint_fixed (k := k) (index := index) 0,
      lift_snd_assoc]
  have factor {W : Scheme.{u}} (f : W ⟶ Y.left) :
      I.comap f = ⊥ ↔ ∃ g : W ⟶ I.subscheme, g ≫ I.subschemeι = f := by
    constructor
    · intro h
      have hIso : IsIso (⊥ : W.IdealSheafData).subschemeι :=
        IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
          (Scheme.IdealSheafData.ker_subschemeι (⊥ : W.IdealSheafData))
      have hIso' : IsIso (I.comap f).subschemeι := h.symm ▸ hIso
      haveI : IsIso (pullback.fst f I.subschemeι) :=
        IsIso.of_isIso_fac_left (f := (I.comapIso f).hom)
          (g := pullback.fst f I.subschemeι) (h := (I.comap f).subschemeι) (hh := hIso')
          (Scheme.IdealSheafData.comapIso_hom_fst I f)
      refine ⟨inv (pullback.fst f I.subschemeι) ≫ pullback.snd f I.subschemeι, ?_⟩
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, IsIso.inv_hom_id,
        Category.id_comp]
    · rintro ⟨g, rfl⟩
      rw [Scheme.IdealSheafData.comap_comp]
      have hbot : I.comap I.subschemeι = ⊥ := by
        rw [← Scheme.IdealSheafData.le_ker_iff_comap_eq_bot,
          Scheme.IdealSheafData.ker_subschemeι]
      rw [hbot, Scheme.IdealSheafData.comap_bot]
  have sub_fst : I.subschemeι ≫ (fst X P).left = iso.inv ≫ Z.subschemeι := by
    rw [← cancel_epi iso.hom, masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X Z,
      Iso.hom_inv_id_assoc]
  have sub_snd : I.subschemeι ≫ (snd X P).left =
      iso.inv ≫ (Z.subschemeι ≫ X.hom ≫ e0.left) := by
    rw [← cancel_epi iso.hom, masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X Z,
      Iso.hom_inv_id_assoc]
  have centre_proj {W : Scheme.{u}} {f : W ⟶ Y.left} (hf : I.comap f = ⊥) :
      ∃ a : W ⟶ Z.subscheme,
        f ≫ (fst X P).left = a ≫ Z.subschemeι ∧
        f ≫ (snd X P).left = (f ≫ Y.hom) ≫ e0.left := by
    obtain ⟨g, hg⟩ := (factor f).mp hf
    refine ⟨g ≫ iso.inv, ?_, ?_⟩
    · calc f ≫ (fst X P).left
          = (g ≫ I.subschemeι) ≫ (fst X P).left := by rw [hg]
        _ = g ≫ (I.subschemeι ≫ (fst X P).left) := by rw [Category.assoc]
        _ = g ≫ (iso.inv ≫ Z.subschemeι) := by rw [sub_fst]
        _ = (g ≫ iso.inv) ≫ Z.subschemeι := by rw [← Category.assoc]
    · have ha : f ≫ (fst X P).left = (g ≫ iso.inv) ≫ Z.subschemeι := by
        calc f ≫ (fst X P).left
            = (g ≫ I.subschemeι) ≫ (fst X P).left := by rw [hg]
          _ = g ≫ (I.subschemeι ≫ (fst X P).left) := by rw [Category.assoc]
          _ = g ≫ (iso.inv ≫ Z.subschemeι) := by rw [sub_fst]
          _ = (g ≫ iso.inv) ≫ Z.subschemeι := by rw [← Category.assoc]
      calc f ≫ (snd X P).left
          = (g ≫ I.subschemeι) ≫ (snd X P).left := by rw [hg]
        _ = g ≫ (I.subschemeι ≫ (snd X P).left) := by rw [Category.assoc]
        _ = g ≫ (iso.inv ≫ (Z.subschemeι ≫ X.hom ≫ e0.left)) := by rw [sub_snd]
        _ = ((g ≫ iso.inv) ≫ Z.subschemeι) ≫ X.hom ≫ e0.left := by
            rw [← Category.assoc, ← Category.assoc]
        _ = (f ≫ (fst X P).left) ≫ X.hom ≫ e0.left := by rw [← ha]
        _ = (f ≫ Y.hom) ≫ e0.left := by
            rw [← Category.assoc]
            congr 1
  have comap_bot_of_centre {W : Scheme.{u}} {f : W ⟶ Y.left} (a : W ⟶ Z.subscheme)
      (ha : f ≫ (fst X P).left = a ≫ Z.subschemeι)
      (hs : f ≫ (snd X P).left = (f ≫ Y.hom) ≫ e0.left) : I.comap f = ⊥ := by
    apply (factor f).mpr
    refine ⟨a ≫ iso.hom, ?_⟩
    apply Over.tensorObj_ext
    · calc ((a ≫ iso.hom) ≫ I.subschemeι) ≫ (fst X P).left
          = a ≫ (iso.hom ≫ I.subschemeι ≫ (fst X P).left) := by
            rw [Category.assoc, Category.assoc]
        _ = a ≫ Z.subschemeι := by
            rw [masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X Z]
        _ = f ≫ (fst X P).left := by rw [← ha]
    · calc ((a ≫ iso.hom) ≫ I.subschemeι) ≫ (snd X P).left
          = a ≫ (iso.hom ≫ I.subschemeι ≫ (snd X P).left) := by
            rw [Category.assoc, Category.assoc]
        _ = a ≫ (Z.subschemeι ≫ X.hom ≫ e0.left) := by
            rw [masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X Z]
        _ = (a ≫ Z.subschemeι) ≫ X.hom ≫ e0.left := by rw [← Category.assoc]
        _ = (f ≫ (fst X P).left) ≫ X.hom ≫ e0.left := by rw [← ha]
        _ = (f ≫ ((fst X P).left ≫ X.hom)) ≫ e0.left := by
            rw [← Category.assoc]
            congr 1
        _ = (f ≫ Y.hom) ≫ e0.left := by rw [hY]
        _ = f ≫ (snd X P).left := by rw [← hs]
  show I.comap μOver.left = I.comap πOver.left
  apply Scheme.IdealSheafData.eq_of_forall_le_ker_iff
  intro W r
  rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot,
    Scheme.IdealSheafData.le_ker_iff_comap_eq_bot,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
  let Wover : Over S := Over.mk (r ≫ D.hom)
  let rOver : Wover ⟶ D := Over.homMk r rfl
  let t : Wover ⟶ T := rOver ≫ fst T Y
  let y : Wover ⟶ Y := rOver ≫ πOver
  let p : Wover ⟶ P := y ≫ snd X P
  have hr : rOver.left = r := by simp [rOver]
  have hact : rOver ≫ μOver = lift (y ≫ fst X P) (t • p) := by
    apply hom_ext
    · calc (rOver ≫ μOver) ≫ fst X P
          = rOver ≫ (snd T Y ≫ fst X P) := by rw [μ_def, Category.assoc, lift_fst]
        _ = (rOver ≫ snd T Y) ≫ fst X P := by rw [← Category.assoc]
        _ = y ≫ fst X P := by simp only [y, πOver]
        _ = lift (y ≫ fst X P) (t • p) ≫ fst X P := by rw [lift_fst]
    · calc (rOver ≫ μOver) ≫ snd X P
          = rOver ≫ (lift (fst T Y) (snd T Y ≫ snd X P) ≫ chart.smul) := by
            rw [μ_def, Category.assoc, lift_snd]
        _ = lift (rOver ≫ fst T Y) (rOver ≫ (snd T Y ≫ snd X P)) ≫ chart.smul := by
            rw [← Category.assoc, comp_lift]
        _ = lift t ((rOver ≫ snd T Y) ≫ snd X P) ≫ chart.smul := by
            congr 1
        _ = lift t (y ≫ snd X P) ≫ chart.smul := by simp only [y, πOver]
        _ = t • (y ≫ snd X P) := by rw [← CategoryTheory.Hom.smul_def]
        _ = t • p := by simp only [p]
        _ = lift (y ≫ fst X P) (t • p) ≫ snd X P := by rw [lift_snd]
  have hμr : r ≫ μOver.left = (lift (y ≫ fst X P) (t • p)).left := by
    rw [← hr, ← Over.comp_left, hact]
  have hπr : r ≫ πOver.left = y.left := by
    rw [← hr, ← Over.comp_left]
  constructor
  · intro hμ
    rw [hπr]
    rw [hμr] at hμ
    obtain ⟨a, haF, haS⟩ := centre_proj hμ
    have haF' : y.left ≫ (fst X P).left = a ≫ Z.subschemeι := by
      calc y.left ≫ (fst X P).left
          = (y ≫ fst X P).left := by rw [← Over.comp_left]
        _ = (lift (y ≫ fst X P) (t • p) ≫ fst X P).left := by rw [lift_fst]
        _ = (lift (y ≫ fst X P) (t • p)).left ≫ (fst X P).left := by rw [Over.comp_left]
        _ = a ≫ Z.subschemeι := haF
    have hsmul : t • p = toUnit Wover ≫ e0 := by
      apply Over.OverMorphism.ext
      calc (t • p).left
          = (lift (y ≫ fst X P) (t • p) ≫ snd X P).left := by
            conv_lhs => rw [← lift_snd (y ≫ fst X P) (t • p)]
        _ = (lift (y ≫ fst X P) (t • p)).left ≫ (snd X P).left := by rw [Over.comp_left]
        _ = ((lift (y ≫ fst X P) (t • p)).left ≫ Y.hom) ≫ e0.left := haS
        _ = Wover.hom ≫ e0.left := by rw [Over.w]
        _ = (toUnit Wover ≫ e0).left := by simp only [Over.comp_left, Over.toUnit_left]
    have hp : p = toUnit Wover ≫ e0 := by
      rw [← inv_smul_smul t p, hsmul]
      exact fixed (t⁻¹)
    have hsnd : y ≫ snd X P = toUnit Wover ≫ e0 := by
      simpa [show p = y ≫ snd X P from rfl] using hp
    apply comap_bot_of_centre a
    · exact haF'
    · calc y.left ≫ (snd X P).left
          = (y ≫ snd X P).left := by rw [← Over.comp_left]
        _ = (toUnit Wover ≫ e0).left := by rw [hsnd]
        _ = Wover.hom ≫ e0.left := by simp only [Over.comp_left, Over.toUnit_left]
        _ = (y.left ≫ Y.hom) ≫ e0.left := by rw [← Over.w y]
  · intro hπ
    rw [hμr]
    have hybot : I.comap y.left = ⊥ := by
      rw [hπr] at hπ
      exact hπ
    obtain ⟨a, haF, haS⟩ := centre_proj hybot
    have hsnd : y ≫ snd X P = toUnit Wover ≫ e0 := by
      apply Over.OverMorphism.ext
      calc (y ≫ snd X P).left
          = y.left ≫ (snd X P).left := by rw [Over.comp_left]
        _ = (y.left ≫ Y.hom) ≫ e0.left := haS
        _ = Wover.hom ≫ e0.left := by rw [Over.w y]
        _ = (toUnit Wover ≫ e0).left := by simp only [Over.comp_left, Over.toUnit_left]
    have hsmul : t • p = toUnit Wover ≫ e0 := by
      rw [show p = y ≫ snd X P from rfl, hsnd]
      exact fixed t
    apply comap_bot_of_centre a
    · calc (lift (y ≫ fst X P) (t • p)).left ≫ (fst X P).left
          = (lift (y ≫ fst X P) (t • p) ≫ fst X P).left := by rw [Over.comp_left]
        _ = (y ≫ fst X P).left := by rw [lift_fst]
        _ = y.left ≫ (fst X P).left := by rw [Over.comp_left]
        _ = a ≫ Z.subschemeι := haF
    · calc (lift (y ≫ fst X P) (t • p)).left ≫ (snd X P).left
          = (lift (y ≫ fst X P) (t • p) ≫ snd X P).left := by rw [Over.comp_left]
        _ = (t • p).left := by rw [lift_snd]
        _ = (toUnit Wover ≫ e0).left := by rw [hsmul]
        _ = Wover.hom ≫ e0.left := by simp only [Over.comp_left, Over.toUnit_left]
        _ = ((lift (y ≫ fst X P) (t • p)).left ≫ Y.hom) ≫ e0.left := by
            rw [← Over.w (lift (y ≫ fst X P) (t • p))]

end HodgeAtoms
