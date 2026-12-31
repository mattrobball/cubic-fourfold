module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_fixed_point_coproduct_factor
import Hironaka.Scheme.ProjectiveBundle.BlowUp
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I
set_option quotPrecheck false in
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
set_option quotPrecheck false in
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- Every `T`-fixed complex point of the master blowup lies in one of the three
fixed components: it is the image of a complex point of `X` under
`g.infinityComponent`, of a complex point of the blowup `Bl[X,I]` under
`g.special`, or of a complex point of the centre `Z[X,I]` under
`g.centerComponent`. -/
@[blueprint "master_fixed_point_classification"]
theorem masterFixedPointClassification
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Ttor) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (w : ComplexPoint W[X,I]) (hw : ∀ t : ℂˣ, t • w = w),
      (∃ x : ComplexPoint X, Point.continuousMap g.infinityComponent x = w) ∨
      (∃ x : ComplexPoint Bl[X,I], Point.continuousMap g.special x = w) ∨
      (∃ z : ComplexPoint Z[X,I], Point.continuousMap g.centerComponent z = w) := by
  intro w hw
  letI : ModObj (Grp.X Ttor) W[X,I] := g.action
  have hXlft : LocallyOfFiniteType X.hom := by infer_instance
  have hXsep : IsSeparated X.hom := by infer_instance
  have hPlft : LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) Base) := by infer_instance
  have hPsep : IsSeparated (ProjectiveSpace.toBase (Fin 2) Base) := by infer_instance
  have hfstL : LocallyOfFiniteType
      (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) Base)) := by infer_instance
  have hfstS : IsSeparated
      (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) Base)) := by infer_instance
  haveI hlftXP : LocallyOfFiniteType (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) Base)).hom := by
    rw [Over.tensorObj_hom]
    change LocallyOfFiniteType
      (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) Base) ≫ X.hom)
    infer_instance
  haveI hsepXP : IsSeparated (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) Base)).hom := by
    rw [Over.tensorObj_hom]
    exact IsSeparated.comp_iff.mpr hfstS
  haveI hnoeth : IsLocallyNoetherian (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) Base)).left :=
    LocallyOfFiniteType.isLocallyNoetherian
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) Base)).hom
  haveI hprojπ : IsGrothendieckProjective (masterBlowupCentre X I).blowUpπ :=
    AlgebraicGeometry.Scheme.IdealSheafData.isProjective_blowUpπ _
  haveI hsepπ : IsSeparated (masterBlowupCentre X I).blowUpπ := by infer_instance
  haveI hlftπ : LocallyOfFiniteType (masterBlowupCentre X I).blowUpπ := by infer_instance
  haveI hsepπXP : IsSeparated ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) Base)).hom) :=
    IsSeparated.comp_iff.mpr hsepπ
  haveI hlftπXP : LocallyOfFiniteType ((masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) Base)).hom) := by infer_instance
  haveI hsepW : IsSeparated W[X,I].hom := by
    rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
    exact IsSeparated.comp_iff.mpr inferInstance
  haveI hlftW : LocallyOfFiniteType W[X,I].hom := by
    rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
    infer_instance
  haveI hfg : AddGroup.FG (Fin 1 →₀ ℤ) :=
    Module.Finite.iff_addGroup_fg.mp inferInstance
  haveI hsm : Smooth (Grp.X Ttor).hom :=
    TauCeti.GroupScheme.IsSplitTorus.smooth
      (TauCeti.GroupScheme.isSplitTorus_iff.mpr
        ⟨(Fin 1 →₀ ℤ), inferInstance, inferInstance, inferInstance,
          ⟨(TauCeti.GroupScheme.diagonalizableSpecIso (Fin 1 →₀ ℤ) ℂ).symm⟩⟩)
  haveI hred : AlgebraicGeometry.IsReduced (Grp.X Ttor).left :=
    AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth (Grp.X Ttor).hom
  -- The fixed-point equation, checked on ℂ-points after the right unitor.
  have hEqG : (ρ_ (Grp.X Ttor)).inv ≫ (Grp.X Ttor ◁ w) ≫
        ModObj.smul (M := Grp.X Ttor) (X := W[X,I]) =
      (ρ_ (Grp.X Ttor)).inv ≫ snd (Grp.X Ttor) (𝟙_ (Over Base)) ≫ w := by
    apply Stacks.Varieties.overHom_ext_of_points
    intro p
    have ht : CartesianMonoidalCategory.lift p w ≫
        ModObj.smul (M := Grp.X Ttor) (X := W[X,I]) = w := by
      have h := hw (ClosedPointAction.pointsEquiv p)
      rw [show p = ClosedPointAction.pointsEquiv.symm (ClosedPointAction.pointsEquiv p) from
        (MulEquiv.symm_apply_apply _ _).symm, ← Hom.smul_def]
      exact h
    have hlift : (p ≫ (ρ_ (Grp.X Ttor)).inv) ≫ (Grp.X Ttor ◁ w) =
        CartesianMonoidalCategory.lift p w := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hrhs : ((p ≫ (ρ_ (Grp.X Ttor)).inv) ≫ snd (Grp.X Ttor) (𝟙_ (Over Base))) ≫ w = w := by
      simp
    simp only [← Category.assoc]
    rw [hlift, ht, hrhs]
  have hfixeq : (Grp.X Ttor ◁ w) ≫ ModObj.smul (M := Grp.X Ttor) (X := W[X,I]) =
      snd (Grp.X Ttor) (𝟙_ (Over Base)) ≫ w := by
    apply (cancel_epi (ρ_ (Grp.X Ttor)).inv).mp
    simpa only [← Category.assoc] using hEqG
  have hmem : w ∈ (fixedPointFunctor (Grp.X Ttor) W[X,I]).obj
      (Opposite.op (𝟙_ (Over Base))) := hfixeq
  obtain ⟨fac, hfac, -⟩ := (g.fixed_universal (𝟙_ (Over Base)) w).mp hmem
  exact masterFixedPointCoproductFactor X I g w fac hfac

end HodgeAtoms
