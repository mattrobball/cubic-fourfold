module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
/-!
# Realization of a pulled-back étale module on scheme charts
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The comparison of a chart pullback with the two-step pullback is invertible. -/
theorem isIso_chartPullbackComparisonHom
    {Z U : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    (A : DifferentialStackModules (schemeStack Z))
    (uMap : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X)) (gU : U ⟶ Z)
    (eComp : Cell(schemeStack U, schemeStack Z;
      uMap.vcomp (algebraicSpaceStackMap g), schemeStackMap gU)) :
    IsIso (chartPullbackComparisonHom hP fP X r g eg A uMap gU eComp) := by
  unfold chartPullbackComparisonHom
  infer_instance

local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)

/-- The chart of a scheme chart, followed by a map to a scheme, is the map of schemes of the
chart to the target. -/
theorem nonempty_chartToBase_cell {X : AlgSpace.{u}} {Z : Scheme.{u}}
    (g : StackInGroupoids.Hom (ofAlgSpace X) (schemeStack Z)) (U : Charts X) :
    Nonempty (Cell(schemeStack U.U, schemeStack Z; U.toX.vcomp g,
      schemeStackMap (schemeChartToBase U g))) := by
  have h : schemeStackMap (schemeChartToBase U g) = U.toX.vcomp g := by
    exact schemeStackMap_preimage_homOfStrongTrans (U.toX.vcomp g)
  exact ⟨eqToIso h.symm⟩

/-- A map can be read with an equal source. -/
theorem exists_hom_of_source_eq {C : Type*} [Category* C] {X X' B : C} (h : X = X')
    (c : X' ⟶ B) (hc : IsIso c) : ∃ c' : X ⟶ B, HEq c' c ∧ IsIso c' := by
  subst h
  exact ⟨c, HEq.refl _, hc⟩

/-- The pullback of an étale module in the written form used by the chart laws. -/
theorem modulePullback_obj_eq {U Z : Scheme.{u}} (i : U ⟶ Z)
    (A : DifferentialStackModules (schemeStack Z)) :
    (Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM Z) (SDM U))).obj A =
      dmModulePullbackObj (SDM Z) (SDM U) (schemeStackMap i) A :=
  rfl

/-- An étale module realizing a quasi-coherent module pulls back, on the scheme charts of an
algebraic space, to the quasi-coherent pullback. -/
theorem exists_chartPullbackRealizationIso
    {Z : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A : DifferentialStackModules (schemeStack Z))
    (modelZ : uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf Z A)
    (θ : (normalChartEtaleModule Z).obj N ≅ A)
    (hθ : isChartEtaleModuleComparison Z N A modelZ θ.hom) :
    ∃ e, isChartPullbackRealizationIso hP fP X r g eg N hN A modelZ e := by
  have cells : Nonempty (∀ U : Charts X, Cell(schemeStack U.U, schemeStack Z;
      U.toX.vcomp (algebraicSpaceStackMap g),
      schemeStackMap (schemeChartToBase U (algebraicSpaceStackMap g)))) :=
    ⟨fun U => (nonempty_chartToBase_cell (algebraicSpaceStackMap g) U).some⟩
  obtain ⟨eComp⟩ := cells
  choose c hc hiso using fun U : Charts X => exists_hom_of_source_eq
    (modulePullback_obj_eq (schemeChartToBase U (algebraicSpaceStackMap g)) A) _
    (isIso_chartPullbackComparisonHom hP fP X r g eg A U.toX _ (eComp U))
  choose rU _ _ hrU using fun U : Charts X =>
    exists_chartPullbackModel _ N hN A _ modelZ θ hθ (c U) (hiso U)
  obtain ⟨e, he⟩ := exists_iso_of_chartPullbackModels hP fP X r g eg N hN A modelZ eComp rU
    fun U => ⟨c U, hc U, hrU U⟩
  exact ⟨e, fun U => ⟨eComp U, rU U, ⟨c U, hc U, hrU U⟩, he U⟩⟩

end HodgeAtoms.Stack
