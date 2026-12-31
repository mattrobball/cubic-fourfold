module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etaleChartHomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affineEtaleChartFamily

public section

open CategoryTheory
open HodgeAtoms.Stack
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- The cohomology criterion on all affine test schemes descends to the
original Deligne--Mumford stack. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_local_to_global"]
theorem bfExtensionCriterionAffineLocalToGlobal
    {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S)
    (A : RelativeDmCotangentPresentation p)
    [HasDerivedCategory.{u + 1} (Modules X)]
    (E : DerivedCategory (Modules X))
    (_hE : PerfectAmplitudeComplex X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (hLocal :
      ∀ (T : Scheme.{u}) [IsAffine T]
        [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
        (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
        let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
        IsIso ((DerivedCategory.homologyFunctor _ 0).map (F.map φ)) ∧
          Epi ((DerivedCategory.homologyFunctor _ (-1)).map (F.map φ))) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map φ) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ) := by
  obtain ⟨ι, Ui, u, hAff, huEt, joint⟩ := exists_jointAffineEtaleCharts hX
  refine etaleChartFamily_homologyBackward hX Ui u huEt joint E _ φ ?_
  intro i instUi
  haveI := hAff i
  exact hLocal (Ui i) (u i)

end HodgeAtoms
