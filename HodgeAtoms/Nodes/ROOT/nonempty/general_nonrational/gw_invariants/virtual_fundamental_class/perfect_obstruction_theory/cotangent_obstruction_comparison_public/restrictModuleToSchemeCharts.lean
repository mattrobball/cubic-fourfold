module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image





set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)


/-- Restrict a differential module on the small étale site of an algebraic space
to the dense scheme-chart site, then transport its scalars to the chart-realization
structure sheaf through the structure-sheaf comparison. -/
def restrictModuleToSchemeCharts (X : AlgSpace.{u}) :
    DifferentialStackModules (ofAlgSpace X) ⥤ SheafOfModules.{u + 1} (O X) := by
  let SX := (ofAlgSpace X).toSchPseudofunctor
  let J := Et X
  let K := etaleTopology SX
  let G := inducedFunctor (fun Q : SchemeChartEtaleObjectData SX => Q.object)
  letI := schemeChartsDense X
  let RC : Sheaf J CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf SX,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let e : RC ≅ (G.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj
        (structureSheafCommRing SX) :=
    sheafificationIso RC ≪≫
      (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G _).app
        (structurePresheaf SX)
  exact SheafOfModules.pushforward (F := G)
    ((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map e.hom)




set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512







































end HodgeAtoms.Stack
