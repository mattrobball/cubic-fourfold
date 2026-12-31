module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_chart.generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_chart.restriction

public noncomputable section
namespace HodgeAtoms.Stack
universe u v w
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


set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

/-- Read a degree-zero class on a scheme chart of the source model. -/
theorem dmCohomClass_zero_chart
    (X : AlgSpace.{u}) (F : Sheaf (Et X) AddCommGrpCat.{u + 1}) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let K := etaleTopology S
    let r := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    ∀ (R : Sheaf K RingCat.{u + 1}) [HasDerivedCategory.{w} (SheafOfModules.{u + 1} R)]
      (N : SheafOfModules.{u + 1} R)
      (e : (r.sheafPushforwardContinuous AddCommGrpCat.{u + 1} (Et X) K).obj
        ((SheafOfModules.toSheaf R).obj N) ⟶ F)
      (x : (DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit R) ⟶
        (DerivedCategory.singleFunctor _ 0).obj N)
      (σ : SheafOfModules.unit R ⟶ N), x = (DerivedCategory.singleFunctor _ 0).map σ →
      ∀ V : InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun Q : SchemeChartEtaleObjectData S => Q.object),
      let y := Sheaf.H.map e 0 (restrictEtaleCohomologyToSchemeCharts X _ 0
        (moduleSheafCohomologyComparison R N 0 x))
      F.ΓRes (op V) (AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafΓAdj (Et X) AddCommGrpCat.{u + 1}).homEquiv _ F
          (Abelian.Ext.addEquiv₀ y))) =
        e.hom.app (op V) (σ.val.app (op V.object) (1 : R.obj.obj (op V.object))) := by
  intro S K r R _ N e x σ hx V
  subst x
  exact (restrictEtaleCohomology_zero_value X ((SheafOfModules.toSheaf R).obj N) F e
    (moduleSheafCohomologyComparison R N 0 ((DerivedCategory.singleFunctor _ 0).map σ)) V).trans
      (congrArg (e.hom.app (op V)) (moduleSheafCohomologyComparison_zero_value R N σ (op V.object)))

end HodgeAtoms.Stack
