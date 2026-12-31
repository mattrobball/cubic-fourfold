module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.module_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.restrict_boundary.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.api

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

/-- The degree-one chart comparison of a module boundary is a sheaf
boundary, with the underlying section determined on each scheme chart. -/
theorem dmCohomClass_one_chart (X : AlgSpace.{u}) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let J := schemeObjectSite S
    let K := etaleTopology S
    let r := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    let R := r.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K
    letI : R.Additive := R.additive_of_preserves_binary_products
    ∀ (B : Sheaf K RingCat.{u + 1}) [HasDerivedCategory.{w} (SheafOfModules.{u+1} B)]
      [HasExt.{w} (SheafOfModules.{u+1} B)]
      {E : ShortComplex (SheafOfModules.{u+1} B)} (hE : E.ShortExact)
      {D : ShortComplex (Sheaf J AddCommGrpCat.{u+1})} (hD : D.ShortExact)
      (φ : (E.map (SheafOfModules.toSheaf B)).map R ⟶ D)
      (σ : SheafOfModules.unit B ⟶ E.X₃),
    let T := DerivedCategory.singleFunctor (SheafOfModules.{u+1} B) 0
    let t := ((DerivedCategory.singleFunctors (SheafOfModules.{u+1} B)).shiftIso
      (1 : ℤ) (-1) 0 (by decide)).hom.app E.X₁
    ∃ q : Sheaf.H D.X₃ 0,
      Sheaf.H.map φ.τ₁ 1 (restrictEtaleCohomologyToSchemeCharts X _ 1
        (moduleSheafCohomologyComparison B E.X₁ 1 ((T.map σ ≫ hE.singleδ) ≫ t))) =
        Sheaf.H.δ hD 0 1 rfl q ∧
      ∀ V : InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun Q : SchemeChartEtaleObjectData S => Q.object),
        D.X₃.ΓRes (op V) (HodgeAtoms.PseudoTorsor.hZeroEquivGamma.{u+1,u+1,u+1,u+1} D.X₃ q) =
          φ.τ₃.hom.app (op V) (σ.val.app (op V.object) (1 : B.obj.obj (op V.object))) := by
  refine fun B hB he E hE D hD φ σ => ?_
  refine ⟨Sheaf.H.map φ.τ₃ 0 (restrictEtaleCohomologyToSchemeCharts X _ 0
    (moduleSheafCohomologyComparison B E.X₃ 0 ((DerivedCategory.singleFunctor _ 0).map σ))), ?_, ?_⟩
  · rw [moduleSheafCohomologyComparison_boundary B hE σ]
    exact restrictEtaleCohomology_boundary X (hE.map_of_exact (SheafOfModules.toSheaf B)) hD φ _
  · exact dmCohomClass_zero_chart X D.X₃ B E.X₃ φ.τ₃ _ σ rfl

end HodgeAtoms.Stack
