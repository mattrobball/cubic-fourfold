module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointRange
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
/-!
# The étale kernel of a square-zero thickening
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

/-- The pullback of the inclusion of the defining ideal is zero. -/
theorem pullback_map_ker_sheafι_zero {U P : Scheme.{u}} (i : U ⟶ P) :
    (Scheme.Modules.pullback i).map i.ker.sheafι = 0 := by
  have h : IsZero (i.ker.comap i).sheaf := by
    rw [Scheme.Hom.comap_ker_self]
    exact Scheme.IdealSheafData.isZero_sheaf_bot
  apply (cancel_mono (Scheme.Modules.pullbackObjUnitIso i).hom).mp
  rw [← Scheme.IdealSheafData.pullbackSheafHom_sheafι, h.eq_of_src (i.ker.comap i).sheafι 0,
    comp_zero, zero_comp]

/-- Realization commutes with pullback, so the pulled-back inclusion still vanishes. -/
theorem chartEtale_ker_pullback_zero {U P : Scheme.{u}} (i : U ⟶ P) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    (modulePullback _ _ g).map ((normalChartEtaleModule P).map i.ker.sheafι) = 0 := by
  intro g
  have := (nativeZariskiModuleLift_exact U).1
  have := modulePullback_additive _ _ (etaleZariskiRingedToposMorphism U)
  have h : (normalChartEtaleModule U).Additive := by
    unfold normalChartEtaleModule
    infer_instance
  let e := normalChartEtaleModulePullbackComparison i
  apply (cancel_epi (e.hom.app i.ker.sheaf)).mp
  refine (e.hom.naturality i.ker.sheafι).symm.trans ?_
  rw [Functor.comp_map, pullback_map_ker_sheafι_zero, Functor.map_zero, zero_comp, comp_zero]

/-- Ambient ideal sections vanish after evaluation on the closed source. -/
theorem chartAmbientIdeal_point_zero {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    let j := (normalChartEtaleModule P).map i.ker.sheafι ≫ (chartRealizationUnitIso P).hom
    ∀ (V : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)
      (p : (g.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj V))).obj.obj (op W))
      (x : ((normalChartEtaleModule P).obj i.ker.sheaf).val.obj (op V)),
      cotangentPulledBackRingSections g.geometric g.structureMap p (j.val.app (op V) x) = 0 := by
  intro g j V W p x
  let := modulePullbackMonoidal (EtaleRing P) (EtaleRing U) g
  have h : (modulePullback _ _ g).map j = 0 := by
    unfold j
    rw [Functor.map_comp, chartEtale_ker_pullback_zero i, zero_comp]
  refine (modulePullback_toUnit_point g j p x).symm.trans ?_
  rw [h, zero_comp]
  rfl

end HodgeAtoms.Stack
