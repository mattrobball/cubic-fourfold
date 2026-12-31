module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_frame
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_subterminal_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_zariski_direct_image_isQuasicoherent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)

/-- On the full open, the identity chart section of a function is the
étale realization of its ordinary Zariski section. -/
theorem bigJFixed_open_scalar (U : Scheme.{0}) (x : Γ(U, ⊤)) :
    let V := IdAt U
    let A := OpenAt U ⊤
    let F := (schemeStack U).toSchPseudofunctor
    let s := (toSheafify (etaleTopology F) (structurePresheaf F)).app (op V)
      ((representedGlobalSectionsEvaluation U).symm x)
    ∀ l : A ⟶ V, (structureSheafCommRing F).obj.map l.op s =
      ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism U)).hom.app
        (op (AsSmall.equiv.functor.obj (⊤ : U.Opens)))).hom (ULift.up x) := by
  intro V A F s l
  let W := (⊤ : U.Opens)
  have hφ : l.φ.hom = yoneda.map W.ι := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro y
    have he := (l.α T y).hom.eq.symm
    change l.φ.hom.app T y = (show T.unop ⟶ W.toScheme from y) ≫ W.ι ≫ 𝟙 U at he
    rw [Category.comp_id] at he
    exact he
  let η := toSheafify (etaleTopology F) (structurePresheaf F)
  have hnat := ConcreteCategory.congr_hom (η.naturality l.op)
    ((representedGlobalSectionsEvaluation U).symm x)
  rw [Sheaf.moduleDirectImageRingMap_def]
  refine hnat.symm.trans (Eq.trans ?_ (etaleZariskiStructureMapOnOpens U ⊤ x).symm)
  refine congrArg (η.app (op A)) ?_
  refine Eq.trans ?_ (representedGlobalSectionsEvaluation_transport U W.toScheme W.ι x)
  exact congrArg (fun k => globalFunctionsMap k ((representedGlobalSectionsEvaluation U).symm x)) hφ
end HodgeAtoms
