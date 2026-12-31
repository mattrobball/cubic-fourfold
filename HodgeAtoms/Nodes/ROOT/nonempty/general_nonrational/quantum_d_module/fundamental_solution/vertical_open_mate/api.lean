module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_differential_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_section
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f
local notation "P[" f ", " A ", " B "]" => dmModulePullback (S[f]) (D[B]) (D[A])
set_option quotPrecheck false in
local notation "K[" f ", " A ", " B "]" =>
  sheafDifferentialPair (inducedEtaleRingedToposMorphism (S[f]) (D[B]) (D[A])).structureMap
set_option quotPrecheck false in
local notation "R[" A ", " W ", " x "]" =>
  (toSheafify (etaleTopology (schemeStack A).toSchPseudofunctor)
    (structurePresheaf (schemeStack A).toSchPseudofunctor)).app (op ((opensEtaleObjects A).obj W))
      ((representedGlobalSectionsEvaluation (Scheme.Opens.toScheme W)).symm
        ((A).restrictFunctorΓ.inv.app (op W) x))

variable {U V : Scheme.{0}} (g : V ⟶ U)

/-- At the point of the change-of-site square over an open, pullback on
the structure sheaf acts by the ordinary restriction of functions. -/
theorem schemeOpenDifferential_point (W : U.Opens) (x : Γ(U, W)) :
    let G := inducedEtaleRingedToposMorphism (S[g]) (D[U]) (D[V])
    cotangentPulledBackRingSections G.geometric G.structureMap
      (exists_chartPullbackPoint g W).choose (R[U, W, x]) =
      R[V, (g ⁻¹ᵁ W), (g.app W x)] := by
  intro G
  have h := chartPullbackPoint_ring g W (exists_chartPullbackPoint g W).choose
    (exists_chartPullbackPoint g W).choose_spec x
  refine Eq.trans ?_ (etaleZariskiStructureMapOnOpens V (g ⁻¹ᵁ W) (g.app W x))
  refine Eq.trans ?_ h
  exact congrArg (cotangentPulledBackRingSections G.geometric G.structureMap
    (exists_chartPullbackPoint g W).choose) (etaleZariskiStructureMapOnOpens U W x).symm

/-- On an open the direct-image comparison of the change-of-site square evaluates
a section at the canonical inverse-image point. -/
theorem schemeOpenDirectImage_eval (W : U.Opens)
    (M : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (N : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))
    (m : M ⟶ (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism (S[g]) (D[U]) (D[V]))).obj N)
    (y : M.val.obj (op ((opensEtaleObjects U).obj W))) :
    let G := inducedEtaleRingedToposMorphism (S[g]) (D[U]) (D[V])
    let Z := zariskiLiftedRingedToposMorphism.{0,1} g
    let e := etaleZariskiRingedToposMorphism U
    let e' := etaleZariskiRingedToposMorphism V
    let b :=
      ((Sheaf.moduleDirectImageCompIso e G) ≪≫
        Sheaf.moduleDirectImageTwoIso (schemeEtaleZariskiRingedSquare g).choose ≪≫
        (Sheaf.moduleDirectImageCompIso Z e').symm).hom.app N
    let F := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) ⋙ sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor)
    (forget AddCommGrpCat.{1})).obj N
    ((Sheaf.moduleDirectImage e).map m ≫ b).val.app (op (AsSmall.equiv.functor.obj W)) y =
      evaluateDirectImageSection (F := F) G.geometric (exists_chartPullbackPoint g W).choose
        (m.val.app (op ((opensEtaleObjects U).obj W)) y) := by
  intro G Z e e' b F
  let W' := op ((AsSmall.equiv : U.Opens ≌ AsSmall.{1} U.Opens).functor.obj W)
  have h := Sheaf.moduleDirectImage_map_app e m W' y
  refine (congrArg (fun v => b.val.app W' v) h).trans ?_
  exact (exists_chartPullbackPoint g W).choose_spec F
    (m.val.app (op ((opensEtaleObjects U).obj W)) y)

end HodgeAtoms.Stack
