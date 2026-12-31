module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

/-- Base change for the etale realization of scheme modules: pulling a scheme
module back along `g : T' -> T` and then realizing on the small etale site of `T'`
is the etale pullback along `g` of the realization on `T`. -/
noncomputable def normalChartEtaleModulePullbackComparison {T' T : Scheme.{u}}
    (g : T' ⟶ T) :
    (Scheme.Modules.pullback g ⋙ normalChartEtaleModule T') ≅
      (normalChartEtaleModule T ⋙ Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T'))) :=
  NatIso.ofComponents
    (fun M =>
      { hom := (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T')).map
            ((asIso (nativeZariskiLift_pullback g)).inv.app M) ≫
          (Sheaf.modulePullbackCompIso.{u + 1}
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (etaleZariskiRingedToposMorphism T')).inv.app
            ((nativeZariskiModuleLift T).obj M) ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} ((schemeEtaleZariskiRingedSquare g).choose)).hom.app
            ((nativeZariskiModuleLift T).obj M) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T)
            (inducedEtaleRingedToposMorphism (schemeStackMap g)
              (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford T'))).hom.app
            ((nativeZariskiModuleLift T).obj M)
        inv := (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T)
            (inducedEtaleRingedToposMorphism (schemeStackMap g)
              (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford T'))).inv.app
            ((nativeZariskiModuleLift T).obj M) ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} ((schemeEtaleZariskiRingedSquare g).choose)).inv.app
            ((nativeZariskiModuleLift T).obj M) ≫
          (Sheaf.modulePullbackCompIso.{u + 1}
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (etaleZariskiRingedToposMorphism T')).hom.app
            ((nativeZariskiModuleLift T).obj M) ≫
          (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T')).map
            ((asIso (nativeZariskiLift_pullback g)).hom.app M)
        hom_inv_id := by simp [Category.assoc]
        inv_hom_id := by simp [Category.assoc] })
    (by
      intro M N f
      have step1 : ∀ (r : (Sheaf.modulePullback.{u + 1} _ _
            (etaleZariskiRingedToposMorphism T')).obj
            ((Sheaf.modulePullback.{u + 1} _ _
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
              ((nativeZariskiModuleLift T).obj N)) ⟶
          (Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap g)
              (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford T'))).obj
            ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T)).obj
              ((nativeZariskiModuleLift T).obj N))),
          (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T')).map
              ((nativeZariskiModuleLift T').map ((Scheme.Modules.pullback g).map f)) ≫
            (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T')).map
              ((asIso (nativeZariskiLift_pullback g)).inv.app N) ≫ r =
          (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T')).map
              ((asIso (nativeZariskiLift_pullback g)).inv.app M) ≫
            (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T')).map
              ((Sheaf.modulePullback.{u + 1} _ _
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map
                  ((nativeZariskiModuleLift T).map f)) ≫ r := by
        intro r
        rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun t => (Sheaf.modulePullback.{u + 1} _ _
          (etaleZariskiRingedToposMorphism T')).map t ≫ r)
          ((asIso (nativeZariskiLift_pullback g)).inv.naturality f)
      have step2 : ∀ (r : (Sheaf.modulePullback.{u + 1} _ _
            (Sheaf.RingedToposMorphism.comp
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (etaleZariskiRingedToposMorphism T'))).obj
            ((nativeZariskiModuleLift T).obj N) ⟶
          (Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap g)
              (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford T'))).obj
            ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T)).obj
              ((nativeZariskiModuleLift T).obj N))),
          (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T')).map
              ((Sheaf.modulePullback.{u + 1} _ _
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map
                  ((nativeZariskiModuleLift T).map f)) ≫
            (Sheaf.modulePullbackCompIso.{u + 1}
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (etaleZariskiRingedToposMorphism T')).inv.app
              ((nativeZariskiModuleLift T).obj N) ≫ r =
          (Sheaf.modulePullbackCompIso.{u + 1}
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (etaleZariskiRingedToposMorphism T')).inv.app
              ((nativeZariskiModuleLift T).obj M) ≫
            (Sheaf.modulePullback.{u + 1} _ _
              (Sheaf.RingedToposMorphism.comp
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
                (etaleZariskiRingedToposMorphism T'))).map
              ((nativeZariskiModuleLift T).map f) ≫ r := by
        intro r
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ r)
          ((Sheaf.modulePullbackCompIso.{u + 1}
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (etaleZariskiRingedToposMorphism T')).inv.naturality
            ((nativeZariskiModuleLift T).map f))
      have step3 : ∀ (r : (Sheaf.modulePullback.{u + 1} _ _
            (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T)
              (inducedEtaleRingedToposMorphism (schemeStackMap g)
                (schemeStack_isDeligneMumford T)
                (schemeStack_isDeligneMumford T')))).obj
            ((nativeZariskiModuleLift T).obj N) ⟶
          (Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap g)
              (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford T'))).obj
            ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T)).obj
              ((nativeZariskiModuleLift T).obj N))),
          (Sheaf.modulePullback.{u + 1} _ _
              (Sheaf.RingedToposMorphism.comp
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
                (etaleZariskiRingedToposMorphism T'))).map
              ((nativeZariskiModuleLift T).map f) ≫
            (Sheaf.modulePullbackTwoIso.{u + 1}
              ((schemeEtaleZariskiRingedSquare g).choose)).hom.app
              ((nativeZariskiModuleLift T).obj N) ≫ r =
          (Sheaf.modulePullbackTwoIso.{u + 1}
              ((schemeEtaleZariskiRingedSquare g).choose)).hom.app
              ((nativeZariskiModuleLift T).obj M) ≫
            (Sheaf.modulePullback.{u + 1} _ _
              (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T)
                (inducedEtaleRingedToposMorphism (schemeStackMap g)
                  (schemeStack_isDeligneMumford T)
                  (schemeStack_isDeligneMumford T')))).map
              ((nativeZariskiModuleLift T).map f) ≫ r := by
        intro r
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ r)
          ((Sheaf.modulePullbackTwoIso.{u + 1}
            ((schemeEtaleZariskiRingedSquare g).choose)).hom.naturality
            ((nativeZariskiModuleLift T).map f))
      have step4 : (Sheaf.modulePullback.{u + 1} _ _
            (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T)
              (inducedEtaleRingedToposMorphism (schemeStackMap g)
                (schemeStack_isDeligneMumford T)
                (schemeStack_isDeligneMumford T')))).map
            ((nativeZariskiModuleLift T).map f) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T)
            (inducedEtaleRingedToposMorphism (schemeStackMap g)
              (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford T'))).hom.app
            ((nativeZariskiModuleLift T).obj N) =
        (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T)
            (inducedEtaleRingedToposMorphism (schemeStackMap g)
              (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford T'))).hom.app
            ((nativeZariskiModuleLift T).obj M) ≫
          (Sheaf.modulePullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap g)
              (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford T'))).map
            ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T)).map
              ((nativeZariskiModuleLift T).map f)) :=
        (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T)
          (inducedEtaleRingedToposMorphism (schemeStackMap g)
            (schemeStack_isDeligneMumford T)
            (schemeStack_isDeligneMumford T'))).hom.naturality
          ((nativeZariskiModuleLift T).map f)
      simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
      rw [step1, step2, step3, step4])
end HodgeAtoms.Stack
