module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.descend


public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

universe u

set_option quotPrecheck false

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)


/-- A morphism of étale modules with prescribed realizations induces
a morphism of the corresponding scheme modules on every open. -/
theorem chartModuleModel_descend {U : Scheme.{u}} {M N : U.Modules}
    {B B' : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))}
    (b : B ⟶ B')
    (s : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj M.val ≅ schemeEtaleZariskiModulePresheaf U B)
    (s' : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf U B') :
    ∃ t : M ⟶ N, ∀ (V : U.Opens) (x : Γ(M, V)),
      ((Zar U).map b).val.app (small V) (s.hom.app (op V) (ULift.up x)) =
        s'.hom.app (op V) (ULift.up (t.app V x)) := by
  obtain ⟨w, hw⟩ := schemeEtaleZariskiModulePresheafMap b
  obtain ⟨t, ht⟩ := uliftModulePresheaf_descend (M := M) (N := N) (s.hom ≫ w ≫ s'.inv)
  refine ⟨t, fun V x => ?_⟩
  refine (hw V (s.hom.app (op V) (ULift.up x))).symm.trans ?_
  refine Eq.trans ?_ (congrArg (s'.hom.app (op V)) (ht V x))
  have h : s.hom ≫ w = (s.hom ≫ w ≫ s'.inv) ≫ s'.hom := by
    rw [Category.assoc, Category.assoc, s'.inv_hom_id, Category.comp_id]
  exact congrArg (fun k => k.app (op V) (ULift.up x)) h

end HodgeAtoms.Stack
