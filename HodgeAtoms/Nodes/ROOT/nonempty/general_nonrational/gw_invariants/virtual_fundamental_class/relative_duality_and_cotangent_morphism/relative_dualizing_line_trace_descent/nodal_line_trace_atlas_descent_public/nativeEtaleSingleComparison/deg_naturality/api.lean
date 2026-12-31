module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api

public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m

/-- Naturality of the native-to-étale single comparison in every degree `n`. -/
theorem nativeEtaleSingleComparison_naturality_deg (X : Scheme.{u}) (n : ℤ)
    {M P : X.Modules} (f : M ⟶ P) :
    ((nativeZariskiDerivedLift X ⋙
        L(etaleZariskiRingedToposMorphism X)).map
          ((DerivedCategory.singleFunctor X.Modules n).map f)) ≫
        nativeEtaleSingleComparison X n P =
      nativeEtaleSingleComparison X n M ≫
        (DerivedCategory.singleFunctor (Mod[schemeStack X]) n).map
          ((P(etaleZariskiRingedToposMorphism X)).map
            ((nativeZariskiModuleLift X).map f)) := by
  classical
  let h := private_decl% (nativeZariskiModuleLift_exact X)
  let : (nativeZariskiModuleLift X).Additive := h.1
  let : Limits.PreservesFiniteLimits (nativeZariskiModuleLift X) := h.2.1
  let : Limits.PreservesFiniteColimits (nativeZariskiModuleLift X) := h.2.2
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :=
    zariskiHasDerivedCategory X
  let φ := etaleZariskiRingedToposMorphism X
  let F := nativeZariskiModuleLift X
  have hdef : ∀ Q : X.Modules, nativeEtaleSingleComparison X n Q =
      (L(φ)).map ((F.mapDerivedCategorySingleFunctor n).hom.app Q) ≫
        ringedToposSinglePullbackComparison φ n (F.obj Q) := fun Q => rfl
  have hNat := (F.mapDerivedCategorySingleFunctor n).hom.naturality f
  have hCmp := ringedToposSinglePullbackComparison_naturality φ n (F.map f)
  simp only [Functor.comp_obj, Functor.comp_map] at hNat hCmp
  rw [hdef M, hdef P]
  change (L(φ)).map (F.mapDerivedCategory.map ((DerivedCategory.singleFunctor X.Modules n).map f)) ≫
      ((L(φ)).map ((F.mapDerivedCategorySingleFunctor n).hom.app P) ≫
        ringedToposSinglePullbackComparison φ n (F.obj P)) =
    ((L(φ)).map ((F.mapDerivedCategorySingleFunctor n).hom.app M) ≫
      ringedToposSinglePullbackComparison φ n (F.obj M)) ≫
      (DerivedCategory.singleFunctor (Mod[schemeStack X]) n).map ((P(φ)).map (F.map f))
  rw [← Category.assoc, ← Functor.map_comp, hNat, Functor.map_comp, Category.assoc, hCmp,
    ← Category.assoc]

end HodgeAtoms
