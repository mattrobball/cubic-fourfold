module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import Mathlib.Tactic.CategoryTheory.Slice
public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m

/-- The native étale single comparison at degree zero is natural in the native
module: pulling a morphism back along the native realization and then applying
the comparison agrees with applying the comparison first and then the single
functor of the ordinary étale pullback of its native Zariski lift. -/
theorem nativeEtaleSingleComparison_naturality (X : Scheme.{u}) {M P : X.Modules} (f : M ⟶ P) :
    ((nativeZariskiDerivedLift X ⋙ L(etaleZariskiRingedToposMorphism X)).map
        ((DerivedCategory.singleFunctor X.Modules 0).map f)) ≫
      nativeEtaleSingleComparison X 0 P =
    nativeEtaleSingleComparison X 0 M ≫
      (DerivedCategory.singleFunctor (Mod[schemeStack X]) 0).map
        ((P(etaleZariskiRingedToposMorphism X)).map ((nativeZariskiModuleLift X).map f)) := by
  classical
  let h := private_decl% (nativeZariskiModuleLift_exact X)
  letI := h.1
  letI := h.2.1
  letI := h.2.2
  letI := zariskiHasDerivedCategory X
  have hdef : ∀ Q : X.Modules, nativeEtaleSingleComparison X 0 Q =
      (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).map
        (((nativeZariskiModuleLift X).mapDerivedCategorySingleFunctor 0).hom.app Q) ≫
        ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism X) 0
          ((nativeZariskiModuleLift X).obj Q) := fun Q => rfl
  have hdl : nativeZariskiDerivedLift X =
      (nativeZariskiModuleLift X).mapDerivedCategory := rfl
  have h2 : ∀ {A B : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)}
      (g : A ⟶ B),
      ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism X) 0 A ≫
          (DerivedCategory.singleFunctor (Mod[schemeStack X]) 0).map
            ((modulePullback _ _ (etaleZariskiRingedToposMorphism X)).map g) =
      (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).map
          ((DerivedCategory.singleFunctor _ 0).map g) ≫
        ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism X) 0 B := by
    intro A B g
    letI : (modulePullback _ _ (etaleZariskiRingedToposMorphism X)).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
        (etaleZariskiRingedToposMorphism X)).choose
    have hn1 := (DerivedCategory.singleFunctorIsoCompQ
      (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
      0).hom.naturality g
    have hn2 := (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison _ _
      (etaleZariskiRingedToposMorphism X)).naturality
      ((CochainComplex.singleFunctor _ 0).map g)
    have hn3 := (HomologicalComplex.singleMapHomologicalComplex
      (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism X)) (ComplexShape.up ℤ) 0).hom.naturality g
    have hn4 := (DerivedCategory.singleFunctorIsoCompQ
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) 0).inv.naturality
      ((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism X)).map g)
    simp only [Functor.comp_obj, Functor.comp_map] at hn1 hn3 hn4
    simp only [ringedToposSinglePullbackComparison, derivedSingleCochainComparison,
      Category.assoc]
    slice_rhs 1 2 => rw [← Functor.map_comp, hn1]
    slice_rhs 1 1 => rw [Functor.map_comp, ← Functor.comp_map]
    slice_rhs 2 3 => rw [hn2]
    slice_rhs 3 4 => rw [Functor.comp_map, ← Functor.map_comp, hn3]
    slice_rhs 3 4 => rw [Functor.map_comp]
    slice_rhs 4 5 => rw [hn4]
  have h1 := ((nativeZariskiModuleLift X).mapDerivedCategorySingleFunctor 0).hom.naturality f
  simp only [Functor.comp_obj, Functor.comp_map] at h1
  rw [hdef M, hdef P]
  calc (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).map
          ((nativeZariskiModuleLift X).mapDerivedCategory.map
            ((DerivedCategory.singleFunctor X.Modules 0).map f)) ≫
        ((ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).map
          (((nativeZariskiModuleLift X).mapDerivedCategorySingleFunctor 0).hom.app P) ≫
          ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism X) 0
            ((nativeZariskiModuleLift X).obj P))
      = (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).map
          ((nativeZariskiModuleLift X).mapDerivedCategory.map
              ((DerivedCategory.singleFunctor X.Modules 0).map f) ≫
            ((nativeZariskiModuleLift X).mapDerivedCategorySingleFunctor 0).hom.app P) ≫
        ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism X) 0
          ((nativeZariskiModuleLift X).obj P) := by
        simp [Category.assoc]
    _ = (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).map
          (((nativeZariskiModuleLift X).mapDerivedCategorySingleFunctor 0).hom.app M ≫
            (DerivedCategory.singleFunctor _ 0).map ((nativeZariskiModuleLift X).map f)) ≫
        ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism X) 0
          ((nativeZariskiModuleLift X).obj P) := by
        rw [h1]
    _ = (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).map
          (((nativeZariskiModuleLift X).mapDerivedCategorySingleFunctor 0).hom.app M) ≫
        (ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism X) 0
            ((nativeZariskiModuleLift X).obj M) ≫
          (DerivedCategory.singleFunctor (Mod[schemeStack X]) 0).map
            ((modulePullback _ _ (etaleZariskiRingedToposMorphism X)).map
              ((nativeZariskiModuleLift X).map f))) := by
        rw [Functor.map_comp, Category.assoc, ← h2 ((nativeZariskiModuleLift X).map f)]
    _ = ((ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).map
          (((nativeZariskiModuleLift X).mapDerivedCategorySingleFunctor 0).hom.app M) ≫
        ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism X) 0
          ((nativeZariskiModuleLift X).obj M)) ≫
      (DerivedCategory.singleFunctor (Mod[schemeStack X]) 0).map
        ((modulePullback _ _ (etaleZariskiRingedToposMorphism X)).map
          ((nativeZariskiModuleLift X).map f)) := by
        rw [Category.assoc]

end HodgeAtoms
