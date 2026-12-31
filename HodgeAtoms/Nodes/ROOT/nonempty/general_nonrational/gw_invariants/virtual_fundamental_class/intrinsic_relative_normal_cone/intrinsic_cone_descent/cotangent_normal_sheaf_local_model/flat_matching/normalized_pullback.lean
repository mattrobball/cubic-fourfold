module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_pullback.api
public noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.SchemeEtaleZariski

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  etaleZariskiRingedToposMorphism Sheaf.moduleDirectImage Sheaf.modulePullbackDirectImageAdjunction
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition preserves the pullback comparison when the target
map carries the prescribed sections to the new ones. -/
theorem chartNormalized_pullback {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (m : (Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).obj A ⟶ B)
    (B' : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (r' : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B')
    (b : B ⟶ B') (hm : isChartModulePullbackMap i N A B rP rU m)
    (hb : ∀ (V : U.Opens) (x : ((Scheme.Modules.pullback i).obj N).val.obj (op V)),
      (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).map b).val.app
        (op (AsSmall.equiv.functor.obj V))).hom (rU.hom.app (op V) (ULift.up x)) =
        r'.hom.app (op V) (ULift.up x)) :
    isChartModulePullbackMap i N A B' rP r' (m ≫ b) := by

  have flat_module_map_eval : ∀ {X : Scheme.{u}}
      {M N0 : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).fst)}
      (φ : M ⟶ N0) (V : X.Opens) (y : M.val.obj (op (AsSmall.equiv.functor.obj V))),
      ConcreteCategory.hom
        ((((SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).fst) ⋙
          sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X))
            (forget AddCommGrpCat.{u+1})).map φ).hom.app (small V))) y =
        ConcreteCategory.hom (φ.val.app (small V)) y :=
    fun _ _ _ => rfl
  have zariski_lifted_map_eval : ∀ (W : P.Opens)
      {F0 G0 : Sheaf
        (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology U)) (Type (u+1))}
      (φ : F0 ⟶ G0),
      (((zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R.map φ).hom.app (small W)) =
        φ.hom.app (small ((TopologicalSpace.Opens.map i.base).obj W)) :=
    fun _ {_ _} _ => rfl
  apply (chartNormalized_unit_iff i N A B' rP r'
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    inferInstance inferInstance inferInstance inferInstance
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))))
    rfl HEq.rfl
    (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism P))
    (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    (Sheaf.moduleDirectImage_comp_underlying
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))))
    (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta HEq.rfl (m ≫ b) (m ≫ b) HEq.rfl).mpr
  refine fun W s => ?_
  have hQeval : ∀ (y : ((zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R.obj
        ((Zar U ⋙
          (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).fst) ⋙
            sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology U))
              (forget AddCommGrpCat.{u+1}))).obj B)).obj.obj (small W)),
      ConcreteCategory.hom
        (((zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R.map
          ((Zar U ⋙
            (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).fst) ⋙
              sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology U))
                (forget AddCommGrpCat.{u+1}))).map b)).hom.app (small W)) y =
        ConcreteCategory.hom (((Zar U).map b).val.app (small (i ⁻¹ᵁ W))) y := by
    intro y
    rw [zariski_lifted_map_eval W, Functor.comp_map]
    exact flat_module_map_eval ((Zar U).map b) (i ⁻¹ᵁ W) y

  let V := (TopologicalSpace.Opens.map i.base).obj W
  let x := ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) s
  exact chartNormalized_section_postcomp i N A B rP rU
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    inferInstance inferInstance inferInstance inferInstance
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))))
    rfl HEq.rfl
    (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism P))
    (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    (Sheaf.moduleDirectImage_comp_underlying
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))))
    (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta HEq.rfl m m HEq.rfl B' r' b hm W s ((hQeval _).trans (hb V x))

end HodgeAtoms.Stack
