module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.mate_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.chartCongruences
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

namespace HodgeAtoms.Stack

open ChartCongruences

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

attribute [local irreducible]
  HodgeAtoms.Stack.inducedEtaleRingedToposMorphism
  HodgeAtoms.Stack.inducedEtaleGeometricMorphism
  HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism
  CategoryTheory.Sheaf.moduleDirectImage
  CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction

theorem isChartModulePullbackMap_of_spec {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (hP : IsDeligneMumford (schemeStack P))
    (hU : IsDeligneMumford (schemeStack U))
    (cP : (etaleTopology (schemeStack P).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (cU : (etaleTopology (schemeStack U).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (wU : HasWeakSheafify (etaleTopology (schemeStack U).toSchPseudofunctor) AddCommGrpCat.{u+1})
    (bU : (etaleTopology (schemeStack U).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u+1})
    {F : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)) ⥤
      SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))}
    (adj : F ⊣ Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU))
    (hF : F = @Sheaf.modulePullback _ _ _ _ _ _ cP cU wU bU _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU))
    (hadj : HEq adj (@Sheaf.modulePullbackDirectImageAdjunction _ _ _ _ _ _ cP cU wU bU _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU)))
    (hDP :
      Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P) ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).fst) ⋙
          sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology P))
            (forget AddCommGrpCat.{u+1})) =
      (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
        sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})) ⋙
        (etaleZariskiRingedToposMorphism P).geometric.R)
    (hDU :
      Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U) ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).fst) ⋙
          sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology U))
            (forget AddCommGrpCat.{u+1})) =
      (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
        sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})) ⋙
        (etaleZariskiRingedToposMorphism U).geometric.R)
    (hD :
      Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU) ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
          sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})) =
      (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
        sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})) ⋙
        (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU).geometric.R)
    (β :
      (etaleZariskiRingedToposMorphism U).geometric.R ⋙
          (zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R ≅
        (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU).geometric.R ⋙
          (etaleZariskiRingedToposMorphism P).geometric.R)
    (hβ : HEq β (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta)
    (m : F.obj A ⟶ B)
    (m₀ : (Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).obj A ⟶ B)
    (hm₀ : HEq m₀ m)
    (h : ∀ (W : P.Opens) (s : N.val.obj (op W)),
    rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) s)) =
      (ConcreteCategory.hom (((zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R.map ((eqToIso hDU).inv.app B)).hom.app (small W))
        (ConcreteCategory.hom ((β.inv.app
          ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
            sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).obj B)).hom.app (small W))
          (ConcreteCategory.hom (((etaleZariskiRingedToposMorphism P).geometric.R.map ((eqToIso hD).hom.app B)).hom.app (small W))
            (ConcreteCategory.hom (((etaleZariskiRingedToposMorphism P).geometric.R.map
              ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
                sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map
                (adj.homEquiv A B m))).hom.app (small W))
              (ConcreteCategory.hom (((eqToIso hDP).app A).hom.hom.app (small W))
                (rP.hom.app (op W) (ULift.up s)))))))) :
    isChartModulePullbackMap i N A B rP rU m₀ := by
  have eP : hP = algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P) := Subsingleton.elim _ _
  have eU : hU = algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U) := Subsingleton.elim _ _
  subst eP eU
  cases hβ
  subst hF
  cases hadj
  unfold isChartModulePullbackMap
  refine fun W s => (h W s).trans (Eq.symm ?_)
  refine outer_congr (zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R _ hDU B (small W) _ (eq_of_heq ?_)
  refine d_congr B W ?_ ?_
  · exact induced_eq (schemeStackMap i) _ _ _ _
  · refine mate_congr A B W ?_ ?_ ?_
    · exact induced_eq (schemeStackMap i) _ _ _ _
    · exact homEquiv_heq i A B _ _ _ _ _ cP _ cU _ wU _ bU _ m hm₀
    · exact dp_congr A W (rP.hom.app (op W) (ULift.up s))

end HodgeAtoms.Stack
