module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.mate_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.chartCongruences
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.mate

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

private theorem pullback_eq {U P : Scheme.{u}} (i : U ⟶ P)
    (hP₁ hP₂ : IsDeligneMumford (schemeStack P))
    (hU₁ hU₂ : IsDeligneMumford (schemeStack U))
    (cP₁ cP₂ : (etaleTopology (schemeStack P).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (cU₁ cU₂ : (etaleTopology (schemeStack U).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (wU₁ wU₂ : HasWeakSheafify (etaleTopology (schemeStack U).toSchPseudofunctor) AddCommGrpCat.{u+1})
    (bU₁ bU₂ : (etaleTopology (schemeStack U).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u+1}) :
    @Sheaf.modulePullback _ _ _ _ _ _ cP₁ cU₁ wU₁ bU₁ _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) hP₁ hU₁) =
    @Sheaf.modulePullback _ _ _ _ _ _ cP₂ cU₂ wU₂ bU₂ _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) hP₂ hU₂) := by
  have eP : hP₁ = hP₂ := Subsingleton.elim _ _
  have eU : hU₁ = hU₂ := Subsingleton.elim _ _
  have ecP : cP₁ = cP₂ := Subsingleton.elim _ _
  have ecU : cU₁ = cU₂ := Subsingleton.elim _ _
  have ewU : wU₁ = wU₂ := Subsingleton.elim _ _
  have ebU : bU₁ = bU₂ := Subsingleton.elim _ _
  subst eP eU ecP ecU ewU ebU
  rfl

private theorem adj_heq {U P : Scheme.{u}} (i : U ⟶ P)
    (hP₁ hP₂ : IsDeligneMumford (schemeStack P))
    (hU₁ hU₂ : IsDeligneMumford (schemeStack U))
    (cP₁ cP₂ : (etaleTopology (schemeStack P).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (cU₁ cU₂ : (etaleTopology (schemeStack U).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (wU₁ wU₂ : HasWeakSheafify (etaleTopology (schemeStack U).toSchPseudofunctor) AddCommGrpCat.{u+1})
    (bU₁ bU₂ : (etaleTopology (schemeStack U).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u+1}) :
    HEq
      (@Sheaf.modulePullbackDirectImageAdjunction _ _ _ _ _ _ cP₁ cU₁ wU₁ bU₁ _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap i) hP₁ hU₁))
      (@Sheaf.modulePullbackDirectImageAdjunction _ _ _ _ _ _ cP₂ cU₂ wU₂ bU₂ _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap i) hP₂ hU₂)) := by
  have eP : hP₁ = hP₂ := Subsingleton.elim _ _
  have eU : hU₁ = hU₂ := Subsingleton.elim _ _
  have ecP : cP₁ = cP₂ := Subsingleton.elim _ _
  have ecU : cU₁ = cU₂ := Subsingleton.elim _ _
  have ewU : wU₁ = wU₂ := Subsingleton.elim _ _
  have ebU : bU₁ = bU₂ := Subsingleton.elim _ _
  subst eP eU ecP ecU ewU ebU
  exact HEq.rfl

private theorem abstract_chase
    {C D E_P E_U S_U : Type (u+2)} {C0 : Type (u+1)}
    [Category.{u+1} C] [Category.{u+1} D] [Category.{u+1} E_P]
    [Category.{u+1} E_U] [Category.{u+1} S_U] [Category.{u+1} C0]
    {J : GrothendieckTopology C0}
    {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R)
    (flatP : C ⥤ E_P) (flatU : D ⥤ E_U)
    (R_g : E_U ⥤ E_P)
    (R_P : E_P ⥤ Sheaf J (Type (u+1)))
    (R_U : E_U ⥤ S_U) (R_Z : S_U ⥤ Sheaf J (Type (u+1)))
    (ZP : C ⥤ Sheaf J (Type (u+1))) (ZU : D ⥤ S_U)
    (DP : ZP ≅ flatP ⋙ R_P)
    (D_iso : R ⋙ flatP ≅ flatU ⋙ R_g)
    (β : R_U ⋙ R_Z ≅ R_g ⋙ R_P)
    (DU : ZU ≅ flatU ⋙ R_U)
    {A A' : C} {B B' : D} (a : A ⟶ A') (b : B ⟶ B')
    (m : F.obj A ⟶ B) (m' : F.obj A' ⟶ B')
    (h : F.map a ≫ m' = m ≫ b)
    (V : C0ᵒᵖ) (y : (ZP.obj A).obj.obj V) (y' : (ZP.obj A').obj.obj V)
    (hy : ConcreteCategory.hom ((ZP.map a).hom.app V) y = y')
    {lhs : (R_Z.obj (ZU.obj B)).obj.obj V}
    {lhs' : (R_Z.obj (ZU.obj B')).obj.obj V}
    (hL : lhs =
      ConcreteCategory.hom ((R_Z.map (DU.inv.app B)).hom.app V)
        (ConcreteCategory.hom ((β.inv.app (flatU.obj B)).hom.app V)
          (ConcreteCategory.hom ((R_P.map (D_iso.hom.app B)).hom.app V)
            (ConcreteCategory.hom ((R_P.map (flatP.map (adj.homEquiv A B m))).hom.app V)
              (ConcreteCategory.hom ((DP.app A).hom.hom.app V) y)))))
    (hR : lhs' =
      ConcreteCategory.hom ((R_Z.map (DU.inv.app B')).hom.app V)
        (ConcreteCategory.hom ((β.inv.app (flatU.obj B')).hom.app V)
          (ConcreteCategory.hom ((R_P.map (D_iso.hom.app B')).hom.app V)
            (ConcreteCategory.hom ((R_P.map (flatP.map (adj.homEquiv A' B' m'))).hom.app V)
              (ConcreteCategory.hom ((DP.app A').hom.hom.app V) y'))))) :
    ConcreteCategory.hom ((R_Z.map (ZU.map b)).hom.app V) lhs = lhs' := by
  subst hy hL hR
  let η : R ⋙ (flatP ⋙ R_P) ⟶ ZU ⋙ R_Z :=
    Functor.whiskerRight D_iso.hom R_P ≫ Functor.whiskerLeft flatU β.inv ≫
      Functor.whiskerRight DU.inv R_Z
  have rel := transportedMateSquare (P := ZP) (Q := ZU ⋙ R_Z) adj (flatP ⋙ R_P) DP.hom η a b m m' h
  exact congrArg (fun k : ZP.obj A ⟶ (ZU ⋙ R_Z).obj B' => ConcreteCategory.hom (k.hom.app V) y) rel

section
attribute [local irreducible]
  HodgeAtoms.Stack.inducedEtaleRingedToposMorphism
  HodgeAtoms.Stack.inducedEtaleGeometricMorphism
  HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism
  CategoryTheory.Sheaf.moduleDirectImage
  CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction

private theorem isChartModulePullbackMap_spec {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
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
    (hm : isChartModulePullbackMap i N A B rP rU m₀)
    (W : P.Opens) (s : N.val.obj (op W)) :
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
                (rP.hom.app (op W) (ULift.up s))))))) := by
  have eP : hP = algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P) := Subsingleton.elim _ _
  have eU : hU = algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U) := Subsingleton.elim _ _
  subst eP eU
  cases hβ
  subst hF
  cases hadj
  refine (hm W s).trans ?_
  refine outer_congr (zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R _ hDU B (small W) _ (eq_of_heq ?_)
  refine d_congr B W ?_ ?_
  · exact induced_eq (schemeStackMap i) _ _ _ _
  · refine mate_congr A B W ?_ ?_ ?_
    · exact induced_eq (schemeStackMap i) _ _ _ _
    · exact homEquiv_heq i A B _ _ _ _ _ cP _ cU _ wU _ bU _ m hm₀
    · exact dp_congr A W (rP.hom.app (op W) (ULift.up s))

private theorem chart_square_eval {U P : Scheme.{u}} (i : U ⟶ P)
    {N N' : P.Modules} (v : N ⟶ N')
    {A A' : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P))}
    {B B' : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))}
    (a : A ⟶ A') (b : B ⟶ B')
    (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf P A)
    (r' : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N'.val ≅ schemeEtaleZariskiModulePresheaf P A')
    (s : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (s' : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N').val ≅ schemeEtaleZariskiModulePresheaf U B')
    (hP : IsDeligneMumford (schemeStack P))
    (hU : IsDeligneMumford (schemeStack U))
    (cP : (etaleTopology (schemeStack P).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (cU : (etaleTopology (schemeStack U).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (wU : HasWeakSheafify (etaleTopology (schemeStack U).toSchPseudofunctor) AddCommGrpCat.{u+1})
    (bU : (etaleTopology (schemeStack U).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u+1})
    {F F₀ : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)) ⥤
      SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))}
    (adj : F ⊣ Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU))
    (hF₀ : F₀ = F)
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
    (m : F₀.obj A ⟶ B) (m' : F₀.obj A' ⟶ B')
    (m₀ : (Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).obj A ⟶ B)
    (m₀' : (Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).obj A' ⟶ B')
    (hm₀ : HEq m₀ m) (hm₀' : HEq m₀' m')
    (hm : isChartModulePullbackMap i N A B r s m₀)
    (hm' : isChartModulePullbackMap i N' A' B' r' s' m₀')
    (h : F₀.map a ≫ m' = m ≫ b)
    (W : P.Opens) (x : Γ(N, W))
    (hPeval : ConcreteCategory.hom
      (((Zar P ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).fst) ⋙
          sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology P))
            (forget AddCommGrpCat.{u+1}))).map a).hom.app (small W))
      (r.hom.app (op W) (ULift.up x)) =
      r'.hom.app (op W) (ULift.up (v.app W x))) :
    ConcreteCategory.hom
      (((zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R.map
        ((Zar U ⋙
          (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).fst) ⋙
            sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology U))
              (forget AddCommGrpCat.{u+1}))).map b)).hom.app (small W))
      (s.hom.app (op (i ⁻¹ᵁ W))
        (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) x))) =
      s'.hom.app (op (i ⁻¹ᵁ W))
        (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N').val.app (op W)
          (v.app W x))) := by
  subst hF₀
  exact abstract_chase
    adj
    (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
      sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1}))
    (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
      sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u+1}))
    (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU).geometric.R
    (etaleZariskiRingedToposMorphism P).geometric.R
    (etaleZariskiRingedToposMorphism U).geometric.R
    (zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R
    (Zar P ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).fst) ⋙
        sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology P))
          (forget AddCommGrpCat.{u+1})))
    (Zar U ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).fst) ⋙
        sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology U))
          (forget AddCommGrpCat.{u+1})))
    (eqToIso hDP) (eqToIso hD) β (eqToIso hDU)
    a b m m' h (small W)
    (r.hom.app (op W) (ULift.up x))
    (r'.hom.app (op W) (ULift.up (v.app W x)))
    hPeval
    (isChartModulePullbackMap_spec i N A B r s hP hU cP cU wU bU adj hF hadj hDP hDU hD β hβ m m₀ hm₀ hm W x)
    (isChartModulePullbackMap_spec i N' A' B' r' s' hP hU cP cU wU bU adj hF hadj hDP hDU hD β hβ m' m₀' hm₀' hm' W (v.app W x))

/-- A square of étale pullback maps whose source square agrees on scheme
sections commutes on the whole scheme pullback under the given models. -/
theorem chartModulePullbackMap_map {U P : Scheme.{u}} (i : U ⟶ P)
    {N N' : P.Modules} (v : N ⟶ N')
    {A A' : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P))}
    {B B' : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))}
    (a : A ⟶ A') (b : B ⟶ B')
    (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf P A)
    (r' : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N'.val ≅ schemeEtaleZariskiModulePresheaf P A')
    (s : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (s' : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N').val ≅ schemeEtaleZariskiModulePresheaf U B')
    (ha : ∀ (W : P.Opens) (x : Γ(N, W)),
      ((Zar P).map a).val.app (small W) (r.hom.app (op W) (ULift.up x)) =
        r'.hom.app (op W) (ULift.up (v.app W x))) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    let F := Sheaf.modulePullback.{u+1} _ _ g
    ∀ (m : F.obj A ⟶ B) (m' : F.obj A' ⟶ B'),
      isChartModulePullbackMap i N A B r s m →
      isChartModulePullbackMap i N' A' B' r' s' m' →
      F.map a ≫ m' = m ≫ b →
      ∀ (V : U.Opens) (x : Γ((Scheme.Modules.pullback i).obj N, V)),
        ((Zar U).map b).val.app (small V) (s.hom.app (op V) (ULift.up x)) =
          s'.hom.app (op V) (ULift.up (((Scheme.Modules.pullback i).map v).app V x)) := by
  refine fun m m' hm hm' h => ?_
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
  obtain ⟨t, ht'⟩ := chartModuleModel_descend
    (M := (Scheme.Modules.pullback i).obj N) (N := (Scheme.Modules.pullback i).obj N') b s s'
  suffices t = (Scheme.Modules.pullback i).map v by rw [← this]; exact ht'
  apply Scheme.Modules.pullback_hom_ext
  intro W x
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
  have hPeval : ConcreteCategory.hom
      (((Zar P ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).fst) ⋙
          sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology P))
            (forget AddCommGrpCat.{u+1}))).map a).hom.app (small W))
      (r.hom.app (op W) (ULift.up x)) =
      r'.hom.app (op W) (ULift.up (v.app W x)) := by
    rw [Functor.comp_map]
    exact (flat_module_map_eval ((Zar P).map a) W (r.hom.app (op W) (ULift.up x))).trans (ha W x)
  have hsq := chart_square_eval i v a b r r' s s'
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    inferInstance inferInstance inferInstance inferInstance
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))))
    (pullback_eq i _ _ _ _ _ _ _ _ _ _ _ _)
    (pullback_eq i _ _ _ _ _ _ _ _ _ _ _ _)
    (adj_heq i _ _ _ _ _ _ _ _ _ _ _ _)
    (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism P))
    (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    (Sheaf.moduleDirectImage_comp_underlying
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))))
    (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta HEq.rfl
    m m' m m' HEq.rfl HEq.rfl hm hm' h W x hPeval
  have hmid := (hQeval _).symm.trans hsq
  have hval := (ht' (i ⁻¹ᵁ W) (i.pullbackSections N W x)).symm
  rw [Scheme.Hom.pullbackSections_apply] at hval
  have out := hval.trans hmid
  rw [Scheme.Hom.pullbackSections_naturality, Scheme.Hom.pullbackSections_apply,
    Scheme.Hom.pullbackSections_apply]
  have inj := congrArg (fun z => s'.inv.app (op (i ⁻¹ᵁ W)) z) out
  have inv (z : Γ((Scheme.Modules.pullback i).obj N', i ⁻¹ᵁ W)) :
      s'.inv.app (op (i ⁻¹ᵁ W)) (s'.hom.app (op (i ⁻¹ᵁ W)) (ULift.up z)) = ULift.up z :=
    congrArg (fun k => k.app (op (i ⁻¹ᵁ W)) (ULift.up z)) s'.hom_inv_id
  exact congrArg ULift.down (((inv _).symm.trans inj).trans (inv _))

end

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullbackDirectImageAdjunction
open CategoryTheory.Sheaf
attribute [local irreducible] etaleZariskiRingedToposMorphism

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
private theorem chartMateSection_comparison {U P : Scheme.{u}} (i : U ⟶ P)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (W : P.Opens) (x : (schemeEtaleZariskiModulePresheaf P A).obj (op W)) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    ∀ c : A ⟶ (Sheaf.moduleDirectImage g).obj B,
      (ConcreteCategory.hom (((zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R.map ((eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))).inv.app B)).hom.app (small W))
        (ConcreteCategory.hom (((schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta.inv.app
          ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
            sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).obj B)).hom.app (small W))
          (ConcreteCategory.hom (((etaleZariskiRingedToposMorphism P).geometric.R.map ((eqToIso (Sheaf.moduleDirectImage_comp_underlying g)).hom.app B)).hom.app (small W))
            (ConcreteCategory.hom (((etaleZariskiRingedToposMorphism P).geometric.R.map
              ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
                sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map
                c)).hom.app (small W))
              (ConcreteCategory.hom (((eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism P))).app A).hom.hom.app (small W))
                x))))) = chartMateSection i (P := A) (Q := B) c W x := by
  intro hP hU g c
  let D := eqToIso (Sheaf.moduleDirectImage_comp_underlying g)
  let DP := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism P))
  let DU := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
  refine Eq.trans ?_ (chartMateSection_def i (P := A) (Q := B) c W x).symm
  have hd : D.hom.app B = 𝟙 _ := by ext Z y; rfl
  have hp : (DP.app A).hom = 𝟙 _ := by ext Z y; rfl
  have hu : DU.inv.app B = 𝟙 _ := by ext Z y; rfl
  unfold D at hd
  unfold DP at hp
  unfold DU at hu
  rw [hu, hd, hp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem chartPullback_mate_aux {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (cP : (etaleTopology (schemeStack P).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (cU : (etaleTopology (schemeStack U).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (wU : HasWeakSheafify (etaleTopology (schemeStack U).toSchPseudofunctor) AddCommGrpCat.{u+1})
    (bU : (etaleTopology (schemeStack U).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u+1})
    {F : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)) ⥤
      SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))}
    (adj : F ⊣ Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap i) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))))
    (hF : F = @Sheaf.modulePullback _ _ _ _ _ _ cP cU wU bU _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))))
    (hadj : HEq adj (@Sheaf.modulePullbackDirectImageAdjunction _ _ _ _ _ _ cP cU wU bU _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))))
    (m : F.obj A ⟶ B)
    (m₀ : (Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).obj A ⟶ B)
    (hm₀ : HEq m₀ m)
    (hm : isChartModulePullbackMap i N A B rP rU m₀)
    (W : P.Opens) (s : N.val.obj (op W)) :
    rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) s)) =
      chartMateSection i (P := A) (Q := B) (adj.homEquiv A B m) W
        (rP.hom.app (op W) (ULift.up s)) := by
  let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
  exact (isChartModulePullbackMap_spec i N A B rP rU
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    cP cU wU bU adj hF hadj
    (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism P))
    (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    (Sheaf.moduleDirectImage_comp_underlying g)
    (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta HEq.rfl
    m m₀ hm₀ hm W s).trans
    (chartMateSection_comparison i A B W (rP.hom.app (op W) (ULift.up s)) (adj.homEquiv A B m))

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chart pullback condition identifies the native unit on each
section with the action of its étale mate. -/
theorem chartPullback_mate_section {U P : Scheme.{u}} (i : U ⟶ P)
    (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅
      schemeEtaleZariskiModulePresheaf U B) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    ∀ m : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ B,
      isChartModulePullbackMap i N A B rP rU m →
      ∀ (W : P.Opens) (s : N.val.obj (op W)),
        rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up
          (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) s)) =
        chartMateSection i ((Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv A B m)
          W (rP.hom.app (op W) (ULift.up s)) := by
  intro hP hU g m hm W s
  exact chartPullback_mate_aux i N A B rP rU inferInstance inferInstance inferInstance inferInstance
    (Sheaf.modulePullbackDirectImageAdjunction _ _ g)
    (pullback_eq i _ _ _ _ _ _ _ _ _ _ _ _)
    (adj_heq i _ _ _ _ _ _ _ _ _ _ _ _) m m HEq.rfl hm W s

end HodgeAtoms.Stack
