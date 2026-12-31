module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap.mate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.chartCongruences
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.mate_square
public noncomputable section
open HodgeAtoms.Stack.ChartCongruences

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

/-- A postcomposed left adjoint map acts by the transported coefficient
morphism on the section computed by its mate. -/
theorem chartNormalized_mate_naturality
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
    {A : C} {B B' : D} (b : B ⟶ B') (m : F.obj A ⟶ B)
    (V : C0ᵒᵖ) (y : (ZP.obj A).obj.obj V)
    {lhs : (R_Z.obj (ZU.obj B)).obj.obj V}
    {lhs' : (R_Z.obj (ZU.obj B')).obj.obj V}
    (hL : lhs =
      ConcreteCategory.hom ((R_Z.map (DU.inv.app B)).hom.app V)
        (ConcreteCategory.hom ((β.inv.app (flatU.obj B)).hom.app V)
          (ConcreteCategory.hom ((R_P.map (D_iso.hom.app B)).hom.app V)
            (ConcreteCategory.hom ((R_P.map (flatP.map (adj.homEquiv A B m))).hom.app V)
              (ConcreteCategory.hom ((DP.app A).hom.hom.app V) y)))))
    (hb : ConcreteCategory.hom ((R_Z.map (ZU.map b)).hom.app V) lhs = lhs') :
    lhs' =
      ConcreteCategory.hom ((R_Z.map (DU.inv.app B')).hom.app V)
        (ConcreteCategory.hom ((β.inv.app (flatU.obj B')).hom.app V)
          (ConcreteCategory.hom ((R_P.map (D_iso.hom.app B')).hom.app V)
            (ConcreteCategory.hom ((R_P.map (flatP.map (adj.homEquiv A B' (m ≫ b)))).hom.app V)
              (ConcreteCategory.hom ((DP.app A).hom.hom.app V) y)))) := by
  subst lhs' lhs
  let η : R ⋙ (flatP ⋙ R_P) ⟶ ZU ⋙ R_Z :=
    Functor.whiskerRight D_iso.hom R_P ≫ Functor.whiskerLeft flatU β.inv ≫
      Functor.whiskerRight DU.inv R_Z
  have rel := transportedMateSquare (P := ZP) (Q := ZU ⋙ R_Z) adj (flatP ⋙ R_P) DP.hom η
    (𝟙 A) b m (m ≫ b) (by rw [F.map_id, Category.id_comp])
  rw [ZP.map_id, Category.id_comp] at rel
  exact congrArg (fun k => k.hom.app V y) rel

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  etaleZariskiRingedToposMorphism Sheaf.moduleDirectImage Sheaf.modulePullbackDirectImageAdjunction
/-- The comparison with the pullback unit can be tested with any equal
choices of adjunction and of underlying sheaf identifications. -/
theorem chartNormalized_unit_iff {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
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
    : isChartModulePullbackMap i N A B rP rU m₀ ↔
    ∀ (W : P.Opens) (s : N.val.obj (op W)),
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
  refine forall_congr' fun W => forall_congr' fun s => ?_
  apply iff_of_eq
  apply congrArg (Eq _)
  refine outer_congr (zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R _ hDU B (small W) _ (eq_of_heq ?_)
  refine d_congr B W ?_ ?_
  · exact induced_eq (schemeStackMap i) _ _ _ _
  · refine mate_congr A B W ?_ ?_ ?_
    · exact induced_eq (schemeStackMap i) _ _ _ _
    · exact homEquiv_heq i A B _ _ _ _ _ cP _ cU _ wU _ bU _ m hm₀
    · exact dp_congr A W (rP.hom.app (op W) (ULift.up s))

/-- Compute the new mate on a lifted pullback unit using the given action of the coefficient map. -/
theorem chartNormalized_section_postcomp {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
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
    (B' : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (r' : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B')
    (b : B ⟶ B') (hm : isChartModulePullbackMap i N A B rP rU m₀)
    (W : P.Opens) (x : N.val.obj (op W))
    (hQ : ConcreteCategory.hom (((zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R.map
        ((Zar U ⋙
          (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).fst) ⋙
            sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology U))
              (forget AddCommGrpCat.{u+1}))).map b)).hom.app (small W))
      (rU.hom.app (op (i ⁻¹ᵁ W))
        (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) x))) =
      r'.hom.app (op (i ⁻¹ᵁ W))
        (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) x))) :
    r'.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) x)) =
      (ConcreteCategory.hom (((zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R.map ((eqToIso hDU).inv.app B')).hom.app (small W))
        (ConcreteCategory.hom ((β.inv.app
          ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
            sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).obj B')).hom.app (small W))
          (ConcreteCategory.hom (((etaleZariskiRingedToposMorphism P).geometric.R.map ((eqToIso hD).hom.app B')).hom.app (small W))
            (ConcreteCategory.hom (((etaleZariskiRingedToposMorphism P).geometric.R.map
              ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
                sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map
                (adj.homEquiv A B' (m ≫ b)))).hom.app (small W))
              (ConcreteCategory.hom (((eqToIso hDP).app A).hom.hom.app (small W))
                (rP.hom.app (op W) (ULift.up x))))))) := by
  exact chartNormalized_mate_naturality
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
    b m (small W) (rP.hom.app (op W) (ULift.up x))
    ((chartNormalized_unit_iff i N A B rP rU hP hU cP cU wU bU adj hF hadj hDP hDU hD β hβ
      m m₀ hm₀).mp hm W x) hQ

end HodgeAtoms.Stack
