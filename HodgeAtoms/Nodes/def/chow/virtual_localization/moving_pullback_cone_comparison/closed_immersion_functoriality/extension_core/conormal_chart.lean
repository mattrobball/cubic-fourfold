module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_conormal_end_square_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open HodgeAtoms.SchemeEtaleZariski
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "EtRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor

seal structureSheafCommRing inducedEtaleRingedToposMorphism in
/-- The normalized global conormal map restricts to the chart conormal
end by a map carrying each kernel class to the class of its image. -/
theorem coneSpecialization_conormalChart {W M : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hM : IsDeligneMumford M)
    (w : StackInGroupoids.Hom W M) (I : RelativeDmCotangentPresentation w)
    {U T : Scheme.{0}} (i : U ⟶ T)
    (u : StackInGroupoids.Hom (schemeStack U) W) (t : StackInGroupoids.Hom (schemeStack T) M)
    (γ : (show (schemeStack U).toSchPseudofunctor ⟶ W.toSchPseudofunctor from u) ≫ w ≅
      (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from schemeStackMap i) ≫ t)
    (I' : RelativeDmCotangentPresentation (schemeStackMap i))
    (N : DifferentialStackModules (schemeStack U))
    (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U N) :
    let hT := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let D := DifferentialStackModules W
    let D' := DifferentialStackModules (schemeStack U)
    let gi := inducedEtaleRingedToposMorphism w hM hW
    let gi' := inducedEtaleRingedToposMorphism (schemeStackMap i) hT hU
    let gt := inducedEtaleRingedToposMorphism t hM hT
    let gu := inducedEtaleRingedToposMorphism u hW hU
    let e_ring := (ringedToposIsoSymm (etaleRingedToposCompositionIso w u hM hW hU)).trans
        ((etaleRingedToposTwoCellIso hM hU γ).trans
          (etaleRingedToposCompositionIso t (schemeStackMap i) hM hT hU))
    let base := Sheaf.RingedToposMorphism.squareBaseRingMap gi gi' gt gu e_ring
    let S := DerivedCategory.singleFunctor D (-1)
    let Q := cotangentKernelInQuotientRing.{1} gi.structureMap
    let Q' := cotangentKernelInQuotientRing.{1} gi'.structureMap
    ∀ (b₀ : I.cotangentObject hW hM.isAlgebraicStack ⟶ S.obj (dmConormalModule w hM hW))
      (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} gi.structureMap)) ≅
        ((DerivedCategory.singleFunctor D 0).obj Q)⟦(1 : ℤ)⟧)
      (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (I'.cotangentObject hU hT.isAlgebraicStack) ≅ ((DerivedCategory.singleFunctor D' 0).obj N)⟦(1 : ℤ)⟧),
      isCotangentConormalTruncation.{1} gi.structureMap e →
      b₀ ≫ S.map (eqToHom (dmConormalModule_def w hM hW)) =
        (dmCotangentPresentationIso hW hM w I).inv ≫
          eqToHom (dmEtaleCotangentComplex_eq w hW hM) ≫ conormalTruncationMap e →
      isChartConormalEnd i I' N r closed →
      let A := (Sheaf.ringedInverseImage gi'.geometric).obj (EtRing T)
      let inverseImage : Sheaf.RingedToposMorphism (EtRing T) A := ⟨gi'.geometric, 𝟙 A⟩
      let F := Sheaf.modulePullback.{1} _ _ inverseImage
      let G := Sheaf.modulePullback.{1} _ _ gi'
      let IE := (normalChartEtaleModule T).obj i.ker.sheaf
      let K := cotangentKernelInSourceRing.{1} gi'.structureMap
      ∃ (rT : uliftModulePresheaf.{1} T.ringCatSheaf.obj i.ker.sheaf.val ≅ schemeEtaleZariskiModulePresheaf T IE)
        (k : F.obj IE ≅ K) (m : G.obj IE ⟶ Q') (c : Q' ≅ N)
        (cb : (Sheaf.modulePullback.{1} _ _ gu).obj Q ⟶ Q'),
        isChartEtaleModuleComparison T i.ker.sheaf IE rT (𝟙 _) ∧
        isChartCotangentKernelComparison i k ∧ isChartConormalModuleMap i k m ∧
        isChartModulePullbackMap i i.ker.sheaf IE N rT r (m ≫ c.hom) ∧
        (∀ (V : AlgebraicSpaceEtaleObject W.toSchPseudofunctor)
            (U_ : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)
            (p : (gu.geometric.L.obj ((presheafToSheaf (etaleTopology W.toSchPseudofunctor)
                (Type 1)).obj (yoneda.obj V))).obj.obj (op U_))
            (s : (cotangentKernelInSourceRing.{1} gi.structureMap).val.obj (op V))
            (s' : (cotangentKernelInSourceRing.{1} gi'.structureMap).val.obj (op U_)),
            cotangentKernelSectionValue gi'.structureMap s' =
                cotangentPulledBackRingSections gu.geometric base.1 p (cotangentKernelSectionValue gi.structureMap s) →
              (cb.val.app (op U_)).hom (modulePullbackPointValue gu Q p (cotangentKernelSectionClass gi.structureMap s)) =
                cotangentKernelSectionClass gi'.structureMap s') ∧
        (RelativeDmCotangentDescent hW hU hM.isAlgebraicStack hT.isAlgebraicStack w (schemeStackMap i)
            u t γ I I').val ≫ conormalTruncationMap closed =
          (dmStackDerivedPullback u hW hU).map b₀ ≫
            ringedToposSinglePullbackComparison gu (-1) (dmConormalModule w hM hW) ≫
            (DerivedCategory.singleFunctor D' (-1)).map
              ((Sheaf.modulePullback.{1} _ _ gu).map (eqToHom (dmConormalModule_def w hM hW)) ≫ cb ≫ c.hom) := by
  intro hT hU D D' gi gi' gt gu e_ring base S Q Q' b₀ e closed he hb hc A inverseImage F G IE K
  obtain ⟨rT,k,m,c,e',hr,hk,hm,hp,he',hcl⟩ := (isChartConormalEnd_iff i I' N r closed).mp hc
  have hd := dmCotangentPresentationIso_descent hW hM hU hT γ I I'
  rw [ringedToposCotangentBaseChange_def] at hd
  let d := (RelativeDmCotangentDescent hW hU hM.isAlgebraicStack hT.isAlgebraicStack w
    (schemeStackMap i) u t γ I I').val
  let l := dmCotangentPresentationIso hW hM w I
  let κ := (eqToIso (dmConormalModule_def w hM hW)).symm
  let τ := DerivedCategory.TStructure.t (C := D)
  let J := DerivedCategory.singleFunctor D 0
  let a := (τ.truncGE (-1)).mapIso l.symm ≪≫ e ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (J.mapIso κ)
  have ha : a.hom = (τ.truncGE (-1)).map l.inv ≫ e.hom ≫ (J.map κ.hom)⟦(1 : ℤ)⟧' := rfl
  have hu := conormalTruncationMap_of_iso e a l.inv κ.hom ha
  have hu' : conormalTruncationMap a = b₀ := by
    rw [hu]
    apply (cancel_mono (S.map κ.inv)).mp
    refine Eq.trans ?_ hb.symm
    change (l.inv ≫ conormalTruncationMap e ≫ S.map κ.hom) ≫ S.map κ.inv =
      l.inv ≫ 𝟙 _ ≫ conormalTruncationMap e
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
        S.map_id, Category.comp_id, Category.id_comp]
  obtain ⟨cb,hsec,hsq⟩ := exists_conormalEnd_baseChange
    (A := (Sheaf.ringedInverseImage gi.geometric).obj (structureSheafCommRing M.toSchPseudofunctor))
    (B := structureSheafCommRing W.toSchPseudofunctor)
    (A' := (Sheaf.ringedInverseImage gi'.geometric).obj (EtRing T))
    (B' := EtRing U)
    gi.structureMap gi'.structureMap gu base.1 base.2 l (schemeCotangentPresentationIso i I')
    d hd (closed := a) (closed' := closed) he he' κ c ha hcl
  rw [hu'] at hsq
  exact ⟨rT,k,m,c,cb,hr,hk,hm,hp,hsec,hsq⟩

end HodgeAtoms
