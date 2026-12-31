module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothChartOpens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothChartCells
public noncomputable section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "ER" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "η[" i "," X "," Y "]" => inducedEtaleRingedToposMorphism
  (schemeStackMap i) (SDM X) (SDM Y)
local notation "pb[" i "," X "," Y "]" => Sheaf.modulePullback _ _ η[i,X,Y]
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

@[blueprint "HodgeAtoms.Stack.CotangentLocal.smoothChart_onOpens"]
theorem smoothChart_onOpens {P P' U U' : Scheme.{u}}
    (i : U ⟶ P) (i' : U' ⟶ P') (r : U' ⟶ U) (q : P' ⟶ P)
    (sq : i' ≫ q = r ≫ i)
    (e : (schemeStackMap r ≫ schemeStackMap i :
      (schemeStack U').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) ≅
      schemeStackMap i' ≫ schemeStackMap q)
    (M : SheafOfModules.{u+1} (ringCatSheaf (ER P))) (M' : SheafOfModules.{u+1} (ringCatSheaf (ER P'))) (G : SheafOfModules.{u+1} (ringCatSheaf (ER U))) (G' : SheafOfModules.{u+1} (ringCatSheaf (ER U')))
    (Ω : P.Modules) (Ω' : P'.Modules) (dΩ : (Scheme.Modules.pullback q).obj Ω ⟶ Ω')
    (a : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf P M)
    (a' : uliftModulePresheaf.{u+1} P'.ringCatSheaf.obj Ω'.val ≅ schemeEtaleZariskiModulePresheaf P' M')
    (c : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj Ω).val ≅
      schemeEtaleZariskiModulePresheaf U G)
    (c' : uliftModulePresheaf.{u+1} U'.ringCatSheaf.obj ((Scheme.Modules.pullback i').obj Ω').val ≅
      schemeEtaleZariskiModulePresheaf U' G')
    (p : (pb[i,P,U]).obj M ⟶ G) (p' : (pb[i',P',U']).obj M' ⟶ G')
    (b : (pb[q,P,P']).obj M ⟶ M') (t : (pb[r,U,U']).obj G ⟶ G')
    (hp : isChartModulePullbackMap i Ω M G a c p)
    (hp' : isChartModulePullbackMap i' Ω' M' G' a' c' p')
    (hb : ∀ (W : P.Opens) (x : Γ(Ω, W)),
      a'.hom.app (op (q ⁻¹ᵁ W)) (ULift.up (dΩ.app _ (q.pullbackSections Ω W x))) =
        chartMateSection q ((modulePullbackDirectImageAdjunction _ _ η[q,P,P']).homEquiv _ _ b)
          W (a.hom.app (op W) (ULift.up x)))
    (ht :
    let δ := (ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap i)
      (schemeStackMap r) (SDM P) (SDM U) (SDM U'))).trans
      ((etaleRingedToposTwoCellIso (SDM P) (SDM U') e).trans
        (etaleRingedToposCompositionIso (schemeStackMap q) (schemeStackMap i')
          (SDM P) (SDM P') (SDM U')))
    (modulePullbackCompIso η[q,P,P'] η[i',P',U']).inv.app M ≫
      (modulePullbackTwoIso δ).inv.app M ≫
      (modulePullbackCompIso η[i,P,U] η[r,U,U']).hom.app M ≫
      (pb[r,U,U']).map p ≫ t = (pb[i',P',U']).map b ≫ p') :
    let d := (Scheme.Modules.pullbackComp r i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr sq.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i' q).inv.app Ω ≫ (Scheme.Modules.pullback i').map dΩ
    ∀ (W : U.Opens) (x : Γ((Scheme.Modules.pullback i).obj Ω, W)),
      c'.hom.app (op (r ⁻¹ᵁ W)) (ULift.up (d.app _ (r.pullbackSections _ W x))) =
        chartMateSection r ((modulePullbackDirectImageAdjunction _ _ η[r,U,U']).homEquiv _ _ t)
          W (c.hom.app (op W) (ULift.up x)) := by
  have hs := smoothChart_cellSquare i i' r q sq e M G' ((pb[r,U,U']).map p ≫ t)
    ((pb[i',P',U']).map b ≫ p') ht
  have hx := chartPullbackModels_of_cells_opens i r q i' sq.symm M G G' M' p t b p' hs
    Ω Ω' dΩ a c a' c' hp hp' hb
  with_reducible exact hx

private theorem smoothChart_solve {C : Type*} [Category C] {A B D E F T : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F)
    [IsIso a] [IsIso b] [IsIso c] [IsIso d] (k : F ⟶ T) (w : A ⟶ T)
    (h : ∀ t : F ⟶ T, a ≫ b ≫ c ≫ d ≫ t = w → k = t) :
    a ≫ b ≫ c ≫ d ≫ k = w := by
  let t := inv d ≫ inv c ≫ inv b ≫ inv a ≫ w
  have ht : a ≫ b ≫ c ≫ d ≫ t = w := by simp [t]
  rw [h t ht]
  exact ht

@[blueprint "HodgeAtoms.Stack.CotangentLocal.smoothChart_fromModels"]
theorem smoothChart_fromModels {P P' U U' : Scheme.{u}}
    (i : U ⟶ P) (i' : U' ⟶ P') (r : U' ⟶ U) (q : P' ⟶ P)
    (sq : i' ≫ q = r ≫ i)
    (e : (schemeStackMap r ≫ schemeStackMap i :
      (schemeStack U').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) ≅
      schemeStackMap i' ≫ schemeStackMap q)
    (M : SheafOfModules.{u+1} (ringCatSheaf (ER P))) (M' : SheafOfModules.{u+1} (ringCatSheaf (ER P'))) (G : SheafOfModules.{u+1} (ringCatSheaf (ER U))) (G' : SheafOfModules.{u+1} (ringCatSheaf (ER U')))
    (Ω : P.Modules) (Ω' : P'.Modules) (dΩ : (Scheme.Modules.pullback q).obj Ω ⟶ Ω')
    (a : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf P M)
    (a' : uliftModulePresheaf.{u+1} P'.ringCatSheaf.obj Ω'.val ≅ schemeEtaleZariskiModulePresheaf P' M')
    (c : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj Ω).val ≅
      schemeEtaleZariskiModulePresheaf U G)
    (c' : uliftModulePresheaf.{u+1} U'.ringCatSheaf.obj ((Scheme.Modules.pullback i').obj Ω').val ≅
      schemeEtaleZariskiModulePresheaf U' G')
    (p : (pb[i,P,U]).obj M ⟶ G) (p' : (pb[i',P',U']).obj M' ⟶ G')
    (b : (pb[q,P,P']).obj M ⟶ M') (k : (pb[r,U,U']).obj G ⟶ G')
    (hp : isChartModulePullbackMap i Ω M G a c p)
    (hp' : isChartModulePullbackMap i' Ω' M' G' a' c' p')
    (hb : ∀ (W : P.Opens) (x : Γ(Ω, W)),
      a'.hom.app (op (q ⁻¹ᵁ W)) (ULift.up (dΩ.app _ (q.pullbackSections Ω W x))) =
        chartMateSection q ((modulePullbackDirectImageAdjunction _ _ η[q,P,P']).homEquiv _ _ b)
          W (a.hom.app (op W) (ULift.up x)))
    (hi : IsIso p)
    (hu : ∀ t : (pb[r,U,U']).obj G ⟶ G',
      (let d := (Scheme.Modules.pullbackComp r i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr sq.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp i' q).inv.app Ω ≫ (Scheme.Modules.pullback i').map dΩ
      ∀ (W : U.Opens) (x : Γ((Scheme.Modules.pullback i).obj Ω, W)),
        c'.hom.app (op (r ⁻¹ᵁ W)) (ULift.up (d.app _ (r.pullbackSections _ W x))) =
        chartMateSection r ((modulePullbackDirectImageAdjunction _ _ η[r,U,U']).homEquiv _ _ t)
          W (c.hom.app (op W) (ULift.up x))) → k = t) :
    let δ := (ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap i)
      (schemeStackMap r) (SDM P) (SDM U) (SDM U'))).trans
      ((etaleRingedToposTwoCellIso (SDM P) (SDM U') e).trans
        (etaleRingedToposCompositionIso (schemeStackMap q) (schemeStackMap i')
          (SDM P) (SDM P') (SDM U')))
    (modulePullbackCompIso η[q,P,P'] η[i',P',U']).inv.app M ≫
      (modulePullbackTwoIso δ).inv.app M ≫
      (modulePullbackCompIso η[i,P,U] η[r,U,U']).hom.app M ≫
      (pb[r,U,U']).map p ≫ k = (pb[i',P',U']).map b ≫ p' := by
  dsimp only
  refine smoothChart_solve _ _ _ _ k _ ?_
  intro t ht
  apply hu t
  exact smoothChart_onOpens i i' r q sq e M M' G G' Ω Ω' dΩ a a' c c' p p' b t hp hp' hb ht

end HodgeAtoms.Stack.CotangentLocal
