module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_restriction
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D[" X "]" => schemeStack_isDeligneMumford X
local notation "Z[" X "]" => normalChartEtaleModule X
local notation "P[" f "]" => Scheme.Modules.pullback f
local notation "C[" f "]" => bigJFixed_pullback_comparison f
local notation "U[" f "," X "," Y "]" => dmModulePullback (schemeStackMap f) D[Y] D[X]

open MonoidalCategory
attribute [local instance] smallEtaleHasDerivedCategory
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
set_option cleanup.letToHave false in
theorem seidelChartRestriction {M U : StackInGroupoids.{0}} {V Y : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    {π : St U ⟶ St M} {F : St U ⟶ St (schemeStack Y)}
    {g : St (schemeStack S) ⟶ St M} {f : St (schemeStack V) ⟶ St U}
    (t : V ⟶ S) (c : V ⟶ Y) (η : @Iso _ Pseudofunctor.StrongTrans.homCategory (schemeStackMap c) (f ≫ F))
    (μ : f ≫ π ≅ schemeStackMap t ≫ g) (hg : Subsingleton (g ⟶ g))
    (hi : Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor = schemeStackMap (𝟙 S))
    {K : DerivedCategory (DifferentialStackModules (schemeStack Y))}
    {A : DifferentialStackModules (schemeStack Y)} (q : K ⟶ dmDegreeZero A)
    {E : DerivedCategory (DifferentialStackModules M)}
    (k : (dmStackDerivedPullback F D[Y] hU).obj K ⟶ (dmStackDerivedPullback π hM hU).obj E)
    (u : U[c,V,Y].obj A ⟶ Z[V].obj (𝟙_ V.Modules)) :
    let N := Z[S].obj (𝟙_ (S).Modules)
    let B := dmDegreeZero N
    let e := (dmDerivedPullbackCompIso π f hM hU D[V]).symm ≪≫
      dmEtaleDerivedTwoMorphism hM D[V] μ ≪≫ dmDerivedPullbackCompIso g (schemeStackMap t) hM D[S] D[V]
    let G := dmStackDerivedPullback g hM D[S]
    let P := dmStackDerivedPullback f hU D[V]
    let T := dmStackDerivedPullback (schemeStackMap t) D[S] D[V]
    Function.Bijective (fun x : G.obj E ⟶ B => (P.map k ≫ e.hom.app E) ≫ T.map x) →
    ∃ x : G.obj E ⟶ B,
      ∀ (z : S ⟶ V) (_ : 𝟙 S = z ≫ t)
        (_ : schemeStackMap (𝟙 S) = (schemeStackMap z).vcomp (schemeStackMap t))
        (j : StackInGroupoids.Hom (schemeStack S) (schemeStack Y))
        (hj : j = (schemeStackMap z).vcomp (schemeStackMap c))
        (σ : St M ⟶ St U) (ev : St M ⟶ St (schemeStack Y)) (r : σ ≫ π ≅ 𝟙 _)
        (θ : ev ≅ σ ≫ F) (_ : g ≫ σ ≅ schemeStackMap z ≫ f) (δ : @Iso _ Pseudofunctor.StrongTrans.homCategory j (g ≫ ev)),
      let J := (dmDerivedPullbackIdentityIso M hM).symm.app
        ((dmStackDerivedPullback ev D[Y] hM).obj K) ≪≫
        ((dmDerivedPullbackCompIso ev (𝟙 (St M)) D[Y] hM hM).app K).symm ≪≫
        (dmEtaleDerivedTwoMorphism D[Y] hM (Bicategory.leftUnitor ev ≪≫ θ)).app K ≪≫
        (dmDerivedPullbackCompIso F σ D[Y] hU hM).app K
      let Dp := dmEtaleDerivedTwoMorphism D[Y] D[S] δ ≪≫ dmDerivedPullbackCompIso ev g D[Y] hM D[S]
      let n := (dmDerivedPullbackCompIso π σ hM hU hM).symm ≪≫
        dmEtaleDerivedTwoMorphism hM hM r ≪≫ dmDerivedPullbackIdentityIso M hM
      let d := (dmModulePullbackCongr D[Y] D[S] hj).hom.app A ≫
        (dmModulePullbackComp (schemeStackMap z) (schemeStackMap c) D[S] D[V] D[Y]).inv.app A ≫
          U[z,S,V].map u ≫ C[z].inv.app (𝟙_ V.Modules) ≫
            Z[S].map (Scheme.Modules.pullbackObjUnitIso z).hom
      Dp.hom.app K ≫ G.map (J.hom ≫ (dmStackDerivedPullback σ hU hM).map k ≫ n.hom.app E) ≫ x =
        (dmStackDerivedPullback j D[Y] D[S]).map q ≫ dmDegreeZeroPullback j D[Y] D[S] A ≫
          (DerivedCategory.singleFunctor _ 0).map d := by
  intro N B e G P T h
  obtain ⟨w,o,hw⟩ := seidelCurveRestriction t c hi q u
  let b := dmEtaleDerivedTwoMorphism D[Y] D[V] η ≪≫ dmDerivedPullbackCompIso F f D[Y] hU D[V]
  obtain ⟨x,hx⟩ := h.surjective (b.inv.app K ≫ w)
  refine ⟨x ≫ o.hom, ?_⟩
  intro z hz he j hj σ ev r θ α δ J Dp n d
  let β : 𝟙 (St (schemeStack S)) ≅ schemeStackMap z ≫ schemeStackMap t :=
    eqToIso hi ≪≫ eqToIso he
  have hr := seidelMarkedRestriction hM hU D[S] D[V] D[Y] θ α η δ (eqToIso hj)
    r β μ hg K k x w hx
  have ha := congrArg (fun v => v ≫ o.hom) hr
  simp only [Category.assoc] at ha
  exact ha.trans (hw z hz he j hj)
end HodgeAtoms
