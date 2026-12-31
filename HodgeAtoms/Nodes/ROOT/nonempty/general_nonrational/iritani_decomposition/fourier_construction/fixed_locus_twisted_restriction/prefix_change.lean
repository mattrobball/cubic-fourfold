module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_specialize
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "U(" T ")" => twoFibreProductStack (PrestableTheory.p T) (PrestableTheory.q T)

open CategoryTheory.Bicategory MonoidalCategory
local notation "pr[" G "," Z "]" => groupSchemeActionProjectionPseudofunctor G Z
local notation "GP(" G "," Z ")" => (groupSchemeActionProduct G Z).X
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "YS(" Y ")" => (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y), schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver (Spec (.of ℂ)))

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "gen(" g "," Q "," r ")" => (fun (V : Scheme.{0}) t =>
  (ap(g,V)).obj (((St Q).map (Quiver.Hom.op t).toLoc).toFunctor.obj r))
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- A family translated by a restricted action is also translated
by the original action at the image of the variable group point. -/
theorem bigJFixed_prefix_change {Y : SmoothProjectiveComplexVariety}
    {G L : Over (Spec (.of ℂ))} [GrpObj G] [GrpObj L]
    {a : DmStackGroupAction (G := G) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (δ : G ⟶ L) (ha : a.smul = (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    {Q : StackInGroupoids.{0}} {g : St Q ⟶ St (schemeStack G.left)}
    {t : St Q ⟶ St (schemeStack L.left)} (hg : g.vcomp (schemeStackMap δ.left) = t)
    {S : Scheme.{0}} (x : ob(Q,S))
    {X : SchemePresheaf.{0}} {p : X ⟶ yoneda.obj S} {A B : X ⟶ yoneda.obj Y.scheme}
    (h : bigJFixed_prefix_translates a gen(g,Q,x) p A B) :
    bigJFixed_prefix_translates aY gen(t,Q,x) p A B := by
  apply (bigJFixed_prefix_translates_iff _ _ _ _ _).mpr
  intro V b k hk
  obtain ⟨y,hy,he,hf⟩ := (bigJFixed_prefix_translates_iff _ _ _ _ _).mp h V b k hk
  let u := groupSchemeActionProductChangeGroup δ YS(Y)
  let z := (ap(u,V)).obj y
  have hz : z.fst = (ap(schemeStackMap δ.left,V)).obj y.fst :=
    congrArg (fun f => (ap(f,V)).obj y) (groupSchemeActionProductChangeGroup_fst δ YS(Y))
  have hd : z.snd = y.snd :=
    congrArg (fun f => (ap(f,V)).obj y) (groupSchemeActionProductChangeGroup_snd δ YS(Y))
  refine ⟨z,?_,?_,?_⟩
  · subst t
    exact hz.trans (congrArg (ap(schemeStackMap δ.left,V)).obj hy)
  · rw [hd]
    exact he
  · erw [ha] at hf
    exact hf
end HodgeAtoms.Stack
