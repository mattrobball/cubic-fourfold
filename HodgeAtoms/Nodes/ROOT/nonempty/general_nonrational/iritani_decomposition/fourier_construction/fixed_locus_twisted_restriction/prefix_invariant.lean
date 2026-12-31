module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_change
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

/-- A map factoring through the pointwise fixed locus agrees with
any of its translations, also over nonconstant group parameters. -/
theorem bigJFixed_prefix_invariant {Y : SmoothProjectiveComplexVariety}
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    {aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {S : Scheme.{0}} {g : ∀ V : Scheme.{0}, (V ⟶ S) → ob(schemeStack L.left,V)}
    {X : SchemePresheaf.{0}} {p : X ⟶ yoneda.obj S} {A B : X ⟶ yoneda.obj Y.scheme}
    (h : bigJFixed_prefix_translates aY g p A B) {F : Scheme.{0}} (i : F ⟶ Y.scheme)
    (v : X ⟶ yoneda.obj F) (hv : v ≫ yoneda.map i = A)
    (hfix : ∀ (V : Scheme.{0}) (y : ob(GP(L,YS(Y)),V)) (f : V ⟶ F),
      y.snd.down.as = f ≫ i → ((ap(aY.smul,V)).obj y).down.as = y.snd.down.as) : A = B := by
  apply hom_ext_yoneda
  intro V k
  let t := yoneda.preimage (k ≫ p)
  obtain ⟨y,_,ha,hb⟩ := (bigJFixed_prefix_translates_iff _ _ _ _ _).mp h V t k
    (yoneda.map_preimage _).symm
  have he : y.snd.down.as = yoneda.preimage (k ≫ v) ≫ i := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, Category.assoc, hv, ha]
  rw [ha,hb,hfix V y _ he]
end HodgeAtoms.Stack
