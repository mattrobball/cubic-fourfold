module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_invariant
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

seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- A stable map through the pointwise fixed locus admits a fixing
over any parameter whose induced loop on its marked domain is the identity. -/
theorem bigJFixed_prefix_single {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {T : PrestableTheory Y n β} (m : T.CurveModel) {Q : StackOver (Spec (.of ℂ))}
    (g : StackOver.Hom Q M(Y,n,β))
    {G : Over (Spec (.of ℂ))} [GrpObj G]
    {p' : St M(Y,n,β).X ⟶ St T.B} {ψ : (show St M(Y,n,β).X ⟶ St T.B from T.p) ≅ p'}
    {a : DmStackGroupAction (G := G) M(Y,n,β).X M(Y,n,β).toBase}
    {bY : DmStackGroupAction (G := G) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {hi : a.smul.vcomp p' = (pr[G,M(Y,n,β)]).vcomp p'}
    (K : TwoFiberProductActionPackage (M := M(Y,n,β)) (B := T.B) (C := T.C) T.p p' T.q ψ a hi)
    (mF : EquivariantDmStackMorphism U(T) (schemeStack Y.scheme)
      (fst(T.p,T.q).vcomp M(Y,n,β).toBase) (schemeStackMap Y.structureMap) T.theory.F K.action bY)
    {W : StackInGroupoids.{0}} (l : St W ⟶ St Q.X)
    (j : St W ⟶ St GP(G,M(Y,n,β))) (ep : j ≫ pr[G,M(Y,n,β)] ≅ l ≫ g.left)
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    {aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t : St W ⟶ St (schemeStack L.left)) (δ : G ⟶ L)
    (ha : bY.smul = (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    (hg : (j.vcomp (actFst (G := G) M(Y,n,β).toBase)).vcomp (schemeStackMap δ.left) = t)
    (F : Scheme.{0}) (i : F ⟶ Y.scheme)
    (hmap : ∀ z : CoGrothendieck (St Q.X),
      let w := (CoGrothendieck.map g.left).obj z
      ∃ f : (stableMapCurve Y n β).obj w ⟶ F,
        f ≫ i = ((stableMapFamily Y n β).obj w).fiber.of.obj.map ≫ pullback.fst _ _)
    (hfix : ∀ (V : Scheme.{0}) (y : ob(GP(L,YS(Y)),V)) (f : V ⟶ F),
      y.snd.down.as = f ≫ i → ((ap(aY.smul,V)).obj y).down.as = y.snd.down.as) :
    let u := whiskerLeftIso pr[G,M(Y,n,β)] ψ ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St GP(G,M(Y,n,β))) (G := St T.B)) _ _ hi.symm ≪≫ whiskerLeftIso a.smul ψ.symm
    let d := (l ≫ g.left) ≫ T.p
    ∃ ea : j ≫ a.smul ≅ l ≫ g.left, bigJFixed_domain_loop T.p pr[G,M(Y,n,β)] a.smul u j
      (l ≫ g.left) ep ea d (𝟙 _) (Bicategory.rightUnitor d).symm (Iso.refl d) := by
  intro u d
  refine Exists.elim (bigJFixed_prefix_link (D := T.B) (d := d) m K mF j ep
    (𝟙 _) (Bicategory.rightUnitor d).symm _ rfl) fun B h => ?_
  refine (exists_congr fun ea => bigJFixed_domain_loop_iff T.p pr[G,M(Y,n,β)] a.smul u j
    (l ≫ g.left) ep ea d (𝟙 _) (Bicategory.rightUnitor d).symm (Iso.refl d)).mpr ((h.2 (Iso.refl d)).mpr ?_)
  intro S x
  have ht := bigJFixed_prefix_change (Q := W) δ ha hg x (h.1 S x)
  let z := CoGrothendieck.mk S ((ap(l,S)).obj x)
  let w := (CoGrothendieck.map g.left).obj z
  obtain ⟨f,hf⟩ := hmap z
  let b := pt((Bicategory.rightUnitor d).symm,S,x)
  have := T.B.isGroupoid S
  have hv := bigJFixed_prefix_invariant ht i
    ((m.familyMap (inv b)).hom ≫ (m.total w).hom ≫ yoneda.map f) (by
      unfold PrestableTheory.CurveModel.domainValue
      erw [Category.assoc, Category.assoc, ← yoneda.map_comp, hf]
      rfl) hfix
  change m.domainValue ((ap(l ≫ g.left,S)).obj x) (b ≫ 𝟙 _) = _
  erw [Category.comp_id]
  exact hv
end HodgeAtoms.Stack
