module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_lift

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
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
section Assembly
variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    {Q : StackOver (Spec (.of ℂ))} {W : StackInGroupoids.{0}}
    (l : St W ⟶ St Q.X) (w : St Q.X ⟶ St W)
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (t : St W ⟶ St (schemeStack L.left))
    (g : StackOver.Hom Q M(Y,k,β)) (T : PrestableTheory Y k β)
    (P : ((l ≫ g.left) ≫ T.p ≅ (l ≫ g.left) ≫ T.p) → Prop)

seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- The identity loop is realized on a family whose map factors through the fixed centre. -/
theorem bigJFixed_family_single (μ : T.CurveModel)
    (h : bigJFixed_family_loops l w aY t g T P)
    (F : Scheme.{0}) (i : F ⟶ Y.scheme)
    (hmap : ∀ z : CoGrothendieck (St Q.X),
      let w := (CoGrothendieck.map g.left).obj z
      ∃ f : (stableMapCurve Y k β).obj w ⟶ F,
        f ≫ i = ((stableMapFamily Y k β).obj w).fiber.of.obj.map ≫ pullback.fst _ _)
    (hfix : ∀ (V : Scheme.{0}) (y : ob(GP(L,YS(Y)),V)) (f : V ⟶ F),
      y.snd.down.as = f ≫ i → ((ap(aY.smul,V)).obj y).down.as = y.snd.down.as) :
    P (Iso.refl _) := by
  obtain ⟨Z,hz,bY,δ,ha,p',ψ,act,hi,K,mF,j,ep,hg,hh⟩ := (bigJFixed_family_loops_iff ..).mp h
  obtain ⟨ea,he⟩ := bigJFixed_prefix_single μ g K mF l j ep t δ ha hg F i hmap hfix
  let d := (l ≫ g.left) ≫ T.p
  have hw : whiskerLeftIso w (Iso.refl d) = Iso.refl _ := by
    apply Iso.ext
    ext V x
    rfl
  obtain ⟨v,hv,heq⟩ := bigJFixed_normalized_lift T.p _ _ _ _ _ _ _ _ _ _ _ he w hw
  have hi : v = Iso.refl _ := by
    apply Iso.ext
    ext V x
    have ht := congrArg (fun k => cellAt k.hom V x) heq
    change 𝟙 _ ≫ 𝟙 _ = cellAt v.hom V x ≫ 𝟙 _ at ht
    erw [Category.id_comp,Category.comp_id] at ht
    exact ht.symm
  exact hi ▸ (hh v).mpr ⟨ea,hv⟩
end Assembly
end HodgeAtoms.Stack
