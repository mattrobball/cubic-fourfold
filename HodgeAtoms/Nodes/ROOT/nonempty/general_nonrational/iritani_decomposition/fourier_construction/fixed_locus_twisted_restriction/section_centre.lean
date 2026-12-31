module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loop.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_single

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
    {s : St Q.X ⟶ St W} (us : s ≫ l ≅ 𝟙 (St Q.X))
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (t : St W ⟶ St (schemeStack L.left))
    (g : StackOver.Hom Q M(Y,k,β)) (T : PrestableTheory Y k β)
    (V : Cell(Q.X,T.B;g.left.vcomp T.p,g.left.vcomp T.p) → Prop)

seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- The identity of the domain is the chosen specialization for a family lying in the fixed centre. -/
theorem bigJFixed_section_centre (μ : T.CurveModel)
    (h : bigJFixed_section_loops l w us aY t g T V)
    (F : Scheme.{0}) (i : F ⟶ Y.scheme)
    (hmap : ∀ z : CoGrothendieck (St Q.X),
      let w := (CoGrothendieck.map g.left).obj z
      ∃ f : (stableMapCurve Y k β).obj w ⟶ F,
        f ≫ i = ((stableMapFamily Y k β).obj w).fiber.of.obj.map ≫ pullback.fst _ _)
    (hfix : ∀ (V : Scheme.{0}) (y : ob(GP(L,YS(Y)),V)) (f : V ⟶ F),
      y.snd.down.as = f ≫ i → ((ap(aY.smul,V)).obj y).down.as = y.snd.down.as) :
    V (Iso.refl _) := by
  obtain ⟨P,hP,hv⟩ := (bigJFixed_section_loops_iff ..).mp h
  refine (hv _).mpr ⟨_,bigJFixed_family_single l w aY t g T P μ hP F i hmap hfix,?_⟩
  erw [bigJFixed_section_loop_eq]
  let d := (α_ s l (g.left.vcomp T.p)).symm ≪≫ whiskerRightIso us (g.left.vcomp T.p) ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.left.vcomp T.p)
  have he : whiskerLeftIso s ((α_ l g.left T.p).symm ≪≫ Iso.refl _ ≪≫ (α_ l g.left T.p)) =
      Iso.refl _ := by
    apply Iso.ext
    ext A x
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    erw [Category.id_comp,Category.id_comp]
  change d.symm ≪≫ _ ≪≫ d = _
  erw [he,Iso.refl_trans,Iso.symm_self_id]
end Assembly
end HodgeAtoms.Stack
