module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_direct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_loop.api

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
/-- A normalized automorphism giving the pointwise target translations is realized by a fixing cell of the specified action. -/
theorem bigJFixed_family_of_translates (μ : T.CurveModel)
    (h : bigJFixed_family_loops l w aY t g T P) :
    let τ := l ≫ g.left
    let d := τ ≫ T.p
    ∀ η : d ≅ d, whiskerLeftIso w η = Iso.refl _ →
      (∀ S x, bigJFixed_prefix_translates aY gen(t,W,x) (μ.family ((ap(d,S)).obj x)).space.hom.hom
        (μ.domainValue ((ap(τ,S)).obj x) (𝟙 _))
        (μ.domainValue ((ap(τ,S)).obj x) (cellAt η.inv ⟨op S⟩ x))) →
      P η := by
  intro τ d η hw ht
  obtain ⟨Z,hz,bY,δ,ha,p',ψ,act,hi,K,mF,j,ep,hg,hh⟩ := (bigJFixed_family_loops_iff ..).mp h
  refine Exists.elim (bigJFixed_prefix_link (D := T.B) (d := d) μ K mF j ep
    (𝟙 _) (Bicategory.rightUnitor d).symm _ rfl) fun B hB => ?_
  have he := (hB.2 η).mpr (by
    intro S x
    have hx := bigJFixed_prefix_change (Q := W) δ ha hg x (hB.1 S x)
    have he := bigJFixed_prefix_restrict hx (ht S x) (𝟙 _) (Category.id_comp _) (Category.id_comp _).symm
    change μ.domainValue ((ap(τ,S)).obj x) (𝟙 _ ≫ cellAt η.inv ⟨op S⟩ x) = _
    erw [Category.id_comp,he,Category.id_comp])
  obtain ⟨ea,he⟩ := he
  apply (hh η).mpr
  refine ⟨ea,(bigJFixed_normalized_loop_iff ..).mpr ⟨hw,?_⟩⟩
  let u := whiskerLeftIso pr[Z,M(Y,k,β)] ψ ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St GP(Z,M(Y,k,β))) (G := St T.B)) _ _ hi.symm ≪≫ whiskerLeftIso act.smul ψ.symm
  obtain ⟨v,hv⟩ := bigJFixed_domain_direct T.p _ _ u j τ ep ea
  have e := (hv d (𝟙 _) (Bicategory.rightUnitor d).symm η).mp ((bigJFixed_domain_loop_iff ..).mpr he)
  have ev : v = η := by
    apply Iso.ext
    ext V x
    have ht := congrArg (fun k => cellAt k.hom V x) e
    change 𝟙 _ ≫ cellAt η.hom V x = cellAt v.hom V x ≫ 𝟙 _ at ht
    erw [Category.id_comp,Category.comp_id] at ht
    exact ht.symm
  rw [ev] at hv
  exact @hv
end Assembly
end HodgeAtoms.Stack
