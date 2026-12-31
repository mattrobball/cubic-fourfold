module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_act
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_translates.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_lift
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
/-- The target action relation on all sections of a family implies
the translation formula on every test point of its total space. -/
theorem bigJFixed_prefix_family {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {T : PrestableTheory Y n β} (m : T.CurveModel)
    {G : Over (Spec (.of ℂ))} [GrpObj G]
    (aY : DmStackGroupAction (G := G) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    {Q : StackInGroupoids.{0}} (g : St Q ⟶ St (schemeStack G.left))
    (x x' : St Q ⟶ St M(Y,n,β).X) (d : St Q ⟶ St T.B)
    (c : x ≫ T.p ≅ d) (c' : x' ≫ T.p ≅ d)
    (hs : ∀ (S : Scheme.{0}) (z : ob(Q,S)) (r : SplitEpi (m.family ((ap(d,S)).obj z)).space.hom),
      ∃ y : ob(GP(G,YS(Y)),S), y.fst = (ap(g,S)).obj z ∧
        r.section_.hom ≫ m.domainValue ((ap(x,S)).obj z) (pt(c,S,z)) = yoneda.map y.snd.down.as ∧
        r.section_.hom ≫ m.domainValue ((ap(x',S)).obj z) (pt(c',S,z)) =
          yoneda.map ((ap(aY.smul,S)).obj y).down.as)
    (S : Scheme.{0}) (z : ob(Q,S)) :
    bigJFixed_prefix_translates aY gen(g,Q,z) (m.family ((ap(d,S)).obj z)).space.hom.hom
      (m.domainValue ((ap(x,S)).obj z) (pt(c,S,z)))
      (m.domainValue ((ap(x',S)).obj z) (pt(c',S,z))) := by
  apply (bigJFixed_prefix_translates_iff _ _ _ _ _).mpr
  intro V t k hk
  obtain ⟨r,hA,hB⟩ := bigJFixed_prefix_test (d.vcomp m.b) (Y := Y.scheme)
    (fun w => m.domainValue ((ap(x,w.base)).obj w.fiber) (pt(c,w.base,w.fiber)))
    (fun w => m.domainValue ((ap(x',w.base)).obj w.fiber) (pt(c',w.base,w.fiber)))
    (fun f => bigJFixed_prefix_natural m x d c f)
    (fun f => bigJFixed_prefix_natural m x' d c' f)
    (CoGrothendieck.mk S z) t k hk
  obtain ⟨y,hy,ha,hb⟩ := hs V (((St Q).map t.op.toLoc).toFunctor.obj z) r
  exact ⟨y,hy,hA.trans ha,hB.trans hb⟩
end HodgeAtoms.Stack
