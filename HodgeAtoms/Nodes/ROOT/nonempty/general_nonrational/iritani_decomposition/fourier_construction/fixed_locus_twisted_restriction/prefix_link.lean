module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_family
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
set_option cleanup.letToHave false in
/-- A family of translated values, common to every proposed loop.
A fixing of the given family realizing a loop exists exactly when its
inverse carries the original values to these translated values. -/
theorem bigJFixed_prefix_link {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {T : PrestableTheory Y n β} (m : T.CurveModel)
    {G : Over (Spec (.of ℂ))} [GrpObj G]
    {p' : St M(Y,n,β).X ⟶ St T.B} {ψ : (show St M(Y,n,β).X ⟶ St T.B from T.p) ≅ p'}
    {a : DmStackGroupAction (G := G) M(Y,n,β).X M(Y,n,β).toBase}
    {aY : DmStackGroupAction (G := G) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {hi : a.smul.vcomp p' = (pr[G,M(Y,n,β)]).vcomp p'}
    (K : TwoFiberProductActionPackage (M := M(Y,n,β)) (B := T.B) (C := T.C) T.p p' T.q ψ a hi)
    (mF : EquivariantDmStackMorphism U(T) (schemeStack Y.scheme)
      (fst(T.p,T.q).vcomp M(Y,n,β).toBase) (schemeStackMap Y.structureMap) T.theory.F K.action aY)
    {Q D : StackInGroupoids.{0}} {τ : St Q ⟶ St M(Y,n,β).X}
    (j : St Q ⟶ St GP(G,M(Y,n,β))) (ep : j ≫ pr[G,M(Y,n,β)] ≅ τ)
    {d : St Q ⟶ St D} (γ : St D ⟶ St T.B) (c : τ ≫ T.p ≅ d ≫ γ)
    (g : St Q ⟶ St (schemeStack G.left)) (hg : j.vcomp (actFst (G := G) M(Y,n,β).toBase) = g) :
    let u := whiskerLeftIso pr[G,M(Y,n,β)] ψ ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St GP(G,M(Y,n,β))) (G := St T.B)) _ _ hi.symm ≪≫ whiskerLeftIso a.smul ψ.symm
    ∃ B : ∀ (S : Scheme.{0}) (x : ob(Q,S)),
      (m.family ((ap(γ,S)).obj ((ap(d,S)).obj x))).space.left.obj ⟶ yoneda.obj Y.scheme,
      (∀ S x, bigJFixed_prefix_translates aY gen(g,Q,x)
        (m.family ((ap(γ,S)).obj ((ap(d,S)).obj x))).space.hom.hom
        (m.domainValue ((ap(τ,S)).obj x) (pt(c,S,x))) (B S x)) ∧
      ∀ η : d ≅ d,
      ((∃ ea : j ≫ a.smul ≅ τ, ∀ V x,
        F(T.p,V).map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫ F(γ,V).map (cellAt η.hom V x) =
          cellAt u.hom V (F(j,V).obj x) ≫ F(T.p,V).map (cellAt ea.hom V x) ≫ cellAt c.hom V x) ↔
      ∀ (S : Scheme.{0}) (x : ob(Q,S)), m.domainValue ((ap(τ,S)).obj x)
        (pt(c,S,x) ≫ (ap(γ,S)).map (cellAt η.inv ⟨op S⟩ x)) = B S x) := by
  intro u
  let w := (α_ j a.smul T.p) ≪≫ whiskerLeftIso j u.symm ≪≫ (α_ j pr[G,M(Y,n,β)] T.p).symm ≪≫
    whiskerRightIso ep T.p ≪≫ c
  have hw (S : Scheme.{0}) (x : ob(Q,S)) : pt(w,S,x) =
      cellAt u.inv ⟨op S⟩ ((ap(j,S)).obj x) ≫
          (ap(T.p,S)).map (pt(ep,S,x)) ≫ pt(c,S,x) := by
    change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ _ = _
    rw [Category.id_comp, Category.id_comp]
    rfl
  let B := fun (S : Scheme.{0}) (x : ob(Q,S)) =>
    m.domainValue ((ap(j ≫ a.smul,S)).obj x) (pt(w,S,x))
  refine ⟨B,?_,fun η => bigJFixed_prefix_bridge (P := GP(G,M(Y,n,β))) (j := j)
    (pr := pr[G,M(Y,n,β)]) (act := a.smul) m u ep γ c η B ?_⟩
  · refine bigJFixed_prefix_family m aY g τ (j ≫ a.smul) (d ≫ γ) c w ?_
    intro S x r
    let z := (ap(j,S)).obj x
    let b := (ap(T.p,S)).map (pt(ep,S,x)) ≫ pt(c,S,x)
    have he : m.domainValue z.snd b = m.domainValue ((ap(τ,S)).obj x) (pt(c,S,x)) :=
      (m.domainValue_lift _ _).mpr ⟨pt(ep,S,x),rfl⟩
    have hz : z.fst = (ap(g,S)).obj x := congrArg (fun f => (ap(f,S)).obj x) hg
    refine Exists.elim (bigJFixed_prefix_eval m K mF S z b r) fun y h => ?_
    refine ⟨y,h.1.trans hz,?_,?_⟩
    · erw [← he]
      exact h.2.1
    · erw [hw]
      exact h.2.2
  · intro S x
    dsimp only [B]
    rw [hw]
    rfl
end HodgeAtoms.Stack
