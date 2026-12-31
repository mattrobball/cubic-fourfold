module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_section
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

/-- Translation of a map of a family over a scheme by a group element
evaluated after each base change, tested on all points of the family. -/
def bigJFixed_prefix_translates {Y : SmoothProjectiveComplexVariety}
    {G : Over (Spec (.of ℂ))} [GrpObj G]
    (aY : DmStackGroupAction (G := G) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    {S : Scheme.{0}} (g : ∀ V : Scheme.{0}, (V ⟶ S) → ob(schemeStack G.left,V))
    {X : SchemePresheaf.{0}} (p : X ⟶ yoneda.obj S) (A B : X ⟶ yoneda.obj Y.scheme) : Prop :=
  ∀ (V : Scheme.{0}) (t : V ⟶ S) (k : yoneda.obj V ⟶ X), k ≫ p = yoneda.map t →
    ∃ y : ob(GP(G,YS(Y)),V), y.fst = g V t ∧ k ≫ A = yoneda.map y.snd.down.as ∧
      k ≫ B = yoneda.map ((ap(aY.smul,V)).obj y).down.as

/-- Translation commutes with restriction along any morphism over
the test scheme on which the original maps agree. -/
theorem bigJFixed_prefix_restrict {Y : SmoothProjectiveComplexVariety}
    {G : Over (Spec (.of ℂ))} [GrpObj G]
    {aY : DmStackGroupAction (G := G) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {S : Scheme.{0}} {g : ∀ V : Scheme.{0}, (V ⟶ S) → ob(schemeStack G.left,V)}
    {X : SchemePresheaf.{0}} {p : X ⟶ yoneda.obj S} {A B : X ⟶ yoneda.obj Y.scheme}
    {X' : SchemePresheaf.{0}} {p' : X' ⟶ yoneda.obj S} {A' B' : X' ⟶ yoneda.obj Y.scheme}
    (h : bigJFixed_prefix_translates aY g p A B)
    (h' : bigJFixed_prefix_translates aY g p' A' B')
    (l : X' ⟶ X) (hp : l ≫ p = p') (ha : A' = l ≫ A) : B' = l ≫ B := by
  apply hom_ext_yoneda
  intro V k
  let t := yoneda.preimage (k ≫ p')
  have ht : k ≫ p' = yoneda.map t := (yoneda.map_preimage _).symm
  obtain ⟨y,hy,h₁,h₂⟩ := h V t (k ≫ l) (by rw [Category.assoc,hp,ht])
  obtain ⟨z,hz,h₁',h₂'⟩ := h' V t k ht
  have eq : z.snd.down.as = y.snd.down.as := by
    apply yoneda.map_injective
    rw [← h₁', ← h₁, ha, Category.assoc]
  have ext (r s : ob(GP(G,YS(Y)),V)) (e : r.fst = s.fst)
      (d : r.snd.down.as = s.snd.down.as) : r = s := by
    have ds : r.snd = s.snd := ULift.ext (Discrete.ext d)
    rcases r with ⟨r,r',i⟩
    rcases s with ⟨s,s',j⟩
    change r = s at e
    change r' = s' at ds
    subst s s'
    have hij : i = j := Iso.ext Discrete.hom_eq
    subst j
    rfl
  rw [← Category.assoc,h₂,h₂',ext z y (hz.trans hy.symm) eq]
end HodgeAtoms.Stack
