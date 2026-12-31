module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_translates
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_translates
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
theorem bigJFixed_prefix_translates_iff {Y : SmoothProjectiveComplexVariety}
    {G : Over (Spec (.of ℂ))} [GrpObj G]
    (aY : DmStackGroupAction (G := G) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    {S : Scheme.{0}} (g : ∀ V : Scheme.{0}, (V ⟶ S) → ob(schemeStack G.left,V))
    {X : SchemePresheaf.{0}} (p : X ⟶ yoneda.obj S) (A B : X ⟶ yoneda.obj Y.scheme) :
    bigJFixed_prefix_translates aY g p A B ↔
  ∀ (V : Scheme.{0}) (t : V ⟶ S) (k : yoneda.obj V ⟶ X), k ≫ p = yoneda.map t →
    ∃ y : ob(GP(G,YS(Y)),V), y.fst = g V t ∧ k ≫ A = yoneda.map y.snd.down.as ∧
      k ≫ B = yoneda.map ((ap(aY.smul,V)).obj y).down.as := Iff.rfl
end HodgeAtoms.Stack
