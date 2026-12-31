module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap
import all HodgeAtoms.Nodes.«def».chow.bivariant_cap

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The cap relation of a bivariant class, written out: on a scheme `X` over `P` with an equivalence to `T`, the class
`x` comes from a rational cycle class `z`, and `x'` comes from the cap of `c` with `z`. -/
theorem isBivariantCap_iff {W P : Over S₀} [LocallyOfFiniteType W.hom] [LocallyOfFiniteType P.hom] (g : W ⟶ P)
    [LocallyOfFiniteType g.left] {p : ℤ}
    (c : Stacks.Chow.BivariantClass C₀ G₀ W.hom P.hom g.left (Over.w g) p) {T T' : StackOver S₀}
    (a : StackOver.Hom T (schemeOverStack P)) (r : StackOver.Hom T' T) (b : StackOver.Hom T' (schemeOverStack W))
    {k l : ℤ} (x : rationalChowGroup T.X k) (x' : rationalChowGroup T'.X l) :
    IsBivariantCap g c a r b x x' ↔
    ∃ (X : Scheme.{0}) (u : X ⟶ P.left) (_ : LocallyOfFiniteType u) (h : k - p = l),
      let X₁ : Over S₀ := Over.mk (u ≫ P.hom)
      let X₂ : Over S₀ := Over.mk (pullback.fst g.left u ≫ W.hom)
      let v : X₂ ⟶ X₁ := Over.homMk (pullback.snd g.left u) (by
        change pullback.snd g.left u ≫ u ≫ P.hom = pullback.fst g.left u ≫ W.hom
        rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w g])
      haveI : LocallyOfFiniteType X₁.hom := inferInstanceAs (LocallyOfFiniteType (u ≫ P.hom))
      haveI : LocallyOfFiniteType X₂.hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst g.left u ≫ W.hom))
      ∃ (e : StackOver.Hom (schemeOverStack X₁) T) (e' : StackOver.Hom (schemeOverStack X₂) T')
        (hX₁ : IsSeparatedDMFiniteType (schemeOverStack X₁)) (hX₂ : IsSeparatedDMFiniteType (schemeOverStack X₂))
        (hT : IsSeparatedDMFiniteType T) (hT' : IsSeparatedDMFiniteType T')
        (he : IsProperMorphismDMStacks hX₁ hT e) (he' : IsProperMorphismDMStacks hX₂ hT' e')
        (z : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ (u ≫ P.hom) k),
        e.left.IsFiberwiseEquiv ∧ e'.left.IsFiberwiseEquiv ∧
        Cell((schemeOverStack X₁),(schemeOverStack P);e.left.vcomp a.left,schemeStackMap u) ∧
        Cell((schemeOverStack X₂),(schemeOverStack W);e'.left.vcomp b.left,schemeStackMap (pullback.fst g.left u)) ∧
        Cell((schemeOverStack X₂),T;e'.left.vcomp r.left,(schemeOverStackMap v).left.vcomp e.left) ∧
        chowProperPushforward ℂ k hX₁ hT e he (schemeRationalChow X₁ k z) = x ∧
        rationalChowReindex h (chowProperPushforward ℂ (k - p) hX₂ hT' e' he'
          (schemeRationalChow X₂ (k - p) ((c.cap u k).toIntLinearMap.baseChange ℚ z))) = x' := Iff.rfl

end HodgeAtoms.Stack
