module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_bundle_squares

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A product identity for predicates on three total spaces is unchanged
by identifying the spaces, their projections and the predicates. -/
theorem bigJFixed_transport_tests {K : Type} [Field K]
    {X Y P V W U V' W' U' : StackOver (Spec (CommRingCat.of K))}
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (f : StackOver.Hom V X) (g : StackOver.Hom W Y) (m : StackOver.Hom U P)
    (f' : StackOver.Hom V' X) (g' : StackOver.Hom W' Y) (m' : StackOver.Hom U' P)
    (a : V.X.toSchPseudofunctor.CoGrothendieck → Prop)
    (b : W.X.toSchPseudofunctor.CoGrothendieck → Prop)
    (c : U.X.toSchPseudofunctor.CoGrothendieck → Prop)
    (a' : V'.X.toSchPseudofunctor.CoGrothendieck → Prop)
    (b' : W'.X.toSchPseudofunctor.CoGrothendieck → Prop)
    (c' : U'.X.toSchPseudofunctor.CoGrothendieck → Prop)
    (hV : V = V') (hW : W = W') (hU : U = U')
    (hf : HEq f f') (hg : HEq g g') (hm : HEq m m')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c')
    (v : StackOver.Hom U' V') (w : StackOver.Hom U' W')
    (vw : IsTwoCartesian v.left w.left V'.toBase W'.toBase)
    (hv : v.left.vcomp f'.left = m'.left.vcomp x.left)
    (hw : w.left.vcomp g'.left = m'.left.vcomp y.left)
    (h : ∀ z, c' z ↔ a' ((Pseudofunctor.CoGrothendieck.map v.left).obj z) ∧
      b' ((Pseudofunctor.CoGrothendieck.map w.left).obj z)) :
    ∃ (v : StackOver.Hom U V) (w : StackOver.Hom U W)
      (_ : IsTwoCartesian v.left w.left V.toBase W.toBase)
      (_ : (v.left ≫ f.left : U.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ m.left ≫ x.left)
      (_ : (w.left ≫ g.left : U.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ m.left ≫ y.left),
      ∀ z, c z ↔ a ((Pseudofunctor.CoGrothendieck.map v.left).obj z) ∧
        b ((Pseudofunctor.CoGrothendieck.map w.left).obj z) := by
  subst V' W' U'
  cases hf
  cases hg
  cases hm
  cases ha
  cases hb
  cases hc
  exact ⟨v, w, vw, eqToIso hv, eqToIso hw, h⟩

end HodgeAtoms
