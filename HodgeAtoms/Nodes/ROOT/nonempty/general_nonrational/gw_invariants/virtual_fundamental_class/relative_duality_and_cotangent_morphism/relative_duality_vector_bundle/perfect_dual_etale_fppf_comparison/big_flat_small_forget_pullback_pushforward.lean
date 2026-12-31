module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import Mathlib.CategoryTheory.Bicategory.Grothendieck

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Image under the projection to schemes over `S` commutes with pullback of sieves in
the total category. Step of `big_flat_small_chart_continuous`. -/
@[blueprint "big_flat_small_forget_pullback_pushforward"]
theorem bigFlatSmallForgetPullbackPushforward
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    ∀ {Y Z : Pseudofunctor.CoGrothendieck F} (a : Y ⟶ Z) (T : Sieve Z),
      (T.pullback a).functorPushforward (Pseudofunctor.CoGrothendieck.forget F) =
        (T.functorPushforward (Pseudofunctor.CoGrothendieck.forget F)).pullback a.base := by
  intro Y Z a T
  have hfactor : ∀ {W Y Z : Pseudofunctor.CoGrothendieck F} (a' : W ⟶ Z) (g : Y ⟶ Z)
      (f : W.base ⟶ Y.base) (h : f ≫ g.base = a'.base),
      ∃ b' : W ⟶ Y, b'.base = f ∧ b' ≫ g = a' := by
    intro W Y Z a' g f h
    let := hF (op W.base)
    let k := (F.map f.op.toLoc).toFunctor.map g.fiber
    let t := (F.mapComp g.base.op.toLoc f.op.toLoc).hom.toNatTrans.app Z.fiber
    have e : (F.map a'.base.op.toLoc).toFunctor.obj Z.fiber =
        (F.map (f ≫ g.base).op.toLoc).toFunctor.obj Z.fiber := by rw [h]
    let b' : W ⟶ Y := ⟨f, a'.fiber ≫ eqToHom e ≫ t ≫ inv k⟩
    refine ⟨b', rfl, ?_⟩
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
    dsimp [b', k, t]
    simp
  apply le_antisymm
  · rintro T' f ⟨W, b', c, hb', rfl⟩
    refine ⟨W, b' ≫ a, c, hb', ?_⟩
    change (c ≫ b'.base) ≫ a.base = c ≫ (b'.base ≫ a.base)
    exact Category.assoc _ _ _
  · rintro T' f ⟨V, g, c, hg, he⟩
    let W : Pseudofunctor.CoGrothendieck F :=
      ⟨T', (F.map f.op.toLoc).toFunctor.obj Y.fiber⟩
    let b' : W ⟶ Y := ⟨f, 𝟙 _⟩
    obtain ⟨d, hd, hdg⟩ := hfactor (b' ≫ a) g c he.symm
    refine ⟨W, b', 𝟙 T', ?_, by change f = 𝟙 T' ≫ f; simp only [Category.id_comp]⟩
    change T (b' ≫ a)
    rw [← hdg]
    exact T.downward_closed hg d

end HodgeAtoms.Stack
