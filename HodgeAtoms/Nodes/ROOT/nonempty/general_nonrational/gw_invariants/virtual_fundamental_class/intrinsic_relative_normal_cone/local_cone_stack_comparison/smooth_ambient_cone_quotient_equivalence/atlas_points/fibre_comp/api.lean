module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientSetup

attribute [local instance] CategoryTheory.uliftCategory Q_locallySmall

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}}

private lemma reverse_square {C : Type*} [Category* C] {a b c d : C}
    (i : a ≅ b) (j : c ≅ d) (p : a ⟶ c) (q : b ⟶ d)
    (h : p ≫ j.hom = i.hom ≫ q) : q ≫ j.inv = i.inv ≫ p := by
  rw [← cancel_epi i.hom, ← Category.assoc, ← h, Category.assoc, j.hom_inv_id,
    Category.comp_id, i.hom_inv_id_assoc]

private lemma slice_induction
    (P : ∀ {T₀ T₁ T₂ : Over X} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
      (a : T₁.left ⟶ T₀.left) (b : T₂.left ⟶ T₁.left), a = f.left → b = g.left → Prop)
    (step : ∀ {U V W : Scheme.{0}} (u : U ⟶ X) (a : V ⟶ U) (b : W ⟶ V),
      P (Over.homMk a rfl : Over.mk (a ≫ u) ⟶ Over.mk u)
        (Over.homMk b rfl : Over.mk (b ≫ a ≫ u) ⟶ Over.mk (a ≫ u)) a b rfl rfl)
    {T₀ T₁ T₂ : Over X} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (a₀ : T₁.left ⟶ T₀.left) (b₀ : T₂.left ⟶ T₁.left)
    (ha₀ : a₀ = f.left) (hb₀ : b₀ = g.left) : P f g a₀ b₀ ha₀ hb₀ := by
  subst a₀ b₀
  obtain ⟨U, u, rfl⟩ := Over.mk_surjective T₀
  obtain ⟨V, v, rfl⟩ := Over.mk_surjective T₁
  obtain ⟨W, w, rfl⟩ := Over.mk_surjective T₂
  obtain ⟨a, ha, rfl⟩ := Over.homMk_surjective f
  obtain ⟨b, hb, rfl⟩ := Over.homMk_surjective g
  change V ⟶ U at a
  change W ⟶ V at b
  change a ≫ u = v at ha
  change b ≫ v = w at hb
  subst v
  subst w
  exact step u a b

set_option backward.isDefEq.respectTransparency true in
private lemma forward_square (S : ConeQuotientSetup X)
    {T₀ T₁ T₂ : Over X} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (a₀ : T₁.left ⟶ T₀.left) (b₀ : T₂.left ⟶ T₁.left)
    (ha₀ : a₀ = f.left) (hb₀ : b₀ = g.left) (x : S.Q.obj ⟨op T₀⟩)
    (hdom : (S.fibFunctor T₂).obj
        ((S.Q.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (a₀.op.toLoc ≫ b₀.op.toLoc)).toFunctor.obj
        ((S.fibFunctor T₀).obj x))
    (hcod : (S.fibFunctor T₂).obj ((S.Q.map g.op.toLoc).toFunctor.obj
        ((S.Q.map f.op.toLoc).toFunctor.obj x)) =
      (S.Z.X.toSchPseudofunctor.map b₀.op.toLoc).toFunctor.obj
        ((S.Z.X.toSchPseudofunctor.map a₀.op.toLoc).toFunctor.obj
          ((S.fibFunctor T₀).obj x))) :
    eqToHom hdom ≫
      (S.Z.X.toSchPseudofunctor.mapComp a₀.op.toLoc b₀.op.toLoc).hom.toNatTrans.app
        ((S.fibFunctor T₀).obj x) =
    (S.fibFunctor T₂).map
      (Y := (S.Q.map g.op.toLoc).toFunctor.obj ((S.Q.map f.op.toLoc).toFunctor.obj x))
      (X := (S.Q.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj x)
      ((S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫
      eqToHom hcod := by
  revert x
  induction f, g, a₀, b₀, ha₀, hb₀ using slice_induction with
  | @step U V W u a b =>
    have h := S.mapComp_fibFunctor (T₀ := U) (T₁ := V) (T₂ := W) a b u
    dsimp only [Over.mk_left, Over.homMk_left] at h ⊢
    with_reducible_and_instances exact h

/-- The fibre inclusion respects the inverse comparison from two successive
pullbacks to the pullback along their composite, for arbitrary slice maps. -/
lemma mapComp_inv_fibFunctor_over (S : ConeQuotientSetup X)
    {T₀ T₁ T₂ : Over X} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁) (x : S.Q.obj ⟨op T₀⟩)
    (hdom : (S.fibFunctor T₂).obj
        ((S.Q.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (f.left.op.toLoc ≫ g.left.op.toLoc)).toFunctor.obj
        ((S.fibFunctor T₀).obj x))
    (hcod : (S.fibFunctor T₂).obj ((S.Q.map g.op.toLoc).toFunctor.obj
        ((S.Q.map f.op.toLoc).toFunctor.obj x)) =
      (S.Z.X.toSchPseudofunctor.map g.left.op.toLoc).toFunctor.obj
        ((S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
          ((S.fibFunctor T₀).obj x))) :
    eqToHom hcod ≫
      (S.Z.X.toSchPseudofunctor.mapComp f.left.op.toLoc g.left.op.toLoc).inv.toNatTrans.app
        ((S.fibFunctor T₀).obj x) =
    (S.fibFunctor T₂).map
      (X := (S.Q.map g.op.toLoc).toFunctor.obj ((S.Q.map f.op.toLoc).toFunctor.obj x))
      (Y := (S.Q.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj x)
      ((S.Q.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app x) ≫
      eqToHom hdom := by
  refine reverse_square ((S.fibFunctor T₂).mapIso
    ((Cat.Hom.toNatIso (S.Q.mapComp f.op.toLoc g.op.toLoc)).app x))
    ((Cat.Hom.toNatIso (S.Z.X.toSchPseudofunctor.mapComp f.left.op.toLoc g.left.op.toLoc)).app
      ((S.fibFunctor T₀).obj x)) (eqToHom hdom) (eqToHom hcod) ?_
  exact S.forward_square f g f.left g.left rfl rfl x hdom hcod

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientSetup
