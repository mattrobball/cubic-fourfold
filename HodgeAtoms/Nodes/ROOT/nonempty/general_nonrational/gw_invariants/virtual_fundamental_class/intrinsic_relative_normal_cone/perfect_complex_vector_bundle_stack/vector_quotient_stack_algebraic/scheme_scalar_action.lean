module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_contracting
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Functorial scalar multiplication on points of a scheme, satisfying the action
laws over its base, gives a pointed contracting action on the represented stack. -/
theorem exists_schemeScalarAction {S B V : Scheme.{0}} (h : B ⟶ S) (p : V ⟶ B)
    (z : B ⟶ V) (hz : z ≫ p = 𝟙 B)
    (a : ∀ (U : Scheme.{0}), (U ⟶ V) → Γ(U, ⊤) → (U ⟶ V))
    (over : ∀ U x s, a U x s ≫ p = x ≫ p)
    (nat : ∀ {U' U : Scheme.{0}} (f : U' ⟶ U) (x : U ⟶ V) (s : Γ(U, ⊤)),
      a U' (f ≫ x) (f.appTop s) = f ≫ a U x s)
    (unit : ∀ U x, a U x 1 = x)
    (zero : ∀ U x, a U x 0 = x ≫ p ≫ z)
    (mul : ∀ U x s t, a U x (s * t) = a U (a U x t) s) :
    ∃ A : PointedContractingA1Action (schemeStack B) (schemeStack V)
        (schemeStackMap p) (schemeStackMap h),
      A.zeroSection = schemeStackMap z ∧
      ∀ (U : Scheme.{0}) (x : U ⟶ V) (s : Γ(U, ⊤)),
        pt (yoneda.obj V) ((A.m U s).obj ⟨⟨x⟩⟩) = a U x s := by
  let F := (schemeStack V).toSchPseudofunctor
  let G := (schemeStack B).toSchPseudofunctor
  have thin (U : LocallyDiscrete Scheme.{0}ᵒᵖ) (x y : G.obj U) (f g : x ⟶ y) : f = g :=
    Subsingleton.elim (α := x.down ⟶ y.down) f g
  have hz' : schemeStackMap z ≫ schemeStackMap p ≅ 𝟙 G := by
    refine Pseudofunctor.StrongTrans.isoMk (fun U => Cat.Hom.isoMk
      (NatIso.ofComponents (fun x => ?_) (by intros; exact thin _ _ _ _ _)))
      (by intros; ext; exact thin _ _ _ _ _)
    refine Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj B) ?_
    change (pt (yoneda.obj B) x ≫ z) ≫ p = pt (yoneda.obj B) x
    rw [Category.assoc, hz, Category.comp_id]
  let v (x : F.CoGrothendieck) : x.base ⟶ V := pt (yoneda.obj V) x.fiber
  let m (x : F.CoGrothendieck) (s : Γ(x.base, ⊤)) : F.obj ⟨op x.base⟩ :=
    ⟨⟨a x.base (v x) s⟩⟩
  have ext {x y : F.CoGrothendieck} {f g : x ⟶ y} (e : f.base = g.base) : f = g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext f g e ?_
    exact Subsingleton.elim (α := x.fiber.down ⟶
      ((F.map f.base.op.toLoc).toFunctor.obj y.fiber).down) _ _
  have eb {x y : F.CoGrothendieck} (e : x = y) :
      (eqToHom e).base = eqToHom (congrArg (fun w => w.base) e) := by
    subst y
    rfl
  let lift (x y : F.CoGrothendieck) (f : x.base ⟶ y.base) (e : v x = f ≫ v y) : x ⟶ y :=
    ⟨f, (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj V) (M := x.fiber)
      (N := (F.map f.op.toLoc).toFunctor.obj y.fiber) e).hom⟩
  let M {x' x : F.CoGrothendieck} (k : x' ⟶ x) (s : Γ(x.base, ⊤)) (s' : Γ(x'.base, ⊤))
      (hs : k.base.appTop s = s') :
      (⟨x'.base, m x' s'⟩ : F.CoGrothendieck) ⟶ ⟨x.base, m x s⟩ :=
    lift _ _ k.base (by
      have hk : v x' = k.base ≫ v x := hom_eq (yoneda.obj V) k.fiber
      change a x'.base (v x') s' = k.base ≫ a x.base (v x) s
      rw [hk, ← hs, nat])
  let u (x : F.CoGrothendieck) : x ⟶ (⟨x.base, m x 1⟩ : F.CoGrothendieck) :=
    lift _ _ (𝟙 x.base) (by
      change v x = 𝟙 x.base ≫ a x.base (v x) 1
      rw [unit, Category.id_comp])
  let o (x : F.CoGrothendieck) : (⟨x.base, m x 0⟩ : F.CoGrothendieck) ⟶
      ⟨x.base, ⟨⟨(v x ≫ p) ≫ z⟩⟩⟩ :=
    lift _ _ (𝟙 x.base) (by
      change a x.base (v x) 0 = 𝟙 x.base ≫ (v x ≫ p) ≫ z
      rw [zero, Category.id_comp, Category.assoc])
  let μ (x : F.CoGrothendieck) (s t : Γ(x.base, ⊤)) :
      (⟨x.base, m x (s * t)⟩ : F.CoGrothendieck) ⟶ ⟨x.base, m ⟨x.base, m x t⟩ s⟩ :=
    lift _ _ (𝟙 x.base) (by
      change a x.base (v x) (s * t) = 𝟙 x.base ≫ a x.base (a x.base (v x) t) s
      rw [mul, Category.id_comp])
  let πm (x : F.CoGrothendieck) (s : Γ(x.base, ⊤)) :
      ((schemeStackMap p).app ⟨op x.base⟩).toFunctor.obj (m x s) ⟶
        ((schemeStackMap p).app ⟨op x.base⟩).toFunctor.obj x.fiber :=
    (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj B)
      (M := ((schemeStackMap p).app ⟨op x.base⟩).toFunctor.obj (m x s))
      (N := ((schemeStackMap p).app ⟨op x.base⟩).toFunctor.obj x.fiber) (over x.base (v x) s)).hom
  have data := exists_contractingA1Action_of_scalarFamily h (schemeStack V)
    (schemeStackMap p) (schemeStackMap z) hz' m πm M (by intros; rfl)
    (by intros; exact ext rfl) (by intros; exact ext rfl)
    u (by intros; rfl) (by
      intro x' x k hs
      apply ext
      change k.base ≫ 𝟙 _ = 𝟙 _ ≫ k.base
      rw [Category.comp_id, Category.id_comp])
    o (by intros; rfl) (by
      intro x' x k hs
      apply ext
      change k.base ≫ 𝟙 _ = 𝟙 _ ≫ k.base
      rw [Category.comp_id, Category.id_comp])
    μ (by intros; rfl) (by
      intro x' x k s t s' t' hs ht hst hs'
      apply ext
      change k.base ≫ 𝟙 _ = 𝟙 _ ≫ k.base
      rw [Category.comp_id, Category.id_comp])
    (by
      intro x s e
      apply ext
      change 𝟙 x.base = (eqToHom e).base ≫ 𝟙 x.base
      rw [eb, Category.comp_id]
      rfl)
    (by
      intro x s e h'
      apply ext
      change 𝟙 x.base = (eqToHom e).base ≫ 𝟙 x.base
      rw [eb, Category.comp_id]
      rfl)
    (by
      intro x r s t e h'
      apply ext
      change 𝟙 x.base ≫ 𝟙 x.base = (eqToHom e).base ≫ 𝟙 x.base ≫ 𝟙 x.base
      rw [eb, Category.comp_id, Category.comp_id]
      rfl)
  obtain ⟨A, ha, _, _, θ, _⟩ := data
  exact ⟨A, ha, fun U x s => hom_eq (yoneda.obj V) (θ U s ⟨⟨x⟩⟩).hom⟩

end HodgeAtoms.Stack
