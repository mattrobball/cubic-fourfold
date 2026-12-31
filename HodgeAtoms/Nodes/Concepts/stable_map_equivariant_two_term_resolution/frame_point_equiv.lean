module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_points
import HodgeAtoms.Nodes.def.stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {B : SchPseudofunctor.{u}} {S : Scheme.{u}} {U W : Over S}
    {e : (schemeStack S).toSchPseudofunctor ⟶ B}
    {t : (schemeStack U.left).toSchPseudofunctor ⟶ B}

set_option backward.isDefEq.respectTransparency false in
/-- Taking fibres over prescribed base points in a represented product of scheme charts yields equivalences with the sets of comparison isomorphisms. Restriction corresponds to conjugating the pulled back isomorphism by the two naturality maps. -/
theorem frameChartPointEquiv (π : W ⟶ U)
    (d : ∀ A : Scheme.{u}ᵒᵖ, (A.unop ⟶ W.left) → twoFiberProduct.Fiber.{u+1,u} e t A)
    (hd : ∀ A, Function.Bijective (d A))
    (hn : ∀ {A A' : Scheme.{u}ᵒᵖ} (f : A ⟶ A') (x : A.unop ⟶ W.left),
      d A' (f.unop ≫ x) = (twoFiberProduct.map.{u+1,u} e t f).obj (d A x))
    (hf : ∀ A x, (d A x).fst = ULift.up (Discrete.mk (x ≫ W.hom)))
    (hs : ∀ A x, (d A x).snd = ULift.up (Discrete.mk (x ≫ π.left))) :
    ∃ E : ∀ (T : Over S) (p : T ⟶ U), {x : T ⟶ W // x ≫ π = p} ≃
        ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
          (t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨p.left⟩⟩),
      (∀ (T : Over S) (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}), d (op T.left) x.val.left =
        ⟨⟨⟨T.hom⟩⟩,⟨⟨p.left⟩⟩, E T p x⟩) ∧
      ∀ (T T' : Over S) (f : T' ⟶ T) (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}),
        HEq (E T' (f ≫ p) ⟨f ≫ x.val, by rw [Category.assoc, x.property]⟩).hom
          ((e.naturality f.left.op.toLoc).hom.toNatTrans.app ⟨⟨T.hom⟩⟩ ≫
           (B.map f.left.op.toLoc).toFunctor.map (E T p x).hom ≫
           (t.naturality f.left.op.toLoc).inv.toNatTrans.app ⟨⟨p.left⟩⟩) := by
  classical
  have hr (T : Over S) (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}) :
      ∃ a : (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
          (t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨p.left⟩⟩,
        d (op T.left) x.val.left = ⟨⟨⟨T.hom⟩⟩,⟨⟨p.left⟩⟩, a⟩ := by
    have h1 := hf (op T.left) x.val.left
    have h2 := hs (op T.left) x.val.left
    rw [Over.w x.val] at h1
    rw [← Over.comp_left, x.property] at h2
    generalize d (op T.left) x.val.left = y at *
    rcases y with ⟨a,b,c⟩
    change a = _ at h1
    change b = _ at h2
    subst a b
    exact ⟨c,rfl⟩
  choose a ha using hr
  have hb (T : Over S) (p : T ⟶ U) : Function.Bijective (a T p) := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Over.OverMorphism.ext
      apply (hd (op T.left)).1
      rw [ha T p x, ha T p y, h]
    · intro i
      obtain ⟨x,hx⟩ := (hd (op T.left)).2 ⟨⟨⟨T.hom⟩⟩,⟨⟨p.left⟩⟩,i⟩
      have h1 : x ≫ W.hom = T.hom := by
        have h := hf (op T.left) x
        rw [hx] at h
        exact congrArg (fun z => z.down.as) h.symm
      have h2 : x ≫ π.left = p.left := by
        have h := hs (op T.left) x
        rw [hx] at h
        exact congrArg (fun z => z.down.as) h.symm
      let y : {x : T ⟶ W // x ≫ π = p} :=
        ⟨Over.homMk x h1, Over.OverMorphism.ext h2⟩
      refine ⟨y, ?_⟩
      exact eq_of_heq (Limits.CategoricalPullback.mk.inj ((ha T p y).symm.trans hx)).2.2
  refine ⟨fun T p => Equiv.ofBijective (a T p) (hb T p), ha, ?_⟩
  intro T T' f p x
  let y : {x : T' ⟶ W // x ≫ π = f ≫ p} := ⟨f ≫ x.val, by rw [Category.assoc, x.property]⟩
  have h := (ha T' (f ≫ p) y).symm.trans (hn f.left.op x.val.left)
  rw [ha T p x] at h
  have dep {r s : twoFiberProduct.Fiber.{u+1,u} e t (op T'.left)} (w : r = s) :
      HEq r.iso.hom s.iso.hom := by cases w; rfl
  exact (dep h).trans (twoFibreProduct_map_obj_iso_hom.{u,u+1} e t f.left.op
    ⟨⟨⟨T.hom⟩⟩,⟨⟨p.left⟩⟩,a T p x⟩).heq

end HodgeAtoms
