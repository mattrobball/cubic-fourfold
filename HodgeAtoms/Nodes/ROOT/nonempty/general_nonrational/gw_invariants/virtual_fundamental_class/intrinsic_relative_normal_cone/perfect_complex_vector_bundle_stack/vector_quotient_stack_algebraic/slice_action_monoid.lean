module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action
public import Mathlib.CategoryTheory.Groupoid

public section

open CategoryTheory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

universe v w r

/-- A family of objects with fibrewise unit, zero and multiplication maps, identified with a
family of endofunctors of a groupoid, gives the comparisons of a scalar action and their
coherence on one fibre. -/
theorem exists_comparisons_of_family
    {R : Type r} [Monoid R] {C : Type w} [Category.{v} C] [IsGroupoid C]
    (act : R → C ⥤ C) (m : C → R → C) (θ : ∀ (s : R) (x : C), (act s).obj x ≅ m x s)
    (mF : ∀ (s : R) (x y : C), (x ⟶ y) → (m x s ⟶ m y s))
    (θnat : ∀ (s : R) (x y : C) (f : x ⟶ y),
      (act s).map f ≫ (θ s y).hom = (θ s x).hom ≫ mF s x y f)
    (z0 : R) (W : C ⥤ C) (oF : ∀ x : C, m x z0 ⟶ W.obj x)
    (oF_nat : ∀ (x y : C) (f : x ⟶ y), mF z0 x y f ≫ oF y = oF x ≫ W.map f)
    (uF : ∀ x : C, x ⟶ m x 1)
    (uF_nat : ∀ (x y : C) (f : x ⟶ y), f ≫ uF y = uF x ≫ mF 1 x y f)
    (μF : ∀ (s t : R) (x : C), m x (s * t) ⟶ m (m x t) s)
    (μF_nat : ∀ (s t : R) (x y : C) (f : x ⟶ y),
      mF (s * t) x y f ≫ μF s t y = μF s t x ≫ mF s _ _ (mF t x y f))
    (outer : ∀ (s : R) (x : C),
      μF 1 s x = eqToHom (congrArg (m x) (one_mul s)) ≫ uF (m x s))
    (inner : ∀ (s : R) (x : C),
      μF s 1 x = eqToHom (congrArg (m x) (mul_one s)) ≫ mF s _ _ (uF x))
    (pent : ∀ (r s t : R) (x : C),
      μF r (s * t) x ≫ mF r _ _ (μF s t x) =
        eqToHom (congrArg (m x) (mul_assoc r s t).symm) ≫ μF (r * s) t x ≫ μF r s (m x t)) :
    ∃ (unitIso : 𝟭 C ≅ act 1) (zeroIso : act z0 ≅ W)
      (assocIso : ∀ s t : R, act (s * t) ≅ act t ⋙ act s),
      (∀ x, unitIso.hom.app x ≫ (θ 1 x).hom = uF x) ∧
      (∀ x, zeroIso.hom.app x = (θ z0 x).hom ≫ oF x) ∧
      (∀ s t x, (assocIso s t).hom.app x ≫ (act s).map (θ t x).hom ≫ (θ s (m x t)).hom =
        (θ (s * t) x).hom ≫ μF s t x) ∧
      (∀ (s : R) (x : C), (assocIso 1 s).hom.app x ≫ unitIso.inv.app ((act s).obj x) =
        eqToHom (congrArg (fun c => (act c).obj x) (one_mul s))) ∧
      (∀ (s : R) (x : C), (assocIso s 1).hom.app x ≫ (act s).map (unitIso.inv.app x) =
        eqToHom (congrArg (fun c => (act c).obj x) (mul_one s))) ∧
      actionFunctorPentagon act assocIso := by
  have θcast : ∀ (a b : R) (e : a = b) (x : C),
      (θ a x).hom ≫ eqToHom (congrArg (m x) e) =
        eqToHom (congrArg (fun c => (act c).obj x) e) ≫ (θ b x).hom := by
    intro a b e x
    subst e
    simp
  let unitIso : 𝟭 C ≅ act 1 := NatIso.ofComponents
    (fun x => asIso (uF x) ≪≫ (θ 1 x).symm)
    (fun {x y} f => by
      change f ≫ uF y ≫ (θ 1 y).inv = (uF x ≫ (θ 1 x).inv) ≫ (act 1).map f
      rw [← Category.assoc, uF_nat, Category.assoc, Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (θnat 1 x y f).symm)
  let zeroIso : act z0 ≅ W := NatIso.ofComponents
    (fun x => θ z0 x ≪≫ asIso (oF x))
    (fun {x y} f => by
      change (act z0).map f ≫ (θ z0 y).hom ≫ oF y = ((θ z0 x).hom ≫ oF x) ≫ W.map f
      rw [← Category.assoc, θnat, Category.assoc, oF_nat, Category.assoc])
  let E : ∀ (s t : R) (x : C), (act s).obj ((act t).obj x) ≅ m (m x t) s := fun s t x =>
    (act s).mapIso (θ t x) ≪≫ θ s (m x t)
  have Enat : ∀ (s t : R) (x y : C) (f : x ⟶ y),
      (act s).map ((act t).map f) ≫ (E s t y).hom = (E s t x).hom ≫ mF s _ _ (mF t x y f) := by
    intro s t x y f
    change (act s).map ((act t).map f) ≫ (act s).map (θ t y).hom ≫ (θ s (m y t)).hom =
      ((act s).map (θ t x).hom ≫ (θ s (m x t)).hom) ≫ mF s _ _ (mF t x y f)
    rw [← Category.assoc, ← Functor.map_comp, θnat t x y f, Functor.map_comp, Category.assoc,
      θnat, Category.assoc]
  let assocIso : ∀ s t : R, act (s * t) ≅ act t ⋙ act s := fun s t => NatIso.ofComponents
    (fun x => θ (s * t) x ≪≫ asIso (μF s t x) ≪≫ (E s t x).symm)
    (fun {x y} f => by
      change (act (s * t)).map f ≫ (θ (s * t) y).hom ≫ μF s t y ≫ (E s t y).inv =
        ((θ (s * t) x).hom ≫ μF s t x ≫ (E s t x).inv) ≫ (act s).map ((act t).map f)
      have b : (E s t x).inv ≫ (act s).map ((act t).map f) =
          mF s _ _ (mF t x y f) ≫ (E s t y).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact Enat s t x y f
      rw [← Category.assoc, θnat, Category.assoc, ← Category.assoc (mF (s * t) x y f), μF_nat,
        Category.assoc, Category.assoc, Category.assoc, b])
  have assocE : ∀ (s t : R) (x : C),
      (assocIso s t).hom.app x ≫ (E s t x).hom = (θ (s * t) x).hom ≫ μF s t x := by
    intro s t x
    change ((θ (s * t) x).hom ≫ μF s t x ≫ (E s t x).inv) ≫ (E s t x).hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have unitθ : ∀ x, unitIso.hom.app x ≫ (θ 1 x).hom = uF x := by
    intro x
    change (uF x ≫ (θ 1 x).inv) ≫ (θ 1 x).hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨unitIso, zeroIso, assocIso, unitθ, fun x => rfl, fun s t x => assocE s t x,
    ?_, ?_, ?_⟩
  · intro s x
    let w := (act s).obj x
    have key : (assocIso 1 s).hom.app x =
        eqToHom (congrArg (fun c => (act c).obj x) (one_mul s)) ≫ unitIso.hom.app w := by
      rw [← cancel_mono (E 1 s x).hom, assocE, outer]
      change _ = (_ ≫ uF w ≫ (θ 1 w).inv) ≫ (act 1).map (θ s x).hom ≫ (θ 1 (m x s)).hom
      rw [θnat, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← uF_nat,
        ← Category.assoc, ← Category.assoc, θcast _ _ (one_mul s)]
    rw [key, Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  · intro s x
    have key : (assocIso s 1).hom.app x =
        eqToHom (congrArg (fun c => (act c).obj x) (mul_one s)) ≫
          (act s).map (unitIso.hom.app x) := by
      rw [← cancel_mono (E s 1 x).hom, assocE, inner]
      change _ = (_ ≫ (act s).map (unitIso.hom.app x)) ≫ (act s).map (θ 1 x).hom ≫
        (θ s (m x 1)).hom
      rw [Category.assoc, ← Category.assoc ((act s).map (unitIso.hom.app x)),
        ← Functor.map_comp, unitθ, θnat, ← Category.assoc, ← Category.assoc,
        θcast _ _ (mul_one s)]
      rfl
    rw [key, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    exact (congrArg (fun q => _ ≫ q) ((act s).map_id _)).trans (Category.comp_id _)
  · refine actionFunctorPentagon_intro (fun r s t x => ?_)
    let w := m x t
    let E3 : (act r).obj ((act s).obj ((act t).obj x)) ≅ m (m w s) r :=
      (act r).mapIso (E s t x) ≪≫ θ r (m w s)
    rw [← cancel_mono E3.hom]
    have L : ((assocIso r (s * t)).hom.app x ≫ (act r).map ((assocIso s t).hom.app x)) ≫
          E3.hom =
        (θ (r * (s * t)) x).hom ≫ μF r (s * t) x ≫ mF r _ _ (μF s t x) := by
      change (_ ≫ _) ≫ (act r).map (E s t x).hom ≫ (θ r (m w s)).hom = _
      rw [Category.assoc, ← Category.assoc ((act r).map ((assocIso s t).hom.app x)),
        ← Functor.map_comp, assocE, Functor.map_comp, Category.assoc, θnat,
        ← Category.assoc ((act r).map (θ (s * t) x).hom),
        ← Category.assoc ((assocIso r (s * t)).hom.app x)]
      have b : (assocIso r (s * t)).hom.app x ≫ (act r).map (θ (s * t) x).hom ≫
            (θ r (m x (s * t))).hom = (θ (r * (s * t)) x).hom ≫ μF r (s * t) x :=
        assocE r (s * t) x
      rw [b, Category.assoc]
    have Rr : (eqToHom (congrArg (fun q => (act q).obj x) (mul_assoc r s t).symm) ≫
          (assocIso (r * s) t).hom.app x ≫ (assocIso r s).hom.app ((act t).obj x)) ≫ E3.hom =
        eqToHom (congrArg (fun q => (act q).obj x) (mul_assoc r s t).symm) ≫
          (θ (r * s * t) x).hom ≫ μF (r * s) t x ≫ μF r s w := by
      have n : (act (r * s)).map (θ t x).hom ≫ (assocIso r s).hom.app w =
          (assocIso r s).hom.app ((act t).obj x) ≫ (act r).map ((act s).map (θ t x).hom) :=
        (assocIso r s).hom.naturality (θ t x).hom
      have d : (assocIso r s).hom.app w ≫ (act r).map (θ s w).hom ≫ (θ r (m w s)).hom =
          (θ (r * s) w).hom ≫ μF r s w := assocE r s w
      have e : (assocIso (r * s) t).hom.app x ≫ (act (r * s)).map (θ t x).hom ≫
            (θ (r * s) w).hom = (θ (r * s * t) x).hom ≫ μF (r * s) t x := assocE (r * s) t x
      have f : (assocIso r s).hom.app ((act t).obj x) ≫ E3.hom =
          (act (r * s)).map (θ t x).hom ≫ (θ (r * s) w).hom ≫ μF r s w := by
        change _ ≫ (act r).map ((act s).map (θ t x).hom ≫ (θ s w).hom) ≫ (θ r (m w s)).hom = _
        rw [Functor.map_comp, Category.assoc,
          ← Category.assoc ((assocIso r s).hom.app ((act t).obj x)), ← n, Category.assoc, d]
      rw [Category.assoc, Category.assoc, f, ← Category.assoc ((act (r * s)).map (θ t x).hom),
        ← Category.assoc ((assocIso (r * s) t).hom.app x), e, Category.assoc]
    rw [L, Rr, pent, ← Category.assoc, ← Category.assoc, θcast _ _ (mul_assoc r s t).symm,
      Category.assoc, Category.assoc]

end HodgeAtoms.Stack
