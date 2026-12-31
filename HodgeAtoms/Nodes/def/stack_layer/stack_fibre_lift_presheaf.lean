module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.EssentialImage

public section

open CategoryTheory Opposite

universe u₁ u₂ v₁ v₂ t

namespace HodgeAtoms.Stack

/-- The presheaf of isomorphism classes of lifts along a faithful functor all of whose arrows are
cartesian and along whose arrows lifts exist. -/
@[blueprint "stack_fibre_lift_presheaf"]
theorem exists_fibreLiftPresheaf {V : Type u₁} [Category.{v₁} V] {W : Type u₂} [Category.{v₂} W]
    (p : V ⥤ W) [p.Faithful]
    (hcart : ∀ ⦃v v' v'' : V⦄ (m : v' ⟶ v) (m'' : v'' ⟶ v) (s : p.obj v'' ⟶ p.obj v'),
      p.map m'' = s ≫ p.map m → ∃ n : v'' ⟶ v', n ≫ m = m'' ∧ p.map n = s)
    (hlift : ∀ (v : V) (w : W) (k : w ⟶ p.obj v),
      ∃ (v' : V) (β : p.obj v' ≅ w) (m : v' ⟶ v), p.map m = β.hom ≫ k) :
    ∃ (Q : Wᵒᵖ ⥤ Type (max u₁ v₂)) (cls : ∀ (v : V) (w : W), (p.obj v ≅ w) → Q.obj (op w)),
      (∀ (w : W) (x : Q.obj (op w)), ∃ (v : V) (β : p.obj v ≅ w), cls v w β = x) ∧
      ∀ (w w' : W) (k : w' ⟶ w) (v : V) (β : p.obj v ≅ w) (v' : V) (β' : p.obj v' ≅ w'),
        Q.map k.op (cls v w β) = cls v' w' β' ↔
          ∃ m : v' ⟶ v, p.map m ≫ β.hom = β'.hom ≫ k := by
  have huniq : ∀ (w w' : W) (k : w' ⟶ w) (a : Σ v : V, p.obj v ≅ w)
      (b₁ b₂ : Σ v : V, p.obj v ≅ w') (m₁ : b₁.1 ⟶ a.1) (m₂ : b₂.1 ⟶ a.1),
      p.map m₁ ≫ a.2.hom = b₁.2.hom ≫ k → p.map m₂ ≫ a.2.hom = b₂.2.hom ≫ k →
        ∃ n : b₁.1 ⟶ b₂.1, p.map n ≫ b₂.2.hom = b₁.2.hom := by
    intro w w' k a b₁ b₂ m₁ m₂ h₁ h₂
    have h₁' : p.map m₁ = b₁.2.hom ≫ k ≫ a.2.inv := by
      rw [← reassoc_of% h₁, a.2.hom_inv_id, Category.comp_id]
    have h₂' : p.map m₂ = b₂.2.hom ≫ k ≫ a.2.inv := by
      rw [← reassoc_of% h₂, a.2.hom_inv_id, Category.comp_id]
    obtain ⟨n, -, hn⟩ := hcart m₂ m₁ (b₁.2.hom ≫ b₂.2.inv) (by
      rw [h₁', h₂', Category.assoc, b₂.2.inv_hom_id_assoc])
    exact ⟨n, by rw [hn, Category.assoc, b₂.2.inv_hom_id, Category.comp_id]⟩
  let s : ∀ w : W, Setoid (Σ v : V, p.obj v ≅ w) := fun w =>
    { r := fun a b => ∃ m : a.1 ⟶ b.1, p.map m ≫ b.2.hom = a.2.hom
      iseqv :=
        { refl := fun a => ⟨𝟙 _, by rw [p.map_id, Category.id_comp]⟩
          symm := fun {a b} ⟨m, hm⟩ =>
            huniq w w (𝟙 w) b b a (𝟙 _) m (by simp) (by rw [hm, Category.comp_id])
          trans := fun {a b c} ⟨m, hm⟩ ⟨m', hm'⟩ =>
            ⟨m ≫ m', by rw [p.map_comp, Category.assoc, hm', hm]⟩ } }
  have hsol : ∀ (w w' : W) (k : w' ⟶ w) (a : Σ v : V, p.obj v ≅ w),
      ∃ b : Σ v : V, p.obj v ≅ w', ∃ m : b.1 ⟶ a.1, p.map m ≫ a.2.hom = b.2.hom ≫ k := by
    intro w w' k a
    obtain ⟨v', β, m, hm⟩ := hlift a.1 w' (k ≫ a.2.inv)
    exact ⟨⟨v', β⟩, m, by
      rw [hm, Category.assoc, Category.assoc, a.2.inv_hom_id, Category.comp_id]⟩
  choose res m hres using hsol
  have hrel : ∀ (w w' : W) (k : w' ⟶ w) (a : Σ v : V, p.obj v ≅ w) (b : Σ v : V, p.obj v ≅ w'),
      (s w').r (res w w' k a) b ↔ ∃ n : b.1 ⟶ a.1, p.map n ≫ a.2.hom = b.2.hom ≫ k := by
    intro w w' k a b
    constructor
    · intro h
      obtain ⟨n, hn⟩ := (s w').iseqv.symm h
      refine ⟨n ≫ m w w' k a, ?_⟩
      rw [p.map_comp, Category.assoc, hres, reassoc_of% hn]
    · rintro ⟨n, hn⟩
      exact huniq w w' k a (res w w' k a) b (m w w' k a) n (hres w w' k a) hn
  have hwd : ∀ (w w' : W) (k : w' ⟶ w) (a a' : Σ v : V, p.obj v ≅ w), (s w).r a a' →
      (s w').r (res w w' k a) (res w w' k a') := by
    rintro w w' k a a' ⟨n, hn⟩
    refine (s w').iseqv.symm ((hrel w w' k a' _).2 ⟨m w w' k a ≫ n, ?_⟩)
    rw [p.map_comp, Category.assoc, hn, hres]
  let res' : ∀ (w w' : W) (_ : w' ⟶ w), Quotient (s w) → Quotient (s w') := fun w w' k =>
    Quotient.map (res w w' k) (fun a a' h => hwd w w' k a a' h)
  have hchar : ∀ (w w' : W) (k : w' ⟶ w) (a : Σ v : V, p.obj v ≅ w) (b : Σ v : V, p.obj v ≅ w'),
      res' w w' k (Quotient.mk (s w) a) = Quotient.mk (s w') b ↔
        ∃ n : b.1 ⟶ a.1, p.map n ≫ a.2.hom = b.2.hom ≫ k := by
    intro w w' k a b
    exact (Quotient.eq (r := s w')).trans (hrel w w' k a b)
  let Q : Wᵒᵖ ⥤ Type (max u₁ v₂) :=
    { obj := fun w => Quotient (s w.unop)
      map := fun {w w'} k => TypeCat.ofHom (res' w.unop w'.unop k.unop)
      map_id := fun w => by
        ext x
        induction x using Quotient.inductionOn with
        | _ a => exact (hchar _ _ _ a a).2 ⟨𝟙 _, by simp⟩
      map_comp := fun {w w' w''} k k' => by
        ext x
        induction x using Quotient.inductionOn with
        | _ a =>
          refine (hchar _ _ _ a _).2 ⟨m _ _ k'.unop (res _ _ k.unop a) ≫ m _ _ k.unop a, ?_⟩
          rw [p.map_comp, Category.assoc, hres, reassoc_of% (hres _ _ k'.unop (res _ _ k.unop a))]
          rfl }
  refine ⟨Q, fun v w β => Quotient.mk (s w) ⟨v, β⟩, fun w x => ?_, fun w w' k v β v' β' => ?_⟩
  · induction x using Quotient.inductionOn with
    | _ a => exact ⟨a.1, a.2, rfl⟩
  · exact hchar w w' k ⟨v, β⟩ ⟨v', β'⟩

/-- A presheaf in bijection with the presheaf of lifts has the source of the functor as its
category of elements, strictly over the base. -/
theorem exists_opEquivalence_elements_of_fibreLifts {V : Type u₁} [Category.{v₁} V] {W : Type u₂}
    [Category.{v₂} W] (p : V ⥤ W) [p.Faithful] (Q : Wᵒᵖ ⥤ Type (max u₁ v₂))
    (cls : ∀ (v : V) (w : W), (p.obj v ≅ w) → Q.obj (op w))
    (hsurj : ∀ (w : W) (x : Q.obj (op w)), ∃ (v : V) (β : p.obj v ≅ w), cls v w β = x)
    (hmap : ∀ (w w' : W) (k : w' ⟶ w) (v : V) (β : p.obj v ≅ w) (v' : V) (β' : p.obj v' ≅ w'),
      Q.map k.op (cls v w β) = cls v' w' β' ↔ ∃ m : v' ⟶ v, p.map m ≫ β.hom = β'.hom ≫ k)
    (G : Wᵒᵖ ⥤ Type t) (ω : ∀ w : W, G.obj (op w) ≃ Q.obj (op w))
    (hω : ∀ (w w' : W) (k : w' ⟶ w) (x : G.obj (op w)),
      ω w' (G.map k.op x) = Q.map k.op (ω w x)) :
    ∃ e : Vᵒᵖ ≌ G.Elements, e.functor ⋙ Functor.Elements.π G = p.op := by
  let c : ∀ v : V, G.obj (op (p.obj v)) := fun v => (ω _).symm (cls v _ (Iso.refl _))
  have hc : ∀ {v v' : V} (k : p.obj v' ⟶ p.obj v),
      G.map k.op (c v) = c v' ↔ ∃ m : v' ⟶ v, p.map m = k := by
    intro v v' k
    have h := hmap (p.obj v) (p.obj v') k v (Iso.refl _) v' (Iso.refl _)
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp] at h
    rw [← h, ← (ω (p.obj v')).apply_eq_iff_eq, hω]
    simp only [c, Equiv.apply_symm_apply]
  let Θ : Vᵒᵖ ⥤ G.Elements :=
    { obj := fun v => G.elementsMk (op (p.obj v.unop)) (c v.unop)
      map := fun {v v'} f => ⟨(p.map f.unop).op, (hc _).2 ⟨f.unop, rfl⟩⟩
      map_id := fun v => Functor.Elements.hom_ext (congrArg Quiver.Hom.op (p.map_id _))
      map_comp := fun f g => Functor.Elements.hom_ext (congrArg Quiver.Hom.op (p.map_comp _ _)) }
  have : Θ.Faithful :=
    ⟨fun {v v'} {f g} h => Quiver.Hom.unop_inj (p.map_injective
      (Quiver.Hom.op_inj (congrArg Functor.Elements.Hom.hom h)))⟩
  have : Θ.Full := ⟨fun {v v'} g => by
    obtain ⟨g, hg⟩ := g
    obtain ⟨n, hn⟩ := (hc (v := v.unop) (v' := v'.unop) g.unop).1 hg
    exact ⟨n.op, Functor.Elements.hom_ext (congrArg Quiver.Hom.op hn)⟩⟩
  have : Θ.EssSurj := ⟨fun y => by
    obtain ⟨v, β, hv⟩ := hsurj y.obj.unop (ω _ y.val)
    have h : G.map β.inv.op (c v) = y.val := by
      apply (ω y.obj.unop).injective
      rw [hω, ← hv]
      simp only [c, Equiv.apply_symm_apply]
      exact (hmap _ _ _ _ _ _ _).2 ⟨𝟙 _, by simp⟩
    exact ⟨op v, ⟨Functor.Elements.isoMk (F := G) (x := Θ.obj (op v)) (y := y) β.symm.op h⟩⟩⟩
  have : Θ.IsEquivalence := { }
  exact ⟨Θ.asEquivalence, rfl⟩

end HodgeAtoms.Stack
