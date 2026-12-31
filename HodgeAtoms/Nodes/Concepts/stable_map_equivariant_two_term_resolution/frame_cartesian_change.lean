module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_aut_laws

public noncomputable section
open CategoryTheory

namespace HodgeAtoms

universe u v
variable {C : Type*} [Category* C] (D : C → Type u) [∀ T, Category.{v} (D T)]
    (X : ∀ T, D T) {U W U' W' : C}
    (π : W ⟶ U) (Y : ∀ T, (T ⟶ U) → D T)
    (b : ∀ T (p : T ⟶ U), {x : T ⟶ W // x ≫ π = p} ≃ (X T ≅ Y T p))
    (π' : W' ⟶ U') (Y' : ∀ T, (T ⟶ U') → D T)
    (b' : ∀ T (p : T ⟶ U'), {x : T ⟶ W' // x ≫ π' = p} ≃ (X T ≅ Y' T p))
    (k : U ⟶ U') (β : ∀ T (p : T ⟶ U), Y T p ≅ Y' T (p ≫ k))

set_option backward.isDefEq.respectTransparency false in
/-- A square of represented families is cartesian if its effect on each comparison fibre is postcomposition by an isomorphism. -/
theorem frameIsoChartPullback
    (f : W ⟶ W') (hf : f ≫ π' = π ≫ k)
    (hc : ∀ T (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}),
      b' T (p ≫ k) ⟨x.val ≫ f, by rw [Category.assoc,hf,← Category.assoc,x.property]⟩ =
        b T p x ≪≫ β T p) :
    IsPullback f π π' k := by
  refine IsPullback.mk' hf ?_ ?_
  · intro T x y hx hy
    let p := y ≫ π
    let a : {t : T ⟶ W // t ≫ π = p} := ⟨x,hy⟩
    let c : {t : T ⟶ W // t ≫ π = p} := ⟨y,rfl⟩
    have h : b T p a ≪≫ β T p = b T p c ≪≫ β T p := by
      rw [← hc T p a,← hc T p c]
      exact congrArg (b' T (p ≫ k)) (Subtype.ext hx)
    have he : b T p a = b T p c := by
      simpa using congrArg (fun u => u ≪≫ (β T p).symm) h
    exact congrArg Subtype.val ((b T p).injective he)
  · intro T x p h
    let y : {t : T ⟶ W' // t ≫ π' = p ≫ k} := ⟨x,h⟩
    let a := (b T p).symm (b' T (p ≫ k) y ≪≫ (β T p).symm)
    refine ⟨a.val,?_,a.property⟩
    have e := hc T p a
    have e' : b T p a ≪≫ β T p = b' T (p ≫ k) y := by simp [a]
    exact congrArg Subtype.val ((b' T (p ≫ k)).injective (e.trans e'))

set_option backward.isDefEq.respectTransparency false in
/-- A natural family of postcomposition isomorphisms between represented comparison fibres is induced by a cartesian map between the representing objects. -/
theorem framePointChangeExists
    (F : ∀ {T T' : C}, (T' ⟶ T) → D T ⥤ D T')
    (l : ∀ {T T' : C} (g : T' ⟶ T), X T' ≅ (F g).obj (X T))
    (r : ∀ {T T' : C} (g : T' ⟶ T) (p : T ⟶ U) (q : T' ⟶ U),
      g ≫ p = q → (Y T' q ≅ (F g).obj (Y T p)))
    (r' : ∀ {T T' : C} (g : T' ⟶ T) (p : T ⟶ U') (q : T' ⟶ U'),
      g ≫ p = q → (Y' T' q ≅ (F g).obj (Y' T p)))
    (hb : ∀ {T T' : C} (g : T' ⟶ T) (p : T ⟶ U) (q : T' ⟶ U) (h : g ≫ p = q)
      (x : {x : T ⟶ W // x ≫ π = p}),
      b T' q ⟨g ≫ x.val, by rw [Category.assoc,x.property,h]⟩ =
        l g ≪≫ (F g).mapIso (b T p x) ≪≫ (r g p q h).symm)
    (hb' : ∀ {T T' : C} (g : T' ⟶ T) (p : T ⟶ U') (q : T' ⟶ U') (h : g ≫ p = q)
      (x : {x : T ⟶ W' // x ≫ π' = p}),
      b' T' q ⟨g ≫ x.val, by rw [Category.assoc,x.property,h]⟩ =
        l g ≪≫ (F g).mapIso (b' T p x) ≪≫ (r' g p q h).symm)
    (hβ : ∀ {T T' : C} (g : T' ⟶ T) (p : T ⟶ U) (q : T' ⟶ U) (h : g ≫ p = q),
      r g p q h ≪≫ (F g).mapIso (β T p) = β T' q ≪≫
        r' g (p ≫ k) (q ≫ k) (by rw [← Category.assoc,h])) :
    ∃ (f : W ⟶ W') (hf : f ≫ π' = π ≫ k), IsPullback f π π' k ∧
      ∀ T (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}),
      b' T (p ≫ k) ⟨x.val ≫ f, by rw [Category.assoc,hf,← Category.assoc,x.property]⟩ =
        b T p x ≪≫ β T p := by
  let x : {x : W ⟶ W // x ≫ π = π} := ⟨𝟙 W,Category.id_comp π⟩
  let y := (b' W (π ≫ k)).symm (b W π x ≪≫ β W π)
  have hy : b' W (π ≫ k) y = b W π x ≪≫ β W π := Equiv.apply_symm_apply _ _
  let f := y.val
  have hf : f ≫ π' = π ≫ k := y.property
  have hc : ∀ T (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}),
      b' T (p ≫ k) ⟨x.val ≫ f, by rw [Category.assoc,hf,← Category.assoc,x.property]⟩ =
        b T p x ≪≫ β T p := by
    intro T p a
    have ha : b T p a = l a.val ≪≫ (F a.val).mapIso (b W π x) ≪≫
        (r a.val π p a.property).symm := by
      rw [← hb a.val π p a.property x]
      exact congrArg (b T p) (Subtype.ext (Category.comp_id a.val).symm)
    have h : a.val ≫ π ≫ k = p ≫ k := by rw [← Category.assoc,a.property]
    change b' T (p ≫ k) ⟨a.val ≫ y.val,_⟩ = _
    rw [hb' a.val (π ≫ k) (p ≫ k) h y,hy,ha]
    have he := congrArg Iso.hom (hβ a.val π p a.property)
    simp only [Iso.trans_hom,Functor.mapIso_hom] at he
    apply Iso.ext
    simp only [Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp,Iso.symm_hom,Category.assoc]
    have hβ' := congrArg (fun g => (r a.val π p a.property).inv ≫ g ≫
      (r' a.val (π ≫ k) (p ≫ k) h).inv) he
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.inv_hom_id_assoc] at hβ'
    rw [hβ']
  exact ⟨f,hf,frameIsoChartPullback D X π Y b π' Y' b' k β f hf hc,hc⟩

end HodgeAtoms
