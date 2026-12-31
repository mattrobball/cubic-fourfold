module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.arrow_square

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Transfer the object and arrow tests for a common open through a family of
fully faithful presentations. Distinct target fibres have no arrows between them. -/
theorem slicePresentation_transfer_open
    {I : Type*} {C D : I → Type*} [∀ i, Category (C i)] [∀ i, Category (D i)]
    {A B : Type*} [Category A] [Category B]
    (J : ∀ i, C i ⥤ A) (K : ∀ i, D i ⥤ B)
    (hJ : ∀ i, (J i).FullyFaithful) (hK : ∀ i, (K i).FullyFaithful)
    (coverA : ∀ a, ∃ i x, Nonempty ((J i).obj x ≅ a))
    (coverB : ∀ b, ∃ i y, Nonempty ((K i).obj y ≅ b))
    (sep : ∀ i j x y, ((K i).obj x ⟶ (K j).obj y) → i = j)
    (iso : ∀ {a b : B} (f : a ⟶ b), IsIso f)
    (r : ∀ i, C i ⥤ D i) (R : A ⥤ B)
    (e : ∀ i, J i ⋙ R ≅ r i ⋙ K i)
    (E : A → Prop) (O : B → Prop)
    (F : ∀ i, C i → Prop) (U : ∀ i, D i → Prop)
    (hE : ∀ i x a, ((J i).obj x ≅ a) → (E a ↔ F i x))
    (hO : ∀ i y b, ((K i).obj y ≅ b) → (O b ↔ U i y))
    (surj : ∀ i y, U i y → ∃ x, F i x ∧ Nonempty ((r i).obj x ⟶ y))
    (bij : ∀ i x y, F i x → F i y → U i ((r i).obj x) → U i ((r i).obj y) →
      Function.Bijective (fun f : x ⟶ y => (r i).map f)) :
    (∀ b, O b → ∃ a, E a ∧ Nonempty (R.obj a ≅ b)) ∧
    ∀ a b, E a → E b → O (R.obj a) → O (R.obj b) →
      Function.Bijective (fun f : a ⟶ b => R.map f) := by
  constructor
  · intro b hb
    obtain ⟨i,y,⟨v⟩⟩ := coverB b
    obtain ⟨x,hx,⟨f⟩⟩ := surj i y ((hO i y b v).mp hb)
    have := iso ((K i).map f)
    exact ⟨_, (hE i x _ (Iso.refl _)).mpr hx,
      ⟨(e i).app x ≪≫ asIso ((K i).map f) ≪≫ v⟩⟩
  · intro a b ha hb ho hp
    obtain ⟨i,x,⟨u⟩⟩ := coverA a
    obtain ⟨j,y,⟨v⟩⟩ := coverA b
    let l := ((e i).app x).symm ≪≫ R.mapIso u
    let m := ((e j).app y).symm ≪≫ R.mapIso v
    by_cases h : i = j
    · subst j
      apply (bijective_of_comparison_square (r i) R (J i) (K i) (e i) x y u v
        ((hJ i).map_bijective _ _) ((hK i).map_bijective _ _)).mp
      exact bij i x y ((hE i x a u).mp ha) ((hE i y b v).mp hb)
        ((hO i _ _ l).mp ho) ((hO i _ _ m).mp hp)
    · have no (g : R.obj a ⟶ R.obj b) : False :=
        h (sep i j _ _ (l.hom ≫ g ≫ m.inv))
      exact ⟨fun {f _} _ => (no (R.map f)).elim, fun g => (no g).elim⟩

end HodgeAtoms.Stack
