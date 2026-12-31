module

public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe v w z u

/-- Arrows of the covariant total category of a groupoid-valued pseudofunctor correspond to
arrows in the opposite direction of the contravariant total category, functorially. -/
theorem exists_labelledFlip {D : Type u} [Category.{v} D] (P : LocallyDiscrete D ⥤ᵖ Cat.{w, z})
    [∀ d, IsGroupoid (P.obj d)] :
    ∃ flip : ∀ {a b : Pseudofunctor.Grothendieck P}, (a ⟶ b) →
        ((⟨op b.base, b.fiber⟩ : LabelledTotal P) ⟶ ⟨op a.base, a.fiber⟩),
      (∀ {a b : Pseudofunctor.Grothendieck P} (m : a ⟶ b), (flip m).base = m.base.op) ∧
      (∀ a : Pseudofunctor.Grothendieck P, flip (𝟙 a) = 𝟙 _) ∧
      (∀ {a b c : Pseudofunctor.Grothendieck P} (m : a ⟶ b) (m' : b ⟶ c),
        flip (m ≫ m') = flip m' ≫ flip m) ∧
      ∀ {a b : Pseudofunctor.Grothendieck P} (m m' : a ⟶ b), flip m = flip m' → m = m' := by
  let Φ := grothSectionFunctor P (unopUnop D)
  let t (a : Pseudofunctor.Grothendieck P) : LabelledTotal P := ⟨op a.base, a.fiber⟩
  have ex {a b : Pseudofunctor.Grothendieck P} (m : a ⟶ b) :
      ∃! h : t b ⟶ t a, h.base = m.base.op ∧ Φ.map h.op = m :=
    grothSectionFunctor_existsUnique_map P (unopUnop D) (z := t b) (z' := t a) m.base.op m
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  choose flip hflip huniq using @ex
  refine ⟨fun {_ _} m => flip m, fun {_ _} m => (hflip m).1, fun a => ?_, fun {_ _ _} m m' => ?_,
    fun {_ _} m m' h => ?_⟩
  · exact (huniq (𝟙 a) (𝟙 (t a)) ⟨rfl, Φ.map_id (op (t a))⟩).symm
  · refine (huniq (m ≫ m') (flip m' ≫ flip m) ⟨?_, ?_⟩).symm
    · exact congrArg₂ (fun p q => p ≫ q) (hflip m').1 (hflip m).1
    · exact (Φ.map_comp (flip m).op (flip m').op).trans
        (congrArg₂ (fun p q => p ≫ q) (hflip m).2 (hflip m').2)
  · exact (hflip m).2.symm.trans ((congrArg (fun q => Φ.map q.op) h).trans (hflip m').2)

end HodgeAtoms.Stack
