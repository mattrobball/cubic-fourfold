module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_transport
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.vertical_extension

public section
open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory MonObj Obj

namespace HodgeAtoms.Stack

universe u w z
variable {B : Type*} [Category* B] {P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}
  [∀ b, IsGroupoid (P.obj b)] {U : Scheme.{u}} (H : Grp (Over U))
  (Z : (Over U)ᵒᵖ ⥤ P.Grothendieck)
  (L : ∀ D : Over U, (D ⟶ H.X) → ((Z.obj (op D)).base ⟶ (Z.obj (op D)).base))

/-- Pull back the universal loop and divide by its restriction at the identity. -/
theorem groth_normalized_loops
    (hn : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
      L D a ≫ (Z.map f.op).base = (Z.map f.op).base ≫ L E (f ≫ a))
    (ho : ∀ D, L D 1 = 𝟙 _)
    (l : Z.obj (op H.X) ⟶ Z.obj (op H.X)) (hl : l.base = L H.X (𝟙 _)) :
    ∃ m : ∀ D a, {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = L D a},
      (∀ D, (m D 1).val = 𝟙 _) ∧
      ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
        (m D a).val ≫ Z.map f.op = Z.map f.op ≫ (m E (f ≫ a)).val := by
  have raw (D : Over U) (a : D ⟶ H.X) :=
    (groth_existsUnique_factor (Z.map a.op) (l ≫ Z.map a.op) (L D a) (by
      change _ = l.base ≫ _
      rw [hl, hn, Category.comp_id])).exists
  choose r hr using raw
  have nat {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X) :
      r D a ≫ Z.map f.op = Z.map f.op ≫ r E (f ≫ a) := by
    apply groth_cancel (Z.map a.op)
    · change (r D a).base ≫ _ = _ ≫ (r E _).base
      rw [(hr D a).1, (hr E _).1, hn]
    · rw [← Category.assoc, (hr D a).2, Category.assoc, ← Z.map_comp,
        ← Category.assoc, ← Z.map_comp, ← op_comp, (hr E _).2]
  have norm (D : Over U) (a : D ⟶ H.X) :=
    (groth_existsUnique_factor (r D 1) (r D a) (L D a) (by
      rw [(hr D 1).1, ho, Category.id_comp, (hr D a).1])).exists
  choose m hm using norm
  refine ⟨fun D a => ⟨m D a, (hm D a).1⟩, ?_, ?_⟩
  · intro D
    exact groth_cancel (r D 1) (m D 1) (𝟙 _) ((hm D 1).1.trans (ho D))
      ((hm D 1).2.trans (Category.comp_id _).symm)
  · intro D E f a
    change m D a ≫ _ = _ ≫ m E _
    apply groth_cancel (r D 1)
    · change (m D a).base ≫ _ = _ ≫ (m E _).base
      rw [(hm D a).1, (hm E _).1, hn]
    · have hn1 : r D 1 ≫ Z.map f.op = Z.map f.op ≫ r E 1 := by
        simpa using nat f 1
      rw [← Category.assoc, (hm D a).2, nat, ← Category.assoc, hn1, Category.assoc, (hm E _).2]

/-- Vary the second label in a universal family and test equality at the unit. -/
theorem groth_loops_mul_of_unit_test
    (hmul : ∀ D a b, L D (a * b) = L D a ≫ L D b)
    (m : ∀ D a, {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = L D a})
    (ho : ∀ D, (m D 1).val = 𝟙 _)
    (hn : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
      (m D a).val ≫ Z.map f.op = Z.map f.op ≫ (m E (f ≫ a)).val)
    (test : ∀ D : Over U, ∃ (E : Over U) (π : E ⟶ D) (e : D ⟶ E) (t : E ⟶ H.X),
      e ≫ π = 𝟙 _ ∧ e ≫ t = 1 ∧
      (∀ b : D ⟶ H.X, ∃ v : D ⟶ E, v ≫ π = 𝟙 _ ∧ v ≫ t = b) ∧
      (P.map (Z.map e.op).base.toLoc).toFunctor.Faithful) :
    ∀ D a b, (m D (a * b)).val = (m D a).val ≫ (m D b).val := by
  intro D a b
  obtain ⟨E, π, e, t, he, ht, all, hf⟩ := test D
  have eq : (m E ((π ≫ a) * t)).val = (m E (π ≫ a)).val ≫ (m E t).val := by
    apply groth_cancel_faithful (Z.map e.op) hf
    · exact (m E _).property.trans ((hmul E _ _).trans
        (congrArg₂ (· ≫ ·) (m E _).property.symm (m E _).property.symm))
    · rw [Category.assoc, hn e t, ← Category.assoc, hn e (π ≫ a), Category.assoc, hn,
        MonObj.comp_mul, ht, mul_one, ho, Category.comp_id]
  obtain ⟨v, hv, hb⟩ := all b
  apply groth_cancel (Z.map v.op)
  · exact (m D _).property.trans ((hmul D _ _).trans
      (congrArg₂ (· ≫ ·) (m D _).property.symm (m D _).property.symm))
  · have h := congrArg (fun l => l ≫ Z.map v.op) eq
    rw [Category.assoc, hn v t, ← Category.assoc, hn v (π ≫ a), Category.assoc, hn,
      MonObj.comp_mul, hb, ← Category.assoc v, hv, Category.id_comp] at h
    exact h

end HodgeAtoms.Stack
