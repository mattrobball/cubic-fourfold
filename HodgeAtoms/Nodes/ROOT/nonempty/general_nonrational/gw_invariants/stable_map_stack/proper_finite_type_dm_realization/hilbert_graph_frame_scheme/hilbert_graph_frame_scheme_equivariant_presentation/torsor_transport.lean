module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.torsor_trivialization

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe v u

namespace HodgeAtoms

/-- Transport an action along an isomorphism of the acted-on object: the transported action is
computed by the original one. -/
@[blueprint "exists_transport_smul"]
theorem exists_transport_smul {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    {G Q P : C} [MonObj G] [a : ModObj G Q] (e : Q ≅ P) :
    ∃ action : ModObj G P, ∀ (S : C) (g : S ⟶ G) (x : S ⟶ P),
      letI := action
      g • x = (g • (x ≫ e.inv)) ≫ e.hom := by
  have : IsMonHom (Iso.refl G).hom := inferInstanceAs (IsMonHom (𝟙 G))
  refine ⟨ModObj.ofIso (Iso.refl G) e, fun S g x => ?_⟩
  change lift g x ≫ ((𝟙 G ⊗ₘ e.inv) ≫ a.smul ≫ e.hom) =
    (lift g (x ≫ e.inv) ≫ a.smul) ≫ e.hom
  rw [lift_map_assoc, Category.comp_id, Category.assoc]

/-- Transport a free and transitive action along an isomorphism: the transported action is
computed by the original one, and the image of a point trivializes it. -/
@[blueprint "exists_iso_of_existsUnique_smul_transport"]
theorem exists_iso_of_existsUnique_smul_transport {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {G Q P : C} [MonObj G] [a : ModObj G Q] (e : Q ≅ P)
    (p₀ : 𝟙_ C ⟶ Q) (h : ∀ (S : C) (x y : S ⟶ Q), ∃! g : S ⟶ G, g • x = y) :
    ∃ action : ModObj G P, (∀ (S : C) (g : S ⟶ G) (x : S ⟶ P),
      letI := action
      g • x = (g • (x ≫ e.inv)) ≫ e.hom) ∧
    ∃ i : P ≅ G, (p₀ ≫ e.hom) ≫ i.hom = 1 ∧ action.smul ≫ i.hom = (G ◁ i.hom) ≫ MonObj.mul ∧
      ∀ (S : C) (x y : S ⟶ P),
        letI := action
        ∃! g : S ⟶ G, g • x = y := by
  obtain ⟨action, key⟩ := exists_transport_smul (G := G) e
  refine ⟨action, key, ?_⟩
  letI := action
  have hP : ∀ (S : C) (x y : S ⟶ P), ∃! g : S ⟶ G, g • x = y := by
    intro S x y
    obtain ⟨g, hg, hu⟩ := h S (x ≫ e.inv) (y ≫ e.inv)
    refine ⟨g, ?_, fun g' hg' => hu g' ?_⟩
    · change g • x = y
      rw [key, hg, Category.assoc, e.inv_hom_id, Category.comp_id]
    · change g' • x = y at hg'
      change g' • (x ≫ e.inv) = y ≫ e.inv
      rw [← hg', key, Category.assoc, e.hom_inv_id, Category.comp_id]
  obtain ⟨i, hi1, hi2⟩ := exists_iso_of_existsUnique_smul (p₀ ≫ e.hom) hP
  exact ⟨i, hi1, hi2, hP⟩

end HodgeAtoms
