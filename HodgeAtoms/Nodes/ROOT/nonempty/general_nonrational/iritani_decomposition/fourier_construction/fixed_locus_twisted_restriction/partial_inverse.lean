module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invert_four
import Mathlib.Tactic.Abel

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Two partial tests detect invertibility of a cone endomorphism when
their common kernel consists of endomorphisms of fourth power zero. -/
theorem bigJFixed_partial_inverse {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {U V S K : C} {a : U ⟶ V} {b : V ⟶ S} {j : S ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a b j ∈ distTriang _) (r : U ⟶ K)
    (u : U ⟶ U) (v : V ⟶ V) (k : K ⟶ K) (f : S ⟶ S)
    [IsIso u] [IsIso v] [IsIso k]
    (ha : u ≫ a = a ≫ v) (hr : u ≫ r = r ≫ k)
    (hb : v ≫ b = b ≫ f) (hj : f ≫ j ≫ r⟦(1 : ℤ)⟧' = j ≫ r⟦(1 : ℤ)⟧' ≫ k⟦(1 : ℤ)⟧')
    (nil : ∀ x : S ⟶ S, b ≫ x = 0 → x ≫ j ≫ r⟦(1 : ℤ)⟧' = 0 → x ≫ x ≫ x ≫ x = 0) :
    IsIso f := by
  obtain ⟨g, hg, hgj⟩ : ∃ g : S ⟶ S, b ≫ g = v ≫ b ∧ j ≫ u⟦(1 : ℤ)⟧' = g ≫ j :=
    complete_distinguished_triangle_morphism _ _ full full u v ha.symm
  let φ : Triangle.mk a b j ⟶ Triangle.mk a b j := ⟨u,v,g,ha.symm,hg,hgj⟩
  have ig : IsIso g := isIso₃_of_isIso₁₂ φ full full
    (inferInstanceAs (IsIso u)) (inferInstanceAs (IsIso v))
  let x := (inv g ≫ f) - 𝟙 S
  have hx : x ≫ x ≫ x ≫ x = 0 := by
    apply nil
    · have eq : b ≫ inv g = inv v ≫ b := by
        apply (cancel_mono g).mp
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, hg,
          IsIso.inv_hom_id_assoc]
      unfold x
      rw [Preadditive.comp_sub, ← Category.assoc, eq, Category.assoc, ← hb,
        IsIso.inv_hom_id_assoc, Category.comp_id, sub_self]
    · unfold x
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hj,
        ← Functor.map_comp, ← hr, Functor.map_comp, ← Category.assoc j, hgj,
        Category.assoc, IsIso.inv_hom_id_assoc, sub_self]
  have h := bigJFixed_invert_four x hx
  have hx' : 𝟙 S + x = inv g ≫ f := by unfold x; abel
  rw [hx'] at h
  have hh : IsIso (g ≫ inv g ≫ f) := IsIso.comp_isIso
  rwa [IsIso.hom_inv_id_assoc] at hh

end HodgeAtoms.Stack
