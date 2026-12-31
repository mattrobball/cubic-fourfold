module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_sections
import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section
open CategoryTheory Limits AlgebraicGeometry
namespace HodgeAtoms
universe u

/-- A singular point away from the common closed subscheme is singular on one side. -/
theorem exists_singular_of_pushout {Z X Y P S : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y} {a : X ⟶ P}
    {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion a]
    [IsClosedImmersion b] (h : IsPushout i j a b) (f : P ⟶ S) [LocallyOfFinitePresentation f]
    [LocallyOfFinitePresentation (a ≫ f)] [LocallyOfFinitePresentation (b ≫ f)]
    (p : P) (hp : p ∉ f.smoothLocus) (hne : p ∉ Set.range (i ≫ a)) :
    (∃ x : X, x ∉ (a ≫ f).smoothLocus) ∨ ∃ y : Y, y ∉ (b ≫ f).smoothLocus := by
  have side {A B : Scheme.{u}} {s : Z ⟶ A} {t : Z ⟶ B} {l : A ⟶ P} {r : B ⟶ P}
      [IsClosedImmersion s] [IsClosedImmersion t] [IsClosedImmersion l] [IsClosedImmersion r]
      [LocallyOfFinitePresentation (l ≫ f)] (sq : IsPushout s t l r) (ho : p ∉ Set.range r) :
      ∃ x : A, x ∉ (l ≫ f).smoothLocus := by
    let U : P.Opens := ⟨(Set.range r)ᶜ, (Scheme.Hom.isClosedEmbedding r).isClosed_range.isOpen_compl⟩
    have hu : r ⁻¹ᵁ U = ⊥ := by
      ext y
      exact ⟨fun h => h ⟨y, rfl⟩, fun h => h.elim⟩
    have : IsIso (l ∣_ U) :=
      Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_isPushout_of_preimage_eq_bot sq U hu
    let v := inv (l ∣_ U) ≫ (l ⁻¹ᵁ U).ι
    have hv : v ≫ l = U.ι := by
      dsimp only [v]
      rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    let z : U.toScheme := ⟨p, ho⟩
    refine ⟨v z, fun hz => hp ?_⟩
    change z ∈ v ⁻¹ᵁ (l ≫ f).smoothLocus at hz
    have eq : v ≫ l ≫ f = U.ι ≫ f := by rw [← Category.assoc, hv]
    rw [Scheme.Hom.preimage_smoothLocus_eq] at hz
    simp only [eq, ← Scheme.Hom.preimage_smoothLocus_eq U.ι f] at hz
    exact hz
  by_cases hb : p ∈ Set.range b
  · right
    apply side h.flip
    rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := (Stack.range_of_isPushout h x).mp hb
    exact hne ⟨z, rfl⟩
  · exact Or.inl (side h hb)

end HodgeAtoms
