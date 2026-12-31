module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.DescentFullyFaithful

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- An etale map with a chosen section over a closed centre can be
restricted to an open containing the section so that this is the full
scheme-theoretic inverse image of the centre. -/
theorem regularSpecialization_isolateSection {T X Y : Scheme.{0}}
    (i : T ⟶ Y) [IsClosedImmersion i] (j : T ⟶ X) (p : X ⟶ Y) [Etale p]
    (h : j ≫ p = i) :
    ∃ (U : X.Opens) (k : T ⟶ U.toScheme), k ≫ U.ι = j ∧
      IsPullback k (𝟙 T) (U.ι ≫ p) i := by
  let a := pullback.fst p i
  let b := pullback.snd p i
  let s := pullback.lift j (𝟙 T) (by rw [h, Category.id_comp] : j ≫ p = 𝟙 T ≫ i)
  have hs : s ≫ a = j := pullback.lift_fst _ _ _
  have ht : s ≫ b = 𝟙 T := pullback.lift_snd _ _ _
  have : IsOpenImmersion s := Stacks.AlgebraicGeometry.isOpenImmersion_of_section_of_etale b s ht
  obtain ⟨W, hw, he⟩ := a.isClosedEmbedding.isInducing.isOpen_iff.mp s.opensRange.isOpen
  let U : X.Opens := ⟨W, hw⟩
  have mem (x : (pullback p i : Scheme.{0})) : a x ∈ U ↔ x ∈ Set.range s := by
    change x ∈ a ⁻¹' W ↔ _
    rw [he]
    rfl
  have sub : Set.range j ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    rw [← hs]
    exact (mem (s t)).mpr (Set.mem_range_self t)
  let k := IsOpenImmersion.lift U.ι j sub
  have hk : k ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  refine ⟨U, k, hk, IsPullback.mk' (by rw [← Category.assoc, hk, h, Category.id_comp])
    (fun _ _ _ _ eq => by simpa using eq) ?_⟩
  intro Z f g e
  let l := pullback.lift (f ≫ U.ι) g (by rw [Category.assoc, e] : (f ≫ U.ι) ≫ p = g ≫ i)
  have hl : l ≫ a = f ≫ U.ι := pullback.lift_fst _ _ _
  have hr : l ≫ b = g := pullback.lift_snd _ _ _
  have sl : Set.range l ⊆ Set.range s := by
    rintro _ ⟨z, rfl⟩
    apply (mem (l z)).mp
    change (l ≫ a) z ∈ U
    rw [hl]
    exact (f z).property
  let m := IsOpenImmersion.lift s l sl
  have hm : m ≫ s = l := IsOpenImmersion.lift_fac _ _ _
  refine ⟨m, (cancel_mono U.ι).mp ?_, ?_⟩
  · rw [Category.assoc, hk, ← hs, ← Category.assoc, hm, hl]
  · rw [← ht, ← Category.assoc, hm, hr]

end HodgeAtoms.Stack
