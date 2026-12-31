module

public import StacksFrontier.AlgebraicGeometry.Etale.UnramifiedTopological.Sections
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A section contained in a closed subscheme unramified over the base
equals that subscheme in an open neighborhood inside any prescribed open
containing the section. -/
theorem qrrCoverResidue_sectionOpen {B Z N : Scheme.{0}} (g : B ⟶ Z) (s : Z ⟶ B)
    (hs : s ≫ g = 𝟙 Z) (i : N ⟶ B) [AlgebraicGeometry.IsClosedImmersion i]
    (t : Z ⟶ N) (ht : t ≫ i = s) (hu : Stacks.AlgebraicGeometry.Unramified (i ≫ g))
    (V : B.Opens) (hv : Set.range s ⊆ (V : Set B)) :
    ∃ (U : B.Opens) (_ : U ≤ V) (s' : Z ⟶ U.toScheme),
      s' ≫ U.ι = s ∧ IsPullback t s' i U.ι := by
  have : IsOpenImmersion t :=
    Stacks.AlgebraicGeometry.Unramified.section_isOpenImmersion (i ≫ g) t
      (by rw [← Category.assoc, ht, hs])
  have hc : IsClosed (i '' (Set.range t)ᶜ) :=
    i.isClosedEmbedding.isClosedMap _ t.isOpenEmbedding.isOpen_range.isClosed_compl
  let U : B.Opens := V ⊓ ⟨_, hc.isOpen_compl⟩
  have hh (z : Z) : i (t z) = s z := congrArg (fun f : Z ⟶ B => f z) ht
  have hU : Set.range s ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    refine ⟨hv ⟨z,rfl⟩, ?_⟩
    rintro ⟨y,hy,he⟩
    exact hy ⟨z,i.isClosedEmbedding.injective ((hh z).trans he.symm)⟩
  let s' := IsOpenImmersion.lift U.ι s hU
  have es : s' ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  refine ⟨U,inf_le_left,s',es, (IsOpenImmersion.isPullback s' t U.ι i (ht.trans es.symm) ?_).flip⟩
  ext y
  change i y ∈ Set.range U.ι ↔ y ∈ Set.range t
  constructor
  · intro hy
    rw [Scheme.Opens.range_ι] at hy
    by_contra h
    exact hy.2 ⟨y,h,rfl⟩
  · rintro ⟨z,rfl⟩
    exact hU ⟨z,(hh z).symm⟩

end HodgeAtoms
