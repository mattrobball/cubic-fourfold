module

public import Mathlib.AlgebraicGeometry.Restrict

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

universe u v

/-- A morphism between two pullbacks of the same cospan compatible with the projections is an
isomorphism. -/
private theorem isIso_of_isPullback {C : Type u} [Category.{v} C] {P P' X Y Z : C} {a : P ⟶ X}
    {b : P ⟶ Y} {a' : P' ⟶ X} {b' : P' ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (h' : IsPullback a' b' f g) (k : P ⟶ P') (hka : k ≫ a' = a)
    (hkb : k ≫ b' = b) : IsIso k := by
  have h1 : k = (h.isoIsPullback _ _ h').hom := by
    apply h'.hom_ext
    · rw [hka, IsPullback.isoIsPullback_hom_fst]
    · rw [hkb, IsPullback.isoIsPullback_hom_snd]
  rw [h1]
  infer_instance

/-- A pullback stays a pullback after composing with an isomorphism. -/
private theorem isPullback_isIso_comp {C : Type u} [Category.{v} C] {P P' X Y Z : C} {a : P ⟶ X}
    {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) (k : P' ⟶ P) [IsIso k] :
    IsPullback (k ≫ a) (k ≫ b) f g :=
  h.of_iso (asIso k).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
    (by simp)

variable {V X QV QX : Scheme.{u}} {eta : V ⟶ X} {qV : V ⟶ QV} {qX : X ⟶ QX} {g : QV ⟶ QX}

/-- If a commutative square is cartesian over an open `O` of its lower left corner, it is cartesian
over every scheme mapping into `O`. -/
theorem isPullback_comp_of_range_subset {O : QV.Opens}
    (hO : IsPullback ((qV ⁻¹ᵁ O).ι ≫ eta) (qV ∣_ O) qX (O.ι ≫ g))
    {U W : Scheme.{u}} {j : U ⟶ QV} {i : W ⟶ V} {q : W ⟶ U} (h : IsPullback i q qV j)
    (hj : Set.range j ⊆ (O : Set QV)) : IsPullback (i ≫ eta) q qX (j ≫ g) := by
  have hj' : Set.range j ⊆ Set.range O.ι := by
    rwa [Scheme.Opens.range_ι]
  have hi' : Set.range i ⊆ Set.range (qV ⁻¹ᵁ O).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    change qV (i w) ∈ O
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
    exact hj ⟨q w, rfl⟩
  obtain ⟨j', hj'⟩ : ∃ j', j' ≫ O.ι = j := ⟨_, IsOpenImmersion.lift_fac _ _ hj'⟩
  obtain ⟨i', hi'⟩ : ∃ i', i' ≫ (qV ⁻¹ᵁ O).ι = i := ⟨_, IsOpenImmersion.lift_fac _ _ hi'⟩
  have h1 : IsPullback (qV ⁻¹ᵁ O).ι (qV ∣_ O) qV O.ι := (isPullback_morphismRestrict qV O).flip
  have hw : i' ≫ (qV ∣_ O) = q ≫ j' := by
    rw [← cancel_mono O.ι, Category.assoc, Category.assoc, morphismRestrict_ι, hj',
      ← Category.assoc, hi', h.w]
  have h2 : IsPullback i' q (qV ∣_ O) j' := IsPullback.of_right (by rwa [hi', hj']) hw h1
  have h3 := h2.paste_horiz hO
  rw [← Category.assoc, hi', ← Category.assoc, hj'] at h3
  exact h3

/-- The comparison `F` with a pullback is an isomorphism over the inverse image of an open `O` as
soon as the square is cartesian over `O`. -/
theorem isIso_restrict_of_isPullback {O : QV.Opens}
    (hO : IsPullback ((qV ⁻¹ᵁ O).ι ≫ eta) (qV ∣_ O) qX (O.ι ≫ g))
    {P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ QV} (hP : IsPullback fst snd qX g) (F : V ⟶ P)
    (hF₁ : F ≫ fst = eta) (hF₂ : F ≫ snd = qV) (O' : QV.Opens) (hO' : O' ≤ O) :
    IsIso (F ∣_ (snd ⁻¹ᵁ O')) := by
  have h1 : IsPullback (snd ⁻¹ᵁ O').ι (snd ∣_ O') snd O'.ι :=
    (isPullback_morphismRestrict snd O').flip
  have h2 : IsPullback (F ⁻¹ᵁ snd ⁻¹ᵁ O').ι (F ∣_ (snd ⁻¹ᵁ O')) F (snd ⁻¹ᵁ O').ι :=
    (isPullback_morphismRestrict F (snd ⁻¹ᵁ O')).flip
  have h3 : IsPullback (F ⁻¹ᵁ snd ⁻¹ᵁ O').ι ((F ∣_ (snd ⁻¹ᵁ O')) ≫ (snd ∣_ O')) qV O'.ι := by
    have := h2.paste_vert h1
    rwa [hF₂] at this
  have h4 := isPullback_comp_of_range_subset hO h3 (by
    rw [Scheme.Opens.range_ι]
    exact hO')
  have h5 : IsPullback ((snd ⁻¹ᵁ O').ι ≫ fst) (snd ∣_ O') qX (O'.ι ≫ g) := h1.paste_horiz hP
  refine isIso_of_isPullback h4 h5 _ ?_ rfl
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hF₁]

/-- If the comparison `F` with a pullback is an isomorphism over the inverse image of an open `O`,
then the square is cartesian over `O`. -/
theorem isPullback_of_isIso_restrict {O : QV.Opens}
    {P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ QV} (hP : IsPullback fst snd qX g) (F : V ⟶ P)
    (hF₁ : F ≫ fst = eta) (hF₂ : F ≫ snd = qV) (h : IsIso (F ∣_ (snd ⁻¹ᵁ O))) :
    IsPullback ((qV ⁻¹ᵁ O).ι ≫ eta) (qV ∣_ O) qX (O.ι ≫ g) := by
  subst hF₁ hF₂
  have h1 : IsPullback (snd ⁻¹ᵁ O).ι (snd ∣_ O) snd O.ι :=
    (isPullback_morphismRestrict snd O).flip
  have h5 : IsPullback ((snd ⁻¹ᵁ O).ι ≫ fst) (snd ∣_ O) qX (O.ι ≫ g) := h1.paste_horiz hP
  have h6 := isPullback_isIso_comp h5 (F ∣_ (snd ⁻¹ᵁ O))
  have h7 : (F ∣_ (snd ⁻¹ᵁ O)) ≫ (snd ⁻¹ᵁ O).ι ≫ fst = (F ⁻¹ᵁ snd ⁻¹ᵁ O).ι ≫ F ≫ fst :=
    morphismRestrict_ι_assoc F (snd ⁻¹ᵁ O) fst
  rw [h7] at h6
  rw [morphismRestrict_comp]
  exact h6

end HodgeAtoms
