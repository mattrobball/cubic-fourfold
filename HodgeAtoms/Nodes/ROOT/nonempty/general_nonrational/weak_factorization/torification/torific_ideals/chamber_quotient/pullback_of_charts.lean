module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# A cartesian square from open charts

A commutative square of schemes with integral source and separated left side is cartesian as soon as
it is cartesian on opens of the source over the members of an open cover of the target.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- Let `f : P ⟶ Z` be separated and `P` integral. If an open `D` of `P` is mapped isomorphically
onto an open `W` of `Z`, then `f` is an isomorphism over `W`. -/
private theorem isIso_morphismRestrict_of_chart {P Z : Scheme.{u}} [IsIntegral P] (f : P ⟶ Z)
    [IsSeparated f] (D : P.Opens) (W : Z.Opens) (d : D.toScheme ⟶ W.toScheme)
    (hd : d ≫ W.ι = D.ι ≫ f) (k : W.toScheme ⟶ D.toScheme) (hdk : d ≫ k = 𝟙 _)
    (hk : k ≫ D.ι ≫ f = W.ι) : IsIso (f ∣_ W) := by
  have hle : D ≤ f ⁻¹ᵁ W := fun x hx => by
    have h1 : W.ι (d ⟨x, hx⟩) = f x := congrArg (fun q : D.toScheme ⟶ Z => q ⟨x, hx⟩) hd
    change f x ∈ W
    rw [← h1]
    exact (d ⟨x, hx⟩).2
  have hi : P.homOfLE hle ≫ (f ∣_ W) = d := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc, hd]
  have hdom : IsDominant (P.homOfLE hle) := by
    refine ⟨?_⟩
    rcases isEmpty_or_nonempty (f ⁻¹ᵁ W).toScheme with h | ⟨⟨t⟩⟩
    · exact fun x => (h.false x).elim
    · have : Nonempty (f ⁻¹ᵁ W).toScheme := ⟨t⟩
      have : IsIntegral (f ⁻¹ᵁ W).toScheme := isIntegral_of_isOpenImmersion (f ⁻¹ᵁ W).ι
      have : Nonempty D.toScheme := ⟨k ((f ∣_ W) t)⟩
      have h1 : PreirreducibleSpace (f ⁻¹ᵁ W).toScheme := inferInstance
      exact IsOpen.dense (X := (f ⁻¹ᵁ W).toScheme)
        (P.homOfLE hle).isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  have h1 : (f ⁻¹ᵁ W).ι = (f ∣_ W) ≫ k ≫ D.ι := by
    refine ext_of_isDominant_of_isSeparated f ?_ (P.homOfLE hle) ?_
    · rw [Category.assoc, Category.assoc, hk, morphismRestrict_ι]
    · rw [Scheme.homOfLE_ι, reassoc_of% hi, reassoc_of% hdk]
  refine ⟨k ≫ P.homOfLE hle, ?_, ?_⟩
  · rw [← cancel_mono (f ⁻¹ᵁ W).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, Category.id_comp,
      ← h1]
  · rw [Category.assoc, hi, ← cancel_mono W.ι, Category.assoc, hd, hk, Category.id_comp]

/-- Let `g ≫ r = a ≫ e` be a commutative square with `P` integral and `a` separated. Let `j s` be
open immersions that cover `X` and `D s` opens of `P` that `g` maps into the images of `j s`, such
that the restricted squares are cartesian. Then the square is cartesian. -/
theorem isPullback_of_open_charts {P X Q S : Scheme.{u}} [IsIntegral P] (g : P ⟶ X) (a : P ⟶ Q)
    (r : X ⟶ S) (e : Q ⟶ S) [IsSeparated a] (h : g ≫ r = a ≫ e) {I : Type*} (D : I → P.Opens)
    {Xs : I → Scheme.{u}} (j : ∀ s, Xs s ⟶ X) [∀ s, IsOpenImmersion (j s)]
    (hj : ⨆ s, (j s).opensRange = ⊤) (θ : ∀ s, (D s).toScheme ⟶ Xs s)
    (hθ : ∀ s, θ s ≫ j s = (D s).ι ≫ g)
    (hsq : ∀ s, IsPullback (θ s) ((D s).ι ≫ a) (j s ≫ r) e) : IsPullback g a r e := by
  obtain ⟨f, hf1, hf2⟩ : ∃ f : P ⟶ pullback r e, f ≫ pullback.fst r e = g ∧
      f ≫ pullback.snd r e = a := ⟨pullback.lift g a h, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _⟩
  have : IsSeparated (f ≫ pullback.snd r e) := hf2.symm ▸ inferInstance
  have : IsSeparated f := .of_comp f (pullback.snd r e)
  have key : IsIso f := by
    have hW : ⨆ s, pullback.fst r e ⁻¹ᵁ (j s).opensRange = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hj, Scheme.Hom.preimage_top]
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      _ hW).2 fun s => ?_
    let W := pullback.fst r e ⁻¹ᵁ (j s).opensRange
    have hr1 : Set.range (W.ι ≫ pullback.fst r e) ⊆ Set.range (j s) := by
      rintro _ ⟨x, rfl⟩
      exact x.2
    have hr2 : Set.range ((D s).ι ≫ f) ⊆ Set.range W.ι := by
      rintro _ ⟨x, rfl⟩
      have h1 : j s (θ s x) = pullback.fst r e (((D s).ι ≫ f) x) := by
        have h2 : θ s ≫ j s = ((D s).ι ≫ f) ≫ pullback.fst r e := by
          rw [hθ, Category.assoc, hf1]
        exact congrArg (fun q : (D s).toScheme ⟶ X => q x) h2
      exact ⟨⟨_, ⟨θ s x, h1⟩⟩, rfl⟩
    have hl := IsOpenImmersion.lift_fac (j s) (W.ι ≫ pullback.fst r e) hr1
    have hd := IsOpenImmersion.lift_fac W.ι ((D s).ι ≫ f) hr2
    have hw : IsOpenImmersion.lift (j s) (W.ι ≫ pullback.fst r e) hr1 ≫ j s ≫ r =
        (W.ι ≫ pullback.snd r e) ≫ e := by
      rw [reassoc_of% hl, pullback.condition, Category.assoc]
    refine isIso_morphismRestrict_of_chart f (D s) W _ hd ((hsq s).lift _ _ hw)
      ((hsq s).hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, (hsq s).lift_fst, Category.id_comp, ← cancel_mono (j s), Category.assoc, hl,
        reassoc_of% hd, hf1, hθ]
    · rw [Category.assoc, (hsq s).lift_snd, Category.id_comp, reassoc_of% hd, hf2]
    · rw [Category.assoc, Category.assoc, hf1, ← hθ, (hsq s).lift_fst_assoc, hl]
    · rw [Category.assoc, Category.assoc, hf2, (hsq s).lift_snd]
  exact IsPullback.of_iso_pullback ⟨h⟩ (asIso f) hf1 hf2

end HodgeAtoms
