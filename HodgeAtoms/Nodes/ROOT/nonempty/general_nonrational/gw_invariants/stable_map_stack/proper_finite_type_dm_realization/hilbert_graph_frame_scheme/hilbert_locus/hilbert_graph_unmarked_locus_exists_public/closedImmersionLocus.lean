module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Defs
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.BaseChangeLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.OpenLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Diagonal
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.EtaleLocalStructure.ClosedImmersionOpens

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

universe u

/-- For a morphism locally of finite type, the points of `X ×_Y X` on the diagonal over the
unramified locus are the range of an open immersion equalizing the two projections. -/
theorem exists_isOpenImmersion_diagonal_unramifiedAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] :
    ∃ (W : Scheme.{u}) (j : W ⟶ pullback f f), IsOpenImmersion j ∧
      j ≫ pullback.fst f f = j ≫ pullback.snd f f ∧
      ∀ x : X, Stacks.AlgebraicGeometry.UnramifiedAt f x →
        pullback.diagonal f x ∈ Set.range j := by
  let O : X.Opens := ⟨{x | Stacks.AlgebraicGeometry.UnramifiedAt f x},
    Stacks.AlgebraicGeometry.isOpen_setOf_unramifiedAt f⟩
  have : Stacks.AlgebraicGeometry.Unramified (O.ι ≫ f) :=
    Stacks.AlgebraicGeometry.unramified_ι_comp_of_forall_unramifiedAt f O fun _ hx => hx
  let m : pullback (O.ι ≫ f) (O.ι ≫ f) ⟶ pullback f f :=
    pullback.map (O.ι ≫ f) (O.ι ≫ f) f f O.ι O.ι (𝟙 Y) (by simp) (by simp)
  have : IsOpenImmersion m := inferInstance
  have hm : pullback.diagonal (O.ι ≫ f) ≫ m = O.ι ≫ pullback.diagonal f := by
    apply pullback.hom_ext <;> simp [m]
  refine ⟨O, pullback.diagonal (O.ι ≫ f) ≫ m, inferInstance, ?_, fun x hx => ⟨⟨x, hx⟩, ?_⟩⟩
  · rw [hm]; simp
  · rw [hm]; rfl

/-- The closed-immersion locus on the base (Stacks 05XA for schemes): if `f : X ⟶ Y` is a
proper morphism over `S` with `X` proper over `S`, there is an open of `S` through which a
morphism `T ⟶ S` factors exactly when the base change of `f` to `T` is a closed immersion. -/
theorem exists_opens_isClosedImmersion_baseChange_iff {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (q : Y ⟶ S) [IsProper f] [IsProper (f ≫ q)] :
    ∃ U : S.Opens, ∀ {X' Y' T : Scheme.{u}} {a : T ⟶ S} {f' : X' ⟶ Y'} {q' : Y' ⟶ T}
      {g' : X' ⟶ X} {g : Y' ⟶ Y}, IsPullback g' f' f g → IsPullback g q' q a →
        ((∃ b : T ⟶ U.toScheme, b ≫ U.ι = a) ↔ IsClosedImmersion f') := by
  obtain ⟨W, j, hj, hjeq, hjmem⟩ := exists_isOpenImmersion_diagonal_unramifiedAt f
  let r : pullback f f ⟶ S := pullback.fst f f ≫ f ≫ q
  have : IsProper r := inferInstance
  have hU : IsOpen (r '' (Set.range j)ᶜ)ᶜ :=
    (r.isClosedMap _ j.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl
  refine ⟨⟨_, hU⟩, fun {X' Y' T a f' q' g' g} hsq hsq' => ⟨?_, ?_⟩⟩
  · rintro ⟨b, hb⟩
    have ha : ∀ t : T, a t ∈ (r '' (Set.range j)ᶜ)ᶜ := by
      intro t
      rw [← hb]
      exact (b t).2
    have : IsProper f' := MorphismProperty.of_isPullback hsq inferInstance
    refine (IsClosedImmersion.iff_isProper_and_mono f').mpr ⟨inferInstance, ⟨?_⟩⟩
    intro Z x₁ x₂ hx
    have hfst : (x₁ ≫ g') ≫ f = (x₂ ≫ g') ≫ f := by
      simp only [Category.assoc, hsq.w, reassoc_of% hx]
    let l : Z ⟶ pullback f f := pullback.lift (x₁ ≫ g') (x₂ ≫ g') hfst
    have hlr : l ≫ r = (x₁ ≫ f' ≫ q') ≫ a := by
      simp only [l, r, pullback.lift_fst_assoc, Category.assoc, hsq.w_assoc, hsq'.w]
    have hrange : Set.range l ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      by_contra hz
      refine ha ((x₁ ≫ f' ≫ q') z) ⟨l z, hz, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hlr]
    have hl : IsOpenImmersion.lift j l hrange ≫ j = l := IsOpenImmersion.lift_fac j l hrange
    refine hsq.hom_ext ?_ hx
    calc x₁ ≫ g' = l ≫ pullback.fst f f := (pullback.lift_fst _ _ _).symm
      _ = l ≫ pullback.snd f f := by rw [← hl, Category.assoc, hjeq, Category.assoc]
      _ = x₂ ≫ g' := pullback.lift_snd _ _ _
  · intro hf'
    have : Mono f' := inferInstance
    have hrange : Set.range a ⊆ Set.range (Scheme.Opens.ι ⟨_, hU⟩) := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩ ⟨z, hz, hzt⟩
      obtain ⟨w, hw₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := a) z t hzt
      -- the two points of `X'` above `w` agree since `f'` is a monomorphism
      have hc : (pullback.fst r a ≫ pullback.fst f f ≫ f) ≫ q = pullback.snd r a ≫ a := by
        simpa only [r, Category.assoc] using pullback.condition (f := r) (g := a)
      let y : pullback r a ⟶ Y' := hsq'.lift _ _ hc
      have hy : y ≫ g = pullback.fst r a ≫ pullback.fst f f ≫ f := hsq'.lift_fst _ _ hc
      let x₁ : pullback r a ⟶ X' := hsq.lift (pullback.fst r a ≫ pullback.fst f f) y
        (by rw [hy, Category.assoc])
      let x₂ : pullback r a ⟶ X' := hsq.lift (pullback.fst r a ≫ pullback.snd f f) y
        (by rw [hy, Category.assoc, pullback.condition])
      have hx : x₁ = x₂ := by
        rw [← cancel_mono f']
        exact (hsq.lift_snd _ _ _).trans (hsq.lift_snd _ _ _).symm
      have h₁ : x₁ ≫ g' = pullback.fst r a ≫ pullback.fst f f := hsq.lift_fst _ _ _
      have h₂ : x₂ ≫ g' = pullback.fst r a ≫ pullback.snd f f := hsq.lift_fst _ _ _
      have hdiag : (x₁ ≫ g') ≫ pullback.diagonal f = pullback.fst r a := by
        apply pullback.hom_ext
        · simp [h₁]
        · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
          rw [hx, h₂]
      have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback hsq inferInstance
      have hunr : Stacks.AlgebraicGeometry.UnramifiedAt f (g' (x₁ w)) :=
        (Stacks.AlgebraicGeometry.unramifiedAt_iff_of_isPullback hsq (x₁ w)).mpr
          (Stacks.AlgebraicGeometry.Unramified.unramifiedAt (x₁ w))
      refine hz ?_
      have hzeq : z = pullback.diagonal f (g' (x₁ w)) := by
        rw [← hw₁, ← hdiag, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      rw [hzeq]
      exact hjmem _ hunr
    exact ⟨IsOpenImmersion.lift _ a hrange, IsOpenImmersion.lift_fac _ a hrange⟩

end HodgeAtoms.HilbertGraph
