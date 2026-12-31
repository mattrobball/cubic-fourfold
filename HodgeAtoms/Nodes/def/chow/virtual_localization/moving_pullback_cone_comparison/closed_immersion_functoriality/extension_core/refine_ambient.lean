module

public import StacksFrontier.AlgebraicGeometry.Etale.LiftAcrossClosedImmersion

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- An étale refinement of a closed centre lifts to an affine étale chart of
the ambient scheme near the image of any local affine test scheme. -/
theorem coneSpecialization_refineAmbient {X Z V T : Scheme.{0}}
    (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i] (p : V ⟶ Z) [Etale p]
    [IsLocalRing Γ(T, ⊤)] [IsAffine T] (x : T ⟶ V) :
    ∃ (A : CommRingCat.{0}) (f : Spec A ⟶ X) (_ : Etale f)
      (u : pullback f i ⟶ V) (_ : IsOpenImmersion u) (y : T ⟶ pullback f i),
      u ≫ p = pullback.snd f i ∧ y ≫ u = x := by
  let t := T.isoSpec.inv (IsLocalRing.closedPoint Γ(T, ⊤))
  have lift {B C : Scheme.{0}} (a : B ⟶ C) [IsOpenImmersion a] (b : T ⟶ C)
      (h : b t ∈ Set.range a) : ∃ l : T ⟶ B, l ≫ a = b := by
    have hr : Set.range b ⊆ Set.range a := by
      rintro _ ⟨z, rfl⟩
      have hz : z ⤳ t := by
        have hs := (IsLocalRing.specializes_closedPoint (T.isoSpec.hom z)).map
          T.isoSpec.inv.continuous
        simpa [t, ← Scheme.Hom.comp_apply] using hs
      exact (hz.map b.continuous).mem_open a.isOpenEmbedding.isOpen_range h
    exact ⟨IsOpenImmersion.lift a b hr, IsOpenImmersion.lift_fac a b hr⟩
  obtain ⟨W, U, f, hf, he⟩ :=
    Stacks.Etale.exists_etale_openCover_isomorphic_pullback_of_isClosedImmersion.{0,0} i p
  let j := W.idx (x t)
  obtain ⟨v, hv⟩ := lift (W.f j) x (W.covers (x t))
  obtain ⟨e, heq⟩ := he j
  let b := v ≫ e.hom
  let C := (U j).affineOpenCover
  let k := C.idx ((b ≫ pullback.fst (f j) i) t)
  let a := C.f k
  obtain ⟨w, hw⟩ := lift a (b ≫ pullback.fst (f j) i) (C.covers _)
  let d := pullback.map (a ≫ f j) i (f j) i a (𝟙 _) (𝟙 _) (by simp) (by simp)
  have h : w ≫ a ≫ f j = (b ≫ pullback.snd (f j) i) ≫ i := by
    rw [← Category.assoc, hw, Category.assoc, pullback.condition, ← Category.assoc]
  let y := pullback.lift w (b ≫ pullback.snd (f j) i) h
  have yd : y ≫ d = b := by
    apply pullback.hom_ext
    · simp [d, y, hw]
    · simp [d, y]
  have : Etale (f j) := hf j
  refine ⟨C.X k, a ≫ f j, inferInstance, d ≫ e.inv ≫ W.f j, inferInstance, y, ?_, ?_⟩
  · simp [Category.assoc, ← heq, d]
  · rw [← Category.assoc, yd]
    simp [b, hv]

end HodgeAtoms.Stack
