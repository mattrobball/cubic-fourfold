module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant

/-!
# A flat morphism with universally injective generic fibre is injective

Let `f : T ⟶ E` be flat and separated, with `E` integral at a generic point `η`, and suppose
the generic fibre `pullback f (E.fromSpecResidueField η) ⟶ Spec κ(η)` is universally injective.
Then `f` is injective on points: the diagonal of `f` is a closed immersion, its generic fibre is
surjective by `UniversallyInjective.iff_diagonal` after pullback pasting, flatness makes `π :
T ×_E T ⟶ E` generalizing so every point of `T ×_E T` is a specialization of a generic-fibre
point, and closedness of the diagonal image finishes.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A flat separated morphism to an integral scheme whose generic fibre is
universally injective is injective on points. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.flat_generic_injective"]
theorem injective_of_flat_of_universallyInjective_generic_fibre
    {T E : Scheme.{u}} {f : T ⟶ E} [Flat f] [IsSeparated f] {η : E}
    (hη : IsGenericPoint η Set.univ)
    (h : UniversallyInjective (pullback.snd f (E.fromSpecResidueField η))) :
    Function.Injective f := by
  intro a b hab
  obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback a b hab
  -- η specializes to π w, and π is generalizing, so lift to w' over η with w' ⤳ w.
  have hspec : η ⤳ (pullback.fst f f ≫ f) w := hη.specializes (Set.mem_univ _)
  obtain ⟨w', hw'spec, hw'π⟩ :=
    AlgebraicGeometry.Flat.generalizingMap (pullback.fst f f ≫ f) hspec
  obtain ⟨ptS⟩ : Nonempty ↥(Spec (E.residueField η)) := inferInstance
  have hιpt : E.fromSpecResidueField η ptS = η := Scheme.fromSpecResidueField_apply η ptS
  obtain ⟨q, hq1, hq2⟩ := Scheme.Pullback.exists_preimage_pullback w' ptS (by rw [hw'π, hιpt])
  -- The two maps from the generic fibre of Z to the generic fibre A of T.
  let α : pullback (pullback.fst f f ≫ f) (E.fromSpecResidueField η) ⟶
      pullback f (E.fromSpecResidueField η) :=
    pullback.lift
      (pullback.fst (pullback.fst f f ≫ f) (E.fromSpecResidueField η) ≫ pullback.fst f f)
      (pullback.snd (pullback.fst f f ≫ f) (E.fromSpecResidueField η))
      (by rw [Category.assoc]; exact pullback.condition)
  let β : pullback (pullback.fst f f ≫ f) (E.fromSpecResidueField η) ⟶
      pullback f (E.fromSpecResidueField η) :=
    pullback.lift
      (pullback.fst (pullback.fst f f ≫ f) (E.fromSpecResidueField η) ≫ pullback.snd f f)
      (pullback.snd (pullback.fst f f ≫ f) (E.fromSpecResidueField η))
      (by
        rw [Category.assoc,
          show pullback.snd f f ≫ f = pullback.fst f f ≫ f from pullback.condition.symm]
        exact pullback.condition)
  have hαfst : α ≫ pullback.fst f (E.fromSpecResidueField η) =
      pullback.fst (pullback.fst f f ≫ f) (E.fromSpecResidueField η) ≫ pullback.fst f f :=
    pullback.lift_fst _ _ _
  have hαsnd : α ≫ pullback.snd f (E.fromSpecResidueField η) =
      pullback.snd (pullback.fst f f ≫ f) (E.fromSpecResidueField η) :=
    pullback.lift_snd _ _ _
  have hβfst : β ≫ pullback.fst f (E.fromSpecResidueField η) =
      pullback.fst (pullback.fst f f ≫ f) (E.fromSpecResidueField η) ≫ pullback.snd f f :=
    pullback.lift_fst _ _ _
  have hβsnd : β ≫ pullback.snd f (E.fromSpecResidueField η) =
      pullback.snd (pullback.fst f f ≫ f) (E.fromSpecResidueField η) :=
    pullback.lift_snd _ _ _
  -- Φ : Z_η ⟶ A ×_S A and Ψ : A ×_S A ⟶ Z_η, inverse to each other by pullback pasting.
  let Φ : pullback (pullback.fst f f ≫ f) (E.fromSpecResidueField η) ⟶
      pullback (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) :=
    pullback.lift α β (by rw [hαsnd, hβsnd])
  let toZ : pullback (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) ⟶ pullback f f :=
    pullback.lift
      (pullback.fst (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) ≫
        pullback.fst f (E.fromSpecResidueField η))
      (pullback.snd (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) ≫
        pullback.fst f (E.fromSpecResidueField η))
      (by
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
          ← Category.assoc, pullback.condition])
  have hΦfst : Φ ≫ pullback.fst (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) = α :=
    pullback.lift_fst _ _ _
  have hΦsnd : Φ ≫ pullback.snd (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) = β :=
    pullback.lift_snd _ _ _
  have htoZfst : toZ ≫ pullback.fst f f =
      pullback.fst (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) ≫
        pullback.fst f (E.fromSpecResidueField η) :=
    pullback.lift_fst _ _ _
  have htoZsnd : toZ ≫ pullback.snd f f =
      pullback.snd (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) ≫
        pullback.fst f (E.fromSpecResidueField η) :=
    pullback.lift_snd _ _ _
  have hΦtoZfst : (Φ ≫ toZ) ≫ pullback.fst f f =
      pullback.fst (pullback.fst f f ≫ f) (E.fromSpecResidueField η) ≫ pullback.fst f f := by
    rw [Category.assoc, htoZfst, ← Category.assoc, hΦfst, hαfst]
  have hΦtoZsnd : (Φ ≫ toZ) ≫ pullback.snd f f =
      pullback.fst (pullback.fst f f ≫ f) (E.fromSpecResidueField η) ≫ pullback.snd f f := by
    rw [Category.assoc, htoZsnd, ← Category.assoc, hΦsnd, hβfst]
  let Ψ : pullback (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) ⟶
      pullback (pullback.fst f f ≫ f) (E.fromSpecResidueField η) :=
    pullback.lift toZ
      (pullback.fst (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) ≫
        pullback.snd f (E.fromSpecResidueField η))
      (by
        rw [← Category.assoc, htoZfst, Category.assoc, Category.assoc, pullback.condition])
  have hΨfst : Ψ ≫ pullback.fst (pullback.fst f f ≫ f) (E.fromSpecResidueField η) = toZ :=
    pullback.lift_fst _ _ _
  have hΨsnd : Ψ ≫ pullback.snd (pullback.fst f f ≫ f) (E.fromSpecResidueField η) =
      pullback.fst (pullback.snd f (E.fromSpecResidueField η))
        (pullback.snd f (E.fromSpecResidueField η)) ≫
        pullback.snd f (E.fromSpecResidueField η) :=
    pullback.lift_snd _ _ _
  have hΦΨ : Φ ≫ Ψ = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hΨfst, Category.id_comp]
      exact pullback.hom_ext hΦtoZfst hΦtoZsnd
    · rw [Category.assoc, hΨsnd, Category.id_comp, ← Category.assoc, hΦfst, hαsnd]
  -- The diagonal of the generic fibre is surjective, and Ψ carries it to the diagonal of f.
  have hdiag : AlgebraicGeometry.Surjective
      (pullback.diagonal (pullback.snd f (E.fromSpecResidueField η))) :=
    (AlgebraicGeometry.UniversallyInjective.iff_diagonal _).mp h
  obtain ⟨tt, htt⟩ := hdiag.surj (Φ q)
  have hΔΨ : pullback.diagonal (pullback.snd f (E.fromSpecResidueField η)) ≫ Ψ ≫
        pullback.fst (pullback.fst f f ≫ f) (E.fromSpecResidueField η) =
      pullback.fst f (E.fromSpecResidueField η) ≫ pullback.diagonal f := by
    rw [hΨfst]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, htoZfst, ← Category.assoc, pullback.diagonal_fst, Category.id_comp,
        Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, htoZsnd, ← Category.assoc, pullback.diagonal_snd, Category.id_comp,
        Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have hw'mem : w' ∈ Set.range ⇑(pullback.diagonal f) := by
    refine ⟨pullback.fst f (E.fromSpecResidueField η) tt, ?_⟩
    have hqeq : q = Ψ (Φ q) := by
      have e := congrArg (fun m : pullback (pullback.fst f f ≫ f) (E.fromSpecResidueField η) ⟶
        pullback (pullback.fst f f ≫ f) (E.fromSpecResidueField η) => m q) hΦΨ
      simp only [Scheme.Hom.comp_apply] at e
      exact e.symm
    have e1 : (pullback.fst (pullback.fst f f ≫ f) (E.fromSpecResidueField η)) q = w' := hq1
    rw [hqeq, ← htt] at e1
    have e2 := congrArg (fun m : pullback f (E.fromSpecResidueField η) ⟶ pullback f f =>
      m tt) hΔΨ
    simp only [Scheme.Hom.comp_apply] at e2
    rw [e2] at e1
    exact e1
  -- w lies in the closure of w', and the diagonal image is closed, so w is a diagonal point.
  have hclosed : IsClosed (Set.range ⇑(pullback.diagonal f)) :=
    (inferInstance : IsClosedImmersion (pullback.diagonal f)).isClosedEmbedding.isClosed_range
  have hwmem : w ∈ closure ({w'} : Set ↥(pullback f f)) :=
    specializes_iff_mem_closure.mp hw'spec
  obtain ⟨t, ht⟩ := closure_minimal (Set.singleton_subset_iff.mpr hw'mem) hclosed hwmem
  have hfst : pullback.fst f f w = t := by
    rw [← ht]
    have e := congrArg (fun m : T ⟶ T => m t) (pullback.diagonal_fst f)
    simp only [Scheme.Hom.comp_apply] at e
    exact e
  have hsnd : pullback.snd f f w = t := by
    rw [← ht]
    have e := congrArg (fun m : T ⟶ T => m t) (pullback.diagonal_snd f)
    simp only [Scheme.Hom.comp_apply] at e
    exact e
  rw [← hw1, ← hw2, hfst, hsnd]

/-- A dominant separated morphism from an integral scheme to a smooth curve over a field,
of relative dimension at most one, whose generic fibre is universally injective, is injective
on points: dominance and smoothness give flatness
(`Scheme.Hom.flat_of_isDominant_of_smooth`), and the flat case above applies at the generic
point of the integral target. -/
theorem injective_of_dominant_of_smooth_of_universallyInjective_generic_fibre
    {K : Type u} [Field K] {T E : Scheme.{u}} {f : T ⟶ E} (g : E ⟶ Spec (.of K))
    [Smooth g] [TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 g]
    [IsIntegral T] [IsIntegral E] [IsDominant f] [IsSeparated f]
    (h : UniversallyInjective
      (pullback.snd f (E.fromSpecResidueField (genericPoint ↥E)))) :
    Function.Injective f := by
  exact @injective_of_flat_of_universallyInjective_generic_fibre _ _ _
    (AlgebraicGeometry.Scheme.Hom.flat_of_isDominant_of_smooth f g) _ _
    (genericPoint_spec ↥E) h

end HodgeAtoms.Stack
