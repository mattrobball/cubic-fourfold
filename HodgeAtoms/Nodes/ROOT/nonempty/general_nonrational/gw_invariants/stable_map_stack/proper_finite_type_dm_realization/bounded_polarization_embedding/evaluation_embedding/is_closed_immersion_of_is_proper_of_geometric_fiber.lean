module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Etale.UniversallyInjectiveUnramified.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.FiberCriterion
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- A proper morphism over `S` which becomes a closed immersion after base change to every
geometric point of `S` is itself a closed immersion. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.is_closed_immersion_of_is_proper_of_geometric_fiber"]
theorem isClosedImmersion_of_isProper_of_geometricFiber
    {X P S : Scheme.{u}} (f : X ⟶ S) (g : P ⟶ S) (j : X ⟶ P)
    (hj : j ≫ g = f) [IsProper j]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      IsClosedImmersion (pullback.map f s g s j (𝟙 (Spec (.of K))) (𝟙 S)
        (by rw [Category.comp_id, hj]) (Category.comp_id s))) :
    IsClosedImmersion j := by
  have hfib_ci : ∀ p : P, IsClosedImmersion (j.fiberToSpecResidueField p) := by
    intro p
    let k := P.residueField p
    let K := AlgebraicClosure k
    let φK : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let pK : Spec (.of K) ⟶ P := φK ≫ P.fromSpecResidueField p
    let s : Spec (.of K) ⟶ S := pK ≫ g
    let j_s := pullback.map f s g s j (𝟙 (Spec (.of K))) (𝟙 S)
      (by rw [Category.comp_id, hj]) (Category.comp_id s)
    have hs_ci : IsClosedImmersion j_s := h K s
    let pKs : Spec (.of K) ⟶ pullback g s := pullback.lift pK (𝟙 _) (by simp [s])
    let liftX : pullback j pK ⟶ pullback f s :=
      pullback.lift (pullback.fst j pK) (pullback.snd j pK) (by
        rw [← hj, ← Category.assoc, pullback.condition, Category.assoc])
    have hcomm : liftX ≫ j_s = pullback.snd j pK ≫ pKs := by
      apply pullback.hom_ext
      · simp [liftX, j_s, pKs, pullback.condition]
      · simp [liftX, j_s, pKs]
    have hpb_js : IsPullback liftX (pullback.snd j pK) j_s pKs := by
      refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm
        (fun t => pullback.lift (t.fst ≫ pullback.fst f s) t.snd (by
          have hcond := congrArg (· ≫ pullback.fst g s) t.condition
          simp only [Category.assoc, pullback.lift_fst, j_s, pKs] at hcond
          exact hcond))
        (fun t => by
          apply pullback.hom_ext
          · simp [liftX]; rfl
          · have hcond := congrArg (· ≫ pullback.snd g s) t.condition
            simp only [Category.assoc, pullback.lift_snd, Category.comp_id, j_s, pKs] at hcond
            simp [liftX]
            exact hcond.symm)
        (fun t => by simp; rfl)
        (fun t m hm₁ hm₂ => by
          apply pullback.hom_ext
          · have := congrArg (· ≫ pullback.fst f s) hm₁
            simp [liftX] at this ⊢
            exact this
          · simp at hm₂ ⊢
            exact hm₂)⟩⟩
    have hci_pK : IsClosedImmersion (pullback.snd j pK) :=
      MorphismProperty.of_isPullback hpb_js hs_ci
    have hpb1 := IsPullback.of_hasPullback (j.fiberToSpecResidueField p) φK
    have hpb2 := IsPullback.of_hasPullback j (P.fromSpecResidueField p)
    have hpb12 : IsPullback (pullback.fst (j.fiberToSpecResidueField p) φK ≫ j.fiberι p)
        (pullback.snd (j.fiberToSpecResidueField p) φK) j pK := hpb1.paste_horiz hpb2
    have hci_φK : IsClosedImmersion (pullback.snd (j.fiberToSpecResidueField p) φK) :=
      MorphismProperty.of_isPullback
        (IsPullback.of_horiz_isIso ⟨hpb12.isoPullback_hom_snd.trans (Category.comp_id _).symm⟩)
        hci_pK
    have hsurj : Surjective φK := ⟨fun x => ⟨genericPoint _, Subsingleton.elim _ _⟩⟩
    have hflat : Flat φK := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      change RingHom.Flat (algebraMap k K)
      rw [RingHom.Flat]
      infer_instance
    have _ : MorphismProperty.DescendsAlong (@IsClosedImmersion)
        (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
      Stacks.Descent.isClosedImmersion_descendsAlong_surjective_inf_flat_inf_quasiCompact
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsClosedImmersion)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb1.flip
      ⟨⟨hsurj, hflat⟩, inferInstance⟩ hci_φK
  have hfib_dich : ∀ p : P, IsEmpty (j.fiber p) ∨ IsIso (j.fiberToSpecResidueField p) := by
    intro p
    have _ : IsClosedImmersion (j.fiberToSpecResidueField p) := hfib_ci p
    by_cases hne : Nonempty (j.fiber p)
    · right
      have _ : IsAffine (j.fiber p) := isAffine_of_isAffineHom (j.fiberToSpecResidueField p)
      have _ : Nontrivial Γ(j.fiber p, ⊤) := by
        obtain ⟨x⟩ := hne
        let q : PrimeSpectrum Γ(j.fiber p, ⊤) := (j.fiber p).isoSpec.hom x
        exact ⟨⟨1, 0, fun h10 => q.2.1 (Ideal.eq_top_of_isUnit_mem _ (h10 ▸ q.1.zero_mem) isUnit_one)⟩⟩
      let eK : P.residueField p ≃+* Γ(Spec (P.residueField p), ⊤) :=
        (Scheme.ΓSpecIso (P.residueField p)).symm.commRingCatIsoToRingEquiv
      have hinj : Function.Injective (j.fiberToSpecResidueField p).appTop := by
        have hcomp : Function.Injective ((j.fiberToSpecResidueField p).appTop.hom.comp eK.toRingHom) :=
          RingHom.injective _
        intro a b hab
        have := hcomp (show ((j.fiberToSpecResidueField p).appTop.hom.comp eK.toRingHom) (eK.symm a) =
            ((j.fiberToSpecResidueField p).appTop.hom.comp eK.toRingHom) (eK.symm b) by
          simp [hab])
        exact eK.symm.injective this
      exact IsClosedImmersion.isIso_of_injective_of_isAffine hinj
    · left
      exact not_nonempty_iff.mp hne
  have hunram : Stacks.AlgebraicGeometry.Unramified j := by
    refine Stacks.AlgebraicGeometry.unramified_of_fibres j fun p => ?_
    rcases hfib_dich p with hemp | hiso
    · have hinit1 : IsInitial (j.fiber p) := isInitialOfIsEmpty
      let K0 : PEmpty.{u + 1} → Type u := fun i => i.elim
      refine ⟨PEmpty, K0, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, ?_, ?_⟩
      · exact hinit1.uniqueUpToIso (@Limits.IsInitial.ofUnique _ _ _ fun Y =>
          ⟨⟨Sigma.desc (fun i : PEmpty => i.elim)⟩, fun g => by
            apply Limits.Sigma.hom_ext; intro i; exact i.elim⟩)
      · exact hinit1.hom_ext _ _
    · let e1 : Spec (.of (P.residueField p)) ≅
          ∐ (fun _ : PUnit.{u + 1} => Spec (.of (P.residueField p))) :=
        { hom := Sigma.ι (fun _ : PUnit.{u + 1} => Spec (.of (P.residueField p))) PUnit.unit
          inv := Sigma.desc (fun _ => 𝟙 _)
          hom_inv_id := by simp
          inv_hom_id := by apply Limits.Sigma.hom_ext; intro i; cases i; simp }
      refine ⟨PUnit, fun _ => P.residueField p, fun _ => inferInstance,
        fun _ => Algebra.id _, fun _ => inferInstance, fun _ => inferInstance,
        asIso (j.fiberToSpecResidueField p) ≪≫ e1, ?_⟩
      simp [e1]
      exact Category.comp_id _
  have hui : UniversallyInjective j := by
    have ht : UniversallyInjective j ↔
        ∀ (K : Type u) [Field K], Function.Injective (fun g : Spec (.of K) ⟶ X ↦ g ≫ j) :=
      (tfae_universallyInjective j).out 1 2
    refine ht.mpr fun K _ g₁ g₂ hg => ?_
    let p : P := (P.SpecToEquivOfField K (g₁ ≫ j)).1
    let q : Spec (.of K) ⟶ Spec (P.residueField p) :=
      Spec.map (P.SpecToEquivOfField K (g₁ ≫ j)).2
    have hq₁ : g₁ ≫ j = q ≫ P.fromSpecResidueField p :=
      ((P.SpecToEquivOfField K).left_inv (g₁ ≫ j)).symm
    have hq₂ : g₂ ≫ j = q ≫ P.fromSpecResidueField p := hg.symm.trans hq₁
    let l₁ : Spec (.of K) ⟶ j.fiber p := pullback.lift g₁ q hq₁
    let l₂ : Spec (.of K) ⟶ j.fiber p := pullback.lift g₂ q hq₂
    have _ : Mono (j.fiberToSpecResidueField p) := by
      have _ : IsClosedImmersion (j.fiberToSpecResidueField p) := hfib_ci p
      infer_instance
    have hl : l₁ = l₂ := (cancel_mono (j.fiberToSpecResidueField p)).mp (by
      change pullback.lift g₁ q hq₁ ≫ pullback.snd j (P.fromSpecResidueField p) =
        pullback.lift g₂ q hq₂ ≫ pullback.snd j (P.fromSpecResidueField p)
      rw [pullback.lift_snd, pullback.lift_snd])
    calc g₁ = l₁ ≫ j.fiberι p := (pullback.lift_fst g₁ q hq₁).symm
      _ = l₂ ≫ j.fiberι p := by rw [hl]
      _ = g₂ := pullback.lift_fst g₂ q hq₂
  have hmono : Mono j := by
    have ht : (IsProper j ∧ Mono j) ↔ (IsProper j ∧ (Stacks.AlgebraicGeometry.Unramified j ∧ UniversallyInjective j)) :=
      (Stacks.AlgebraicGeometry.closedImmersion_conditions_tfae j).out 1 2
    exact (ht.mpr ⟨inferInstance, hunram, hui⟩).2
  exact (IsClosedImmersion.iff_isProper_and_mono j).mpr ⟨inferInstance, hmono⟩

end HodgeAtoms
