module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_iso
import HodgeAtoms.Nodes.def.chow.closed_subscheme_cycle_comp
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback

/-!
# Flat pullback commutes with pushforward along a closed immersion (Stacks 02RG, closed case)

Let `f : X ⟶ Y` be flat of pure relative dimension `r` over a field `k`, `i : W ⟶ Y` a closed
immersion and `W' = X ×_Y W` with projections `i' : W' ⟶ X` and `g : W' ⟶ W`. Then
`f^*(i_* β) = i'_*(g^* β)` for every `n`-cycle `β` on `W`. This is the case of Stacks 02RG where
the proper morphism is a closed immersion; the proof of Stacks 02S1 uses it. For each point `z` of
`W`, the reduced closure of `z` in `W` and the reduced closure of `i z` in `Y` are the same closed
subscheme of `Y` (equal kernels), so pasting cartesian squares identifies the inverse image in `W'`
of the former with the inverse image in `X` of the latter, and the cycles of closed subschemes
agree (`def.chow.closed_subscheme_cycle_comp`, `def.chow.closed_subscheme_cycle_iso`).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/ClosedImmersionBaseChange.lean
(`Stacks.Chow.flatPullback_properPushforward_comap`, `Stacks.Chow.exists_iso_of_ker_eq`) and
StacksFrontier/AlgebraicGeometry/Chow/FlatPullbackCycles/SchemeTheoreticImage.lean
(`Stacks.Chow.ker_eq_vanishingIdeal_support_of_isReduced`), Apache-2.0. Modified: restated on TauCeti's
Chow carrier, for any cartesian square.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory Limits TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

variable (k : Type u) [Field k] {X Y W W' : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [W.Over (Spec (.of k))] [W'.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (W' ↘ Spec (.of k))]

/-- **Stacks 02RG, closed-immersion case.** Let `f : X ⟶ Y` be flat of pure relative dimension `r`
over a field `k`, `i : W ⟶ Y` a closed immersion, and `W'` with `i' : W' ⟶ X`, `g : W' ⟶ W` a
cartesian square over `k` (so `i'` is a closed immersion and `g` is flat of pure relative dimension
`r`). Then flat pullback commutes with pushforward: `f^*(i_* β) = i'_*(g^* β)` for every `n`-cycle
`β` on `W`. -/
@[blueprint "def.chow.flat_pullback_closed_base_change"]
theorem cyclesFlatPullback_cyclesPushforward (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Flat f]
    (r : ℕ) [TauCeti.AlgebraicGeometry.PureRelativeDimension r f] (i : W ⟶ Y)
    [IsClosedImmersion i] (i' : W' ⟶ X) (g : W' ⟶ W) [g.IsOver (Spec (.of k))]
    (h : IsPullback i' g f i) :
    ∃ (_ : IsClosedImmersion i') (_ : Flat g)
      (_ : TauCeti.AlgebraicGeometry.PureRelativeDimension r g),
      ∀ {n : ℤ} (β : cyclesOfDimension W n),
        cyclesPullback k f r (cyclesPushforward i β) =
          cyclesPushforward i' (cyclesPullback k g r β) := by
  classical
  have hi' : IsClosedImmersion i' := MorphismProperty.of_isPullback h.flip ‹_›
  have hg_flat : Flat g := MorphismProperty.of_isPullback h ‹_›
  have hf_lft : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ Y ↘ Spec (.of k)) := by
      rw [comp_over]
      infer_instance
    exact locallyOfFiniteType_of_comp f (Y ↘ Spec (.of k))
  have hg_dim : TauCeti.AlgebraicGeometry.PureRelativeDimension r g :=
    TauCeti.AlgebraicGeometry.PureRelativeDimension.of_isPullback h
  refine ⟨hi', hg_flat, hg_dim, fun {n} β ↦ ?_⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  have : IsLocallyNoetherian W' := LocallyOfFiniteType.isLocallyNoetherian (W' ↘ Spec (.of k))
  -- The inverse image in `X` of the reduced closure of `i z` is the image under `i'` of the
  -- inverse image in `W'` of the reduced closure of `z`.
  have K : ∀ z : W, (closedSubschemeCycle
      (pullback.fst f (AlgebraicGeometry.cycleComponentι Y (i z))) (n + r) : AlgebraicCycle X ℤ) =
      (cyclesPushforward i' (closedSubschemeCycle
        (pullback.fst g (AlgebraicGeometry.cycleComponentι W z)) (n + r)) :
          AlgebraicCycle X ℤ) := by
    intro z
    set ιW := AlgebraicGeometry.cycleComponentι W z
    set ιY := AlgebraicGeometry.cycleComponentι Y (i z)
    -- The reduced closure of `z` in `W`, read in `Y`, is the reduced closure of `i z`.
    have hker : (ιW ≫ i).ker = ιY.ker := by
      have hred : (ιW ≫ i).ker = Scheme.IdealSheafData.vanishingIdeal (ιW ≫ i).ker.support := by
        rw [Scheme.IdealSheafData.vanishingIdeal_support]
        refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
        rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
        refine (Ideal.radical_eq_iff.mpr ?_).symm
        rw [Ideal.isRadical_iff_quotient_reduced]
        exact isReduced_of_injective (RingHom.kerLift ((ιW ≫ i).app U).hom)
          (RingHom.kerLift_injective _)
      rw [hred]
      change _ = (Scheme.IdealSheafData.vanishingIdeal
        (X := Y) ⟨closure {i z}, isClosed_closure⟩).subschemeι.ker
      rw [Scheme.IdealSheafData.ker_subschemeι]
      congr 1
      ext x
      rw [Scheme.Hom.support_ker, (ιW ≫ i).isClosedEmbedding.isClosed_range.closure_eq]
      change x ∈ Set.range (i ∘ ιW) ↔ x ∈ closure {i z}
      rw [Set.range_comp, AlgebraicGeometry.range_cycleComponentι, ← i.isClosedEmbedding.closure_image_eq,
        Set.image_singleton]
    let φ : AlgebraicGeometry.cycleComponent W z ≅ AlgebraicGeometry.cycleComponent Y (i z) :=
      { hom := IsClosedImmersion.lift ιY (ιW ≫ i) hker.ge
        inv := IsClosedImmersion.lift (ιW ≫ i) ιY hker.le
        hom_inv_id := by
          refine (cancel_mono (ιW ≫ i)).1 ?_
          rw [Category.assoc, IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac,
            Category.id_comp]
        inv_hom_id := by
          refine (cancel_mono ιY).1 ?_
          rw [Category.assoc, IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac,
            Category.id_comp] }
    have hφ : φ.hom ≫ ιY = ιW ≫ i := IsClosedImmersion.lift_fac _ _ _
    -- Pasting: `W' ×_W V_z` is the inverse image in `X` of the reduced closure of `i z`.
    have hP : IsPullback (pullback.fst g ιW ≫ i') (pullback.snd g ιW ≫ φ.hom) f ιY := by
      have h1 := (IsPullback.of_hasPullback g ιW).paste_horiz h
      rw [← hφ] at h1
      exact h1.of_iso (Iso.refl _) (Iso.refl _) φ (Iso.refl _) (by simp) (by simp) (by simp)
        (by simp [φ])
    rw [← closedSubschemeCycle_comp (pullback.fst g ιW) i']
    exact congrArg Subtype.val (closedSubschemeCycle_eq_of_iso _ _ hP.isoPullback
      hP.isoPullback_hom_fst (n + r)).symm
  have hs (F : Y → ℤ) (s : Set Y) (h : Function.support F ⊆ s) :
      ∑ᶠ y, F y = ∑ᶠ y ∈ s, F y := by
    rw [← finsum_mem_inter_support, Set.inter_eq_right.mpr h, ← finsum_mem_univ,
      ← finsum_mem_inter_support, Set.univ_inter]
  apply Subtype.ext
  ext x
  rw [cyclesFlatPullback_apply, hs _ (Set.range i), finsum_mem_range i.isClosedEmbedding.injective]
  · simp_rw [cyclesPushforward_apply, K]
    by_cases hx : x ∈ Set.range i'
    · obtain ⟨w, rfl⟩ := hx
      simp_rw [cyclesPushforward_apply, cyclesFlatPullback_apply]
    · simp_rw [cyclesPushforward_apply_of_notMem_range _ hx, mul_zero, finsum_zero]
  · intro y hy
    by_contra hyi
    apply hy
    simp only [cyclesPushforward_apply_of_notMem_range _ hyi, zero_mul]

end HodgeAtoms.Chow
