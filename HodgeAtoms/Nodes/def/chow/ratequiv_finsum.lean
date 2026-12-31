module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion

/-!
# Locally finite sums of rational equivalences on closed pieces (Stacks 02RZ)

Let `X` be a locally Noetherian scheme and `(i_t : T_t ⟶ X)` a family of closed immersions whose
images form a locally finite family. If `α_t - β_t` is rationally equivalent to zero on `T_t` for
every `t`, then the locally finite sums `Σ_t (i_t)_* α_t` and `Σ_t (i_t)_* β_t` are rationally
equivalent on `X` ([Stacks, Remark 42.19.6](https://stacks.math.columbia.edu/tag/02RZ)). This is
stated on Tau Ceti's Chow carrier (`TauCeti.AlgebraicGeometry.Chow.RatEquiv`), the sums being read
pointwise.

The witnessing family on `X` is the disjoint union of the witnessing families on the `T_t`, pushed
forward along the `i_t`: its members lie in the images of the `i_t`, so it is again locally finite.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/ChowToolkit/ClosedImmersionCarrier.lean, Apache-2.0.
Modified: restated on Tau Ceti's Chow carrier.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- **Stacks 02RZ.** Let `(i_t : T_t ⟶ X)` be closed immersions into a locally Noetherian scheme
whose images form a locally finite family, and `a_t, b_t` `n`-cycles on `T_t` with `a_t - b_t`
rationally equivalent to zero on `T_t`. If the `n`-cycles `α` and `β` on `X` are, pointwise, the
locally finite sums of the pushforwards `(i_t)_* a_t` and `(i_t)_* b_t`, then `α - β` is rationally
equivalent to zero on `X`. -/
@[blueprint "def.chow.ratequiv_finsum"]
theorem locallyFiniteSum_cyclesPushforward_mem_ratEquiv {X : Scheme.{u}} [IsLocallyNoetherian X]
    {n : ℤ} {I : Type u} (T : I → Scheme.{u}) [∀ t, IsLocallyNoetherian (T t)]
    (i : ∀ t, T t ⟶ X) [∀ t, IsClosedImmersion (i t)]
    (hT : LocallyFinite fun t ↦ Set.range (i t))
    (a b : ∀ t, cyclesOfDimension (T t) n) (hab : ∀ t, a t - b t ∈ RatEquiv (T t) n)
    {α β : cyclesOfDimension X n}
    (hα : ∀ x : X, (α : AlgebraicCycle X ℤ) x =
      ∑ᶠ t, (cyclesPushforward (i t) (a t) : AlgebraicCycle X ℤ) x)
    (hβ : ∀ x : X, (β : AlgebraicCycle X ℤ) x =
      ∑ᶠ t, (cyclesPushforward (i t) (b t) : AlgebraicCycle X ℤ) x) :
    α - β ∈ RatEquiv X n := by
  classical
  -- Witnessing families on the pieces.
  choose F hF using fun t ↦ mem_ratEquiv_iff.mp (hab t)
  -- The disjoint union of the pushed-forward families is locally finite: near a point only
  -- finitely many images of the `i t` are met, and for each of those only finitely many members.
  have hlf : LocallyFinite fun p : (Σ t, (F t).ι) ↦ Set.range ((F p.1).i p.2 ≫ i p.1) := by
    intro x
    obtain ⟨U₀, hU₀, hF₀⟩ := hT x
    set F₀ : Finset I := hF₀.toFinset with hF₀def
    choose W hW hWfin using fun t ↦ ((F t).pushforward (i t)).locallyFinite x
    refine ⟨U₀ ∩ ⋂ t ∈ F₀, W t,
      Filter.inter_mem hU₀ ((Filter.biInter_finset_mem F₀).2 fun t _ ↦ hW t), ?_⟩
    refine Set.Finite.subset
      (F₀.finite_toSet.biUnion fun t _ ↦ (hWfin t).image fun c ↦ (⟨t, c⟩ : Σ t, (F t).ι)) ?_
    rintro ⟨t, c⟩ ⟨y, hyS, hyU⟩
    simp only [Set.mem_inter_iff, Set.mem_iInter] at hyU
    obtain ⟨hyU₀, hyW⟩ := hyU
    have htF₀ : t ∈ F₀ := by
      rw [hF₀def, Set.Finite.mem_toFinset]
      refine ⟨y, ?_, hyU₀⟩
      obtain ⟨w, rfl⟩ := hyS
      exact ⟨(F t).i c w, rfl⟩
    exact Set.mem_biUnion htF₀ (Set.mem_image_of_mem _ ⟨y, hyS, hyW t htF₀⟩)
  -- The combined family.
  let G : RatEquivFamily X n :=
    { ι := Σ t, (F t).ι
      W := fun p ↦ (F p.1).W p.2
      i := fun p ↦ (F p.1).i p.2 ≫ i p.1
      isClosedImmersion := fun _ ↦ inferInstance
      isIntegral := fun _ ↦ inferInstance
      genericPoint_mem := fun p ↦ (F p.1).genericPoint_mem p.2
      r := fun p ↦ (F p.1).r p.2
      locallyFinite := hlf }
  refine mem_ratEquiv_iff.mpr ⟨G, ?_⟩
  ext x
  -- A finite sum over the disjoint union is the iterated sum.
  have key : ∀ f : (Σ t, (F t).ι) → ℤ, (Function.support f).Finite →
      ∑ᶠ p, f p = ∑ᶠ t, ∑ᶠ c, f ⟨t, c⟩ := by
    intro f hf
    set s := hf.toFinset with hs
    rw [finsum_eq_sum_of_support_subset f (s := s) (by simp [s])]
    have inner : ∀ t, ∑ᶠ c, f ⟨t, c⟩ =
        ∑ c ∈ s.preimage (Sigma.mk t) sigma_mk_injective.injOn, f ⟨t, c⟩ := fun t ↦
      finsum_eq_sum_of_support_subset _ fun c hc ↦ by simpa [s] using hc
    simp_rw [inner]
    rw [finsum_eq_sum_of_support_subset _ (s := s.image Sigma.fst) ?_]
    · rw [← Finset.sum_sigma]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ⟨t, c⟩
      simp only [Finset.mem_sigma, Finset.mem_image, Finset.mem_preimage]
      exact ⟨fun h ↦ ⟨⟨_, h, rfl⟩, h⟩, fun h ↦ h.2⟩
    · intro t ht
      obtain ⟨c, hc, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_preimage.mp hc, rfl⟩)
  -- Pointwise finiteness of the families of pushforwards.
  have hpt (c : ∀ t, cyclesOfDimension (T t) n) :
      (Function.support fun t ↦ (cyclesPushforward (i t) (c t) : AlgebraicCycle X ℤ) x).Finite :=
    (hT.point_finite x).subset fun t ht ↦ by
      by_contra hx
      exact ht (cyclesPushforward_apply_of_notMem_range _ hx)
  have hfin : (Function.support fun p : G.ι ↦ G.component p x).Finite :=
    (hlf.point_finite x).subset fun p hp ↦ G.support_component_subset p hp
  have hpiece : ∀ t, ∑ᶠ c, G.component ⟨t, c⟩ x =
      (cyclesPushforward (i t) (a t) : AlgebraicCycle X ℤ) x -
        (cyclesPushforward (i t) (b t) : AlgebraicCycle X ℤ) x := by
    intro t
    have h := ((F t).pushforward (i t)).cycle_apply x
    rw [RatEquivFamily.cycle_pushforward, hF t] at h
    have hc : ∀ c, G.component ⟨t, c⟩ = ((F t).pushforward (i t)).component c := fun c ↦ by
      rw [RatEquivFamily.component_def]
      exact (RatEquivFamily.component_def ((F t).pushforward (i t)) c).symm
    rw [show (∑ᶠ c, G.component ⟨t, c⟩ x) =
        ∑ᶠ j, ((F t).pushforward (i t)).component j x from finsum_congr fun c ↦ by rw [hc c], ← h, ← coe_cyclesPushforward,
      map_sub]
    rfl
  rw [RatEquivFamily.cycle_apply, key _ hfin, finsum_congr hpiece,
    finsum_sub_distrib (hpt a) (hpt b), ← hα, ← hβ]
  rfl

end HodgeAtoms.Chow
