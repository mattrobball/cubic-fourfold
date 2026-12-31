module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreFiniteSubring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreSum

@[expose] public section

open Finset TauCeti

namespace HodgeAtoms.SourceMapInjective


variable {H G K : Type*} [AddCommMonoid H] [AddCommMonoid G] [CommRing K]

/-- A fibre sum is the sum over any finite subset of the fibre containing its support. -/
theorem fibreSum_eq_sum {p : H →+ G} {f : H → K} {α : G} (s : Finset H)
    (h1 : ∀ β ∈ s, p β = α) (h2 : ∀ β, p β = α → f β ≠ 0 → β ∈ s) :
    fibreSum p f α = ∑ β ∈ s, f β := by
  refine finsum_mem_eq_sum_of_inter_support_eq f ?_
  ext β
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.mem_coe]
  exact ⟨fun h => ⟨h2 β h.1 h.2, h.2⟩, fun h => ⟨h1 β h.1, h.2⟩⟩

variable {eH : H →+ ℝ} {eG : G →+ ℝ}



/-- The series on `G` whose coefficient at `α` is the fibre sum of `f`. Every subset of `G` of
bounded energy is finite, so this is a Novikov series. -/
noncomputable def fibrePushFun (p : H →+ G) (hG : ∀ C : ℝ, {α : G | eG α < C}.Finite)
    (f : NovikovSeries K H eH) : NovikovSeries K G eG where
  coeff α := fibreSum p f.coeff α
  finite_lt C := (hG C).subset fun _ h => h.2

/-- Summing over fibres of an additive map is multiplicative on series with finite fibres. -/
theorem fibrePushFun_mul (p : H →+ G) (hanti : ∀ α : G, {q : G × G | q.1 + q.2 = α}.Finite)
    (hG : ∀ C : ℝ, {α : G | eG α < C}.Finite) {f g : NovikovSeries K H eH}
    (hf : ∀ α, {β | p β = α ∧ f.coeff β ≠ 0}.Finite)
    (hg : ∀ α, {β | p β = α ∧ g.coeff β ≠ 0}.Finite) :
    fibrePushFun p hG (f * g) = fibrePushFun p hG f * fibrePushFun p hG g := by
  classical
  refine NovikovSeries.ext fun α => ?_
  set T := (finite_pairs p hanti hf hg α).toFinset with hT
  have hTmem : ∀ q, q ∈ T ↔ p q.1 + p q.2 = α ∧ f.coeff q.1 ≠ 0 ∧ g.coeff q.2 ≠ 0 :=
    fun q => by simp [hT]
  have hL : fibreSum p (f * g).coeff α = ∑ q ∈ T, f.coeff q.1 * g.coeff q.2 := by
    rw [fibreSum_eq_sum (T.image fun q => q.1 + q.2) ?_ ?_]
    · have hfib : ∀ β ∈ T.image (fun q => q.1 + q.2), (f * g).coeff β =
          ∑ q ∈ T with q.1 + q.2 = β, f.coeff q.1 * g.coeff q.2 := by
        intro β hβ
        refine NovikovSeries.coeff_mul_eq_sum (fun q hq => (mem_filter.mp hq).2) ?_
        intro u v huv hu hv
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hβ
        refine mem_filter.mpr ⟨(hTmem _).mpr ⟨?_, hu, hv⟩, huv⟩
        have h := ((hTmem q).mp hq).1
        change p u + p v = α
        rw [← h, ← map_add, ← map_add, huv]
      rw [Finset.sum_congr rfl hfib]
      exact Finset.sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem _ hq) _
    · intro β hβ
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hβ
      rw [map_add]
      exact ((hTmem q).mp hq).1
    · intro β hpβ hβ
      obtain ⟨u, v, huv, hu, hv⟩ := NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hβ
      exact mem_image.mpr ⟨(u, v), (hTmem _).mpr ⟨by
        change p u + p v = α
        rw [← map_add, huv, hpβ], hu, hv⟩, huv⟩
  change fibreSum p (f * g).coeff α = _
  rw [hL, NovikovSeries.coeff_mul_eq_sum (s := (hanti α).toFinset)
    (fun r hr => (Set.Finite.mem_toFinset _).mp hr)
    (fun u v huv _ _ => (Set.Finite.mem_toFinset _).mpr huv)]
  have hr : ∀ r ∈ (hanti α).toFinset,
      (fibrePushFun p hG f).coeff r.1 * (fibrePushFun p hG g).coeff r.2 =
        ∑ q ∈ T with (p q.1, p q.2) = r, f.coeff q.1 * g.coeff q.2 := by
    intro r hr
    have hrα : r.1 + r.2 = α := (Set.Finite.mem_toFinset _).mp hr
    change fibreSum p f.coeff r.1 * fibreSum p g.coeff r.2 = _
    rw [fibreSum_eq_sum (hf r.1).toFinset (fun β hβ => ((Set.Finite.mem_toFinset _).mp hβ).1)
        (fun β h1 h2 => (Set.Finite.mem_toFinset _).mpr ⟨h1, h2⟩),
      fibreSum_eq_sum (hg r.2).toFinset (fun β hβ => ((Set.Finite.mem_toFinset _).mp hβ).1)
        (fun β h1 h2 => (Set.Finite.mem_toFinset _).mpr ⟨h1, h2⟩),
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_filter, hTmem]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by rw [h1, h3, hrα], h2, h4⟩, Prod.ext h1 h3⟩
    · rintro ⟨⟨-, h2, h4⟩, h5⟩
      exact ⟨⟨congrArg Prod.fst h5, h2⟩, congrArg Prod.snd h5, h4⟩
  rw [Finset.sum_congr rfl hr]
  exact (Finset.sum_fiberwise_of_maps_to (fun q hq =>
    (Set.Finite.mem_toFinset _).mpr ((hTmem q).mp hq).1) _).symm

/-- `fibrePushFun` as a ring homomorphism on the series with finite fibres. -/
noncomputable def fibrePush (p : H →+ G) (hanti : ∀ α : G, {q : G × G | q.1 + q.2 = α}.Finite)
    (hG : ∀ C : ℝ, {α : G | eG α < C}.Finite) :
    fibreFiniteSubring (K := K) (eH := eH) p hanti →+* NovikovSeries K G eG where
  toFun f := fibrePushFun p hG f.1
  map_one' := by
    classical
    refine NovikovSeries.ext fun α => ?_
    change fibreSum p (1 : NovikovSeries K H eH).coeff α = (1 : NovikovSeries K G eG).coeff α
    rw [NovikovSeries.coeff_one]
    split_ifs with hα
    · subst hα
      rw [fibreSum_eq_sum {0} (by simp) ?_, sum_singleton, NovikovSeries.coeff_one,
        ite_eq_left rfl]
      intro β _ hβ
      by_contra h
      exact hβ (by rw [NovikovSeries.coeff_one, ite_eq_right (by simpa using h)])
    · rw [fibreSum_eq_sum ∅ (by simp) ?_, sum_empty]
      intro β hpβ hβ
      exfalso
      apply hα
      have h0 : β = 0 := by
        by_contra h
        exact hβ (by rw [NovikovSeries.coeff_one, ite_eq_right h])
      rw [← hpβ, h0, map_zero]
  map_mul' f g := fibrePushFun_mul p hanti hG f.2 g.2
  map_zero' := by
    refine NovikovSeries.ext fun α => ?_
    change fibreSum p (0 : NovikovSeries K H eH).coeff α = 0
    exact (fibreSum_eq_sum ∅ (by simp) fun _ _ h => absurd rfl h).trans sum_empty
  map_add' f g := by
    classical
    refine NovikovSeries.ext fun α => ?_
    have hf : ∀ α, {β | p β = α ∧ f.1.coeff β ≠ 0}.Finite := f.2
    have hg : ∀ α, {β | p β = α ∧ g.1.coeff β ≠ 0}.Finite := g.2
    change fibreSum p (f.1 + g.1).coeff α = fibreSum p f.1.coeff α + fibreSum p g.1.coeff α
    set s := (hf α).toFinset ∪ (hg α).toFinset with hs
    have hs1 : ∀ β ∈ s, p β = α := fun β hβ => by
      rcases mem_union.mp hβ with h | h
      · exact ((Set.Finite.mem_toFinset _).mp h).1
      · exact ((Set.Finite.mem_toFinset _).mp h).1
    have hfs : ∀ β, p β = α → f.1.coeff β ≠ 0 → β ∈ s := fun β h1 h2 =>
      mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨h1, h2⟩)
    have hgs : ∀ β, p β = α → g.1.coeff β ≠ 0 → β ∈ s := fun β h1 h2 =>
      mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨h1, h2⟩)
    rw [fibreSum_eq_sum s hs1 ?_, fibreSum_eq_sum s hs1 hfs, fibreSum_eq_sum s hs1 hgs,
      ← sum_add_distrib]
    · exact Finset.sum_congr rfl fun β _ => NovikovSeries.coeff_add _ _ _
    · intro β h1 h2
      by_cases h : f.1.coeff β = 0
      · refine hgs β h1 fun h' => h2 ?_
        rw [NovikovSeries.coeff_add, h, h', add_zero]
      · exact hfs β h1 h

end HodgeAtoms.SourceMapInjective
