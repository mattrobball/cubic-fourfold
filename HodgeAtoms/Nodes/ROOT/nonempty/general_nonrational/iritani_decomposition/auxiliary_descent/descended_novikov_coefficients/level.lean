module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom

public section

open scoped DirectSum

universe u v w'

namespace HodgeAtoms

/-- Read one level lift of an element that is, in every homogeneous quotient, eventually the
finite sum of homogeneous terms. If every term the reader detects has the same degree, the read
value is eventually the finite sum of the values on the terms. -/
theorem levelLift_eq_sum_of_eventual
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (Q : QuotientComponentProductData G K J alg_mem hmul)
    {T : Type w'} [AddCommGroup T] [Module R T] (n : ℕ) (f : P →ₗ[R] T)
    (hf : ∀ y ∈ J n, f y = 0)
    (y : degreewiseBulkCoordinateCompletion Q)
    {I : Type*} (terms : I → P) (deg : I → ℤ) (w0 : ℤ)
    (hdeg : ∀ i, f (terms i) ≠ 0 → deg i = w0)
    (hmem : ∀ i, terms i ∈ G (deg i))
    (h : ∀ w : ℤ, ∃ s : Finset I, ∀ t : Finset I, s ⊆ t →
      (Q.quotientTower w).limπ n (degreewiseCompletionComponent Q y w) =
        (Q.quotientTower w).limπ n (degreewiseCompletionComponent Q
          (degreewiseCompletionCanonicalMap Q (∑ i ∈ t, terms i)) w)) :
    ∃ s : Finset I, ∀ t : Finset I, s ⊆ t →
      degreewiseCompletionLevelLift Q n f hf y = ∑ i ∈ t, f (terms i) := by
  classical
  choose s hs using h
  let supp : Finset ℤ := (show ⨁ j : ℤ, ↥((Q.quotientTower j).lim) from y).support
  let W := insert w0 supp
  refine ⟨W.biUnion s, fun t ht => ?_⟩
  have hsum : ∑ i ∈ t, terms i ∈ (⊤ : Submodule R P) := trivial
  let part (w : ℤ) : G w :=
    ⟨∑ i ∈ t.filter (fun i => deg i = w), terms i, Submodule.sum_mem _ fun i hi => by
      rw [← (Finset.mem_filter.mp hi).2]
      exact hmem i⟩
  have hcomp (w : ℤ) : degreewiseCompletionComponent Q
      (degreewiseCompletionCanonicalMap Q (∑ i ∈ t, terms i)) w =
      TauCeti.ModuleTower.toLimQuotients (K w) (Q.kernel_antitone w) (part w) := by
    let U := insert w (t.image deg)
    have hsplit : ∑ i ∈ t, terms i = ∑ u ∈ U, ((part u : G u) : P) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem deg hi)) terms
    rw [hsplit, map_sum, degreewiseCompletionComponent_eq_apply]
    simp only [degreewiseCompletionCanonicalMap_of_mem]
    change DirectSum.component R ℤ (fun j => ↥((Q.quotientTower j).lim)) w
      (∑ u ∈ U, DirectSum.lof R ℤ (fun j => ↥((Q.quotientTower j).lim)) u
        (TauCeti.ModuleTower.toLimQuotients (K u) (Q.kernel_antitone u) (part u))) = _
    rw [map_sum, Finset.sum_eq_single w]
    · exact DirectSum.component.lof_self R w _
    · intro u _ hu
      change (DirectSum.of (fun j => ↥((Q.quotientTower j).lim)) u
        (TauCeti.ModuleTower.toLimQuotients (K u) (Q.kernel_antitone u) (part u))) w = 0
      exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hu)
    · intro hw
      exact (hw (Finset.mem_insert_self _ _)).elim
  have hrep (w : ℤ) (hw : w ∈ W) :
      (degreewiseCompletionComponent Q y w).val n =
        TauCeti.ModuleTower.quotientsπ (K w) (Q.kernel_antitone w) n (part w) := by
    have h1 := hs w t ((Finset.subset_biUnion_of_mem s hw).trans ht)
    rw [hcomp w] at h1
    simp only [TauCeti.ModuleTower.limπ_apply] at h1
    exact h1.trans (LinearMap.congr_fun
      (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w) (Q.kernel_antitone w) n) (part w))
  let r (w : ℤ) : G w := if w ∈ supp then part w else 0
  have hr (w : ℤ) : TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) n
      ((degreewiseCompletionComponent Q y w).val n) = Submodule.Quotient.mk (r w) := by
    by_cases hw : w ∈ supp
    · rw [hrep w (Finset.mem_insert_of_mem hw),
        TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
      simp only [r, ite_eq_left hw]
    · have h0 : degreewiseCompletionComponent Q y w = 0 := by
        rw [degreewiseCompletionComponent_eq_apply]
        exact DFinsupp.notMem_support_iff.mp hw
      simp only [r, ite_eq_right hw, h0, Submodule.Quotient.mk_zero]
      exact map_zero _
  have hout : f (part w0 : P) ≠ 0 → w0 ∈ supp := by
    intro hne
    by_contra hw
    have h0 : degreewiseCompletionComponent Q y w0 = 0 := by
      rw [degreewiseCompletionComponent_eq_apply]
      exact DFinsupp.notMem_support_iff.mp hw
    have h1 := hrep w0 (Finset.mem_insert_self _ _)
    rw [h0] at h1
    have h2 : TauCeti.ModuleTower.quotientsπ (K w0) (Q.kernel_antitone w0) n (part w0) = 0 :=
      h1.symm
    have h3 := (TauCeti.ModuleTower.quotientsπ_eq_zero_iff (K w0) (Q.kernel_antitone w0)).mp h2
    exact hne (hf _ ((Q.kernel_iff w0 n (part w0)).mp h3))
  have hzero (i : I) (hi : deg i ≠ w0) : f (terms i) = 0 := by
    by_contra hne
    exact hi (hdeg i hne)
  have hpart (w : ℤ) (hw : w ≠ w0) : f (part w : P) = 0 := by
    change f (∑ i ∈ t.filter (fun i => deg i = w), terms i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi => hzero i (by rw [(Finset.mem_filter.mp hi).2]; exact hw)
  have htotal : ∑ i ∈ t, f (terms i) = f (part w0 : P) := by
    change _ = f (∑ i ∈ t.filter (fun i => deg i = w0), terms i)
    rw [map_sum]
    exact (Finset.sum_filter_of_ne fun i _ hne => hdeg i hne).symm
  rw [degreewiseCompletionLevelLift_eq_sum_rep Q y r hr le_rfl f hf, htotal, map_sum]
  change ∑ w ∈ supp, f (r w : P) = f (part w0 : P)
  have hr' (w : ℤ) (hw : w ∈ supp) : f (r w : P) = f (part w : P) := by
    simp only [r, ite_eq_left hw]
  rw [Finset.sum_congr rfl hr']
  by_cases hw0 : w0 ∈ supp
  · exact Finset.sum_eq_single_of_mem w0 hw0 fun w _ hw => hpart w hw
  · have h0 : f (part w0 : P) = 0 := by
      by_contra hne
      exact hw0 (hout hne)
    rw [h0]
    exact Finset.sum_eq_zero fun w hw => hpart w fun h => hw0 (h ▸ hw)

/-- A value that is eventually the finite sum of terms supported on an injective family is
the sum over the family, and only finitely many of those terms are nonzero. -/
theorem finsum_of_eventual_sum
    {I D T : Type*} [AddCommGroup T] (L : T) (F : I → T) (e : D → I)
    (he : Function.Injective e) (hF : ∀ i, i ∉ Set.range e → F i = 0)
    (h : ∃ s : Finset I, ∀ t : Finset I, s ⊆ t → L = ∑ i ∈ t, F i) :
    (Function.support (fun d => F (e d))).Finite ∧ L = ∑ᶠ d, F (e d) := by
  classical
  obtain ⟨s, hs⟩ := h
  have hsupp : Function.support (fun d => F (e d)) ⊆ ↑(s.preimage e he.injOn) := by
    intro d hd
    rw [Finset.coe_preimage]
    by_contra hns
    have h1 := hs s le_rfl
    have h2 := hs (insert (e d) s) (Finset.subset_insert _ _)
    rw [Finset.sum_insert (show e d ∉ s from hns), ← h1] at h2
    exact hd (add_eq_right.mp h2.symm)
  refine ⟨(Finset.finite_toSet _).subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_preimage e s he.injOn F (fun i _ hi => hF i hi)]
  exact hs s le_rfl

/-- Composing the reader of a level lift with a linear map composes the lift with it. -/
theorem degreewiseCompletionLevelLift_comp
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (Q : QuotientComponentProductData G K J alg_mem hmul)
    {T U : Type} [AddCommGroup T] [Module R T] [AddCommGroup U] [Module R U]
    (n : ℕ) (f : P →ₗ[R] T) (hf : ∀ y ∈ J n, f y = 0) (g : T →ₗ[R] U)
    (hgf : ∀ y ∈ J n, (g ∘ₗ f) y = 0) (y : degreewiseBulkCoordinateCompletion Q) :
    degreewiseCompletionLevelLift Q n (g ∘ₗ f) hgf y =
      g (degreewiseCompletionLevelLift Q n f hf y) := by
  induction y using degreewiseCompletion_induction Q with
  | h0 => simp
  | hof w u =>
    obtain ⟨a, ha⟩ := degreewiseCompletion_exists_rep Q n w u
    rw [degreewiseCompletionLevelLift_of Q n (g ∘ₗ f) hgf w u a ha,
      degreewiseCompletionLevelLift_of Q n f hf w u a ha, LinearMap.comp_apply]
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end HodgeAtoms
