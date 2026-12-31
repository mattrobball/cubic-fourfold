module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If the image of a component of the blowup of a prestable curve at its nodes lies in an
irreducible component `E` of the curve, it is all of `E`. -/
theorem subset_image_blowupToBase_of_mem_irreducibleComponents {K : Type u} [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]
    (v : irreducibleComponents (X.singularLocus K).blowup) {E : Set X}
    (hE : E ∈ irreducibleComponents X)
    (hv : (X.singularLocus K).blowupToBase '' (v : Set (X.singularLocus K).blowup) ⊆ E) :
    E ⊆ (X.singularLocus K).blowupToBase '' (v : Set (X.singularLocus K).blowup) := by
  have hnod := PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := X ↘ Spec (.of K))
  have hred : GeometricallyReduced (X ↘ Spec (.of K)) := hnod.geometricallyReduced
  have hd : Dense ((X ↘ Spec (.of K)).smoothLocus : Set X) :=
    (X ↘ Spec (.of K)).dense_smoothLocus_of_geometricallyReduced
  have hint : interior ((X.singularLocus K).support : Set X) = ∅ := by
    rw [X.support_singularLocus_eq_compl_smoothLocus, interior_compl, hd.closure_eq,
      Set.compl_univ]
  have hw := (X.singularLocus K).witness_blowupToBase hint
  have hvo : IsOpen (v : Set (X.singularLocus K).blowup) := by
    simpa using (X.blowupComponent v).isOpen
  have := X.isFinite_blowupToBase_singularLocus hnod
  obtain ⟨b, hbv, hb⟩ := hw.dense_preimage.inter_open_nonempty _ hvo v.property.1.nonempty
  have hbs : (X.singularLocus K).blowupToBase b ∈ (X ↘ Spec (.of K)).smoothLocus := by
    by_contra hn
    exact hb ((X.mem_support_singularLocus_iff_notMem_smoothLocus (R := K) _).2 hn)
  have hC : IsClosed ((X.singularLocus K).blowupToBase ''
      (v : Set (X.singularLocus K).blowup)) :=
    (X.singularLocus K).blowupToBase.isClosedMap _
      (isClosed_of_mem_irreducibleComponents _ v.property)
  have hC' : IsClosed ((X.singularLocus K).blowupToBase ''
      (v : Set (X.singularLocus K).blowup)ᶜ) :=
    (X.singularLocus K).blowupToBase.isClosedMap _ hvo.isClosed_compl
  intro x hxE
  by_contra hx
  obtain ⟨y, -, hy1, hy2, hy3⟩ := hE.1.isPreirreducible _
    (((X ↘ Spec (.of K)).smoothLocus : Set X) ∩ ((X.singularLocus K).blowupToBase ''
      (v : Set (X.singularLocus K).blowup)ᶜ)ᶜ) hC.isOpen_compl
    ((X ↘ Spec (.of K)).smoothLocus.isOpen.inter hC'.isOpen_compl) ⟨x, hxE, hx⟩
    ⟨_, hv ⟨b, hbv, rfl⟩, hbs, by
      rintro ⟨b', hb', hbb'⟩
      exact hb' (X.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus hbb'.symm hbs ▸ hbv)⟩
  obtain ⟨c, rfl⟩ := (X.surjective_blowupToBase_singularLocus hnod).surj y
  by_cases hc : c ∈ (v : Set (X.singularLocus K).blowup)
  · exact hy1 ⟨c, hc, rfl⟩
  · exact hy3 ⟨c, hc, rfl⟩

/-- **Three markings on every component suffice.** A prestable map over a separably closed field
is a stable fibre as soon as every irreducible component of its source curve carries at least
three markings. -/
theorem isStableFiber_of_three_markings {K : Type u} [Field K] [IsSepClosed K] {V : Scheme.{u}}
    {q : V ⟶ Spec (.of K)} {n : ℕ} (F : PrestableMap q n)
    (h : ∀ E ∈ irreducibleComponents F.curve.total, ∃ t : Fin 3 ↪ Fin n,
      ∀ k, F.curve.marking (t k) (IsLocalRing.closedPoint K) ∈ E) : F.IsStableFiber := by
  classical
  rw [F.isStableFiber_iff]
  intro v _
  obtain ⟨E, hE, hvE⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (F.isIrreducible_image_blowupToBase v)
  obtain ⟨t, ht⟩ := h E hE
  have hm : ∀ k, F.curve.dualGraph.marking (t k) = v := fun k => by
    obtain ⟨b, hb, hbp⟩ :=
      subset_image_blowupToBase_of_mem_irreducibleComponents F.curve.total _ hE hvE (ht k)
    refine (F.curve.total.dualGraphVertexEquiv F.curve.markingPoint).injective ?_
    refine (F.curve.total.dualGraphVertexEquiv_marking_eq_iff F.curve.markingPoint (t k)
      (hbp.trans ?_) _).2 hb
    exact (congrArg (F.curve.marking (t k)) (Subsingleton.elim _ _)).trans
      (F.curve.coe_markingPoint (t k)).symm
  have h3 : 3 ≤ F.curve.dualGraph.numMarkings v := by
    rw [TauCeti.DualGraph.numMarkings_def]
    calc 3 = (Finset.univ.map t).card := by simp
      _ ≤ _ := Finset.card_le_card fun i hi => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hm k⟩
  rw [TauCeti.DualGraph.logCanonicalDegree_def]
  omega

end HodgeAtoms.Stack
