module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_components

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

local notation3 "Sp(" C ", " E ")" =>
  {y : (PointedPrestableFamily.total C) |
    y ∈ E ∧ (y ∉ (PointedPrestableFamily.toBase C).smoothLocus ∨
      ∃ i, y ∈ Set.range (PointedPrestableFamily.marking C i))}

/-- Stability on a geometric fibre is equivalent to stability of the marked pieces.
Every attachment replaces a marking on each piece by a nonsmooth point. -/
theorem bigJFixed_clutch_stable {K : Type} [Field K] [IsAlgClosed K] {I : Type}
    {V : Scheme.{0}} {q : V ⟶ Spec (.of K)} [LocallyOfFiniteType q]
    {m : I → ℕ} {k : ℕ} (A : ∀ i, PrestableMap q (m i)) (G : PrestableMap q k)
    (ha : ∀ i, GenusZero (A i).curve.toBase) (hg : GenusZero G.curve.toBase)
    (j : ∀ i, (A i).curve.total ⟶ G.curve.total) [∀ i, IsClosedImmersion (j i)]
    (map : ∀ i, j i ≫ G.map = (A i).map)
    (cover : ∀ z : G.curve.total, ∃ i, z ∈ Set.range (j i))
    (marks : ∀ i (x : (A i).curve.total), (∃ a, x ∈ Set.range ((A i).curve.marking a)) ↔
      (∃ a, j i x ∈ Set.range (G.curve.marking a)) ∨ ∃ l, i ≠ l ∧ j i x ∈ Set.range (j l)) :
    G.IsStableFiber ↔ ∀ i, (A i).IsStableFiber := by
  have cross (i l : I) (h : i ≠ l) : (Set.range (j i) ∩ Set.range (j l)).Finite := by
    have hf : (⋃ a, Set.range ((A i).curve.marking a)).Finite :=
      Set.finite_iUnion fun _ => Set.finite_range _
    apply (hf.image (j i)).subset
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, Set.mem_iUnion.mpr ((marks i x).mpr (.inr ⟨l, h, hx⟩)), rfl⟩
  obtain ⟨im, onto, one⟩ := bigJFixed_clutch_components (fun i => (A i).curve.total)
    (fun i => (A i).curve.toBase) j cover cross
  have contr (i : I) (E : Set (A i).curve.total) (hE : E ∈ irreducibleComponents (A i).curve.total) :
      G.IsContractedComponent (j i '' E) ↔ (A i).IsContractedComponent E := by
    rw [PrestableMap.isContractedComponent_iff, PrestableMap.isContractedComponent_iff,
      and_iff_right (im i E hE), and_iff_right hE, ← map i]
    rw [Set.image_image]
    rfl
  have card (i : I) (E : Set (A i).curve.total) (hE : E ∈ irreducibleComponents (A i).curve.total) :
      Sp(G.curve, j i '' E).ncard = Sp((A i).curve, E).ncard := by
    have hinj := (j i).isClosedEmbedding.injective
    have same (x : (A i).curve.total) (hx : x ∈ E) :
        (j i x ∉ G.curve.toBase.smoothLocus ∨ ∃ a, j i x ∈ Set.range (G.curve.marking a)) ↔
        (x ∉ (A i).curve.toBase.smoothLocus ∨ ∃ a, x ∈ Set.range ((A i).curve.marking a)) := by
      rw [marks]
      constructor
      · rintro (h | h)
        · obtain ⟨D, hD, ne, hd⟩ := A2_exists_other_irreducibleComponent hg (im i E hE)
            ⟨x, hx, rfl⟩ h
          obtain ⟨l, F, hF, rfl⟩ := onto D hD
          by_cases e : i = l
          · subst l
            left
            intro sm
            obtain ⟨y, hy, eq⟩ := hd
            have hxy := hinj eq
            subst y
            exact ne (congrArg (Set.image (j i)) (eq_of_mem_smoothLocus_irreducibleComponents
              (A i).curve.toBase sm hF hE hy hx))
          · exact .inr (.inr ⟨l, e, Set.image_subset_range _ _ hd⟩)
        · exact .inr (.inl h)
      · rintro (h | h | ⟨l, ne, y, hy⟩)
        · obtain ⟨F, hF, ne, hf⟩ := A2_exists_other_irreducibleComponent (ha i) hE hx h
          left
          intro sm
          have eq := eq_of_mem_smoothLocus_irreducibleComponents G.curve.toBase sm
            (im i F hF) (im i E hE) ⟨x, hf, rfl⟩ ⟨x, hx, rfl⟩
          exact ne (Set.image_injective.mpr hinj eq)
        · exact .inr h
        · left
          intro sm
          have eq := eq_of_mem_smoothLocus_irreducibleComponents G.curve.toBase sm
            (im i E hE) (im l _ (irreducibleComponent_mem_irreducibleComponents y))
            ⟨x, hx, rfl⟩ ⟨y, mem_irreducibleComponent, hy⟩
          exact ne (one i l E hE (eq ▸ Set.image_subset_range _ _))
    have eq : Sp(G.curve, j i '' E) = j i '' Sp((A i).curve, E) := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        exact ⟨x, ⟨hx, (same x hx).mp h⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (same x hx).mpr h⟩
    rw [eq, Set.ncard_image_of_injective _ hinj]
  constructor
  · intro h i
    apply A4
    intro E hE
    have hm := hE.mem_irreducibleComponents
    rw [← card i E hm]
    exact A5 G hg h ((contr i E hm).mpr hE)
  · intro h
    apply A4
    intro D hD
    obtain ⟨i, E, hE, rfl⟩ := onto D hD.mem_irreducibleComponents
    rw [card i E hE]
    exact A5 (A i) (ha i) (h i) ((contr i E hE).mp hD)

end HodgeAtoms
