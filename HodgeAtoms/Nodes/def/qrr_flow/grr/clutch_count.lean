module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_components

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.torsor
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import TauCeti.AlgebraicGeometry.Pullback.Carrier
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
import TauCeti.AlgebraicGeometry.Noetherian
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

local notation3 "Sp(" C ", " E ")" =>
  {y : (PointedPrestableFamily.total C) |
    y ∈ E ∧ (y ∉ (PointedPrestableFamily.toBase C).smoothLocus ∨
      ∃ i, y ∈ Set.range (PointedPrestableFamily.marking C i))}

/-- Clutching preserves contracted components and their special-point counts over an algebraically closed field. -/
theorem qrrClutchCount {K : Type} [Field K] [IsAlgClosed K] {I : Type}
    {V : Scheme.{0}} {q : V ⟶ Spec (.of K)} 
    {m : I → ℕ} {k : ℕ} (A : ∀ i, PrestableMap q (m i)) (G : PrestableMap q k)
    (ha : ∀ i, GenusZero (A i).curve.toBase) (hg : GenusZero G.curve.toBase)
    (j : ∀ i, (A i).curve.total ⟶ G.curve.total) [∀ i, IsClosedImmersion (j i)]
    (map : ∀ i, j i ≫ G.map = (A i).map)
    (cover : ∀ z : G.curve.total, ∃ i, z ∈ Set.range (j i))
    (marks : ∀ i (x : (A i).curve.total), (∃ a, x ∈ Set.range ((A i).curve.marking a)) ↔
      (∃ a, j i x ∈ Set.range (G.curve.marking a)) ∨ ∃ l, i ≠ l ∧ j i x ∈ Set.range (j l))
    (i : I) {E : Set (A i).curve.total} (hE : (A i).IsContractedComponent E) :
    ∃ h : G.IsContractedComponent (j i '' E),
      specialPointCount G.curve h.mem_irreducibleComponents.1.genericPoint =
        specialPointCount (A i).curve hE.mem_irreducibleComponents.1.genericPoint := by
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
  have h := (contr i E hE.mem_irreducibleComponents).mpr hE
  have : AlgebraicGeometry.IsNoetherian G.curve.total := isNoetherian_of_finiteType G.curve.toBase
  have : AlgebraicGeometry.IsNoetherian (A i).curve.total := isNoetherian_of_finiteType (A i).curve.toBase
  refine ⟨h,?_⟩
  rw [specialPointCount_eq_ncard_of_component
        (subsingleton_cohomology_one_of_genusZero _ hg) h.mem_irreducibleComponents,
      specialPointCount_eq_ncard_of_component
        (subsingleton_cohomology_one_of_genusZero _ (ha i)) hE.mem_irreducibleComponents]
  exact card i E hE.mem_irreducibleComponents

/-- The pullback of a clutching inclusion preserves contracted components and special-point counts on each geometric fibre. -/
theorem qrrClutchFiber {I : Type} {V S : Scheme.{0}} {q : V ⟶ S}
     {m : I → ℕ} {k : ℕ}
    (A : ∀ i, PrestableMap q (m i)) (G : PrestableMap q k)
    (ha : ∀ i, GenusZero (A i).curve.toBase) (hg : GenusZero G.curve.toBase)
    (j : ∀ i, (A i).curve.total ⟶ G.curve.total) [∀ i, IsClosedImmersion (j i)]
    (map : ∀ i, j i ≫ G.map = (A i).map)
    (cover : ∀ z : G.curve.total, ∃ i, z ∈ Set.range (j i))
    (marks : ∀ i (x : (A i).curve.total), (∃ a, x ∈ Set.range ((A i).curve.marking a)) ↔
      (∃ a, j i x ∈ Set.range (G.curve.marking a)) ∨ ∃ l, i ≠ l ∧ j i x ∈ Set.range (j l))
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    (i : I) {E : Set ((A i).pullback s).curve.total} (hE : ((A i).pullback s).IsContractedComponent E) :
    let B : PrestableMap G.curve.toBase (m i) :=
      ⟨(A i).curve, j i, by rw [← G.w, ← Category.assoc, map, PrestableMap.w]⟩
    ∃ h : (G.pullback s).IsContractedComponent ((B.pullback s).map '' E),
      specialPointCount (G.pullback s).curve h.mem_irreducibleComponents.1.genericPoint =
        specialPointCount ((A i).pullback s).curve hE.mem_irreducibleComponents.1.genericPoint := by
  let B (i : I) : PrestableMap G.curve.toBase (m i) :=
    ⟨(A i).curve, j i, by rw [← G.w, ← Category.assoc, map, PrestableMap.w]⟩
  intro b
  let r (i : I) : ((A i).pullback s).curve.total ⟶ (G.pullback s).curve.total :=
    ((B i).pullback s).map
  let t := pullback.fst G.curve.toBase s
  have hr (i : I) : IsPullback (r i) (pullback.fst (A i).curve.toBase s) t (j i) :=
    (B i).isPullback_pullback_map s
  have hc (i : I) : IsClosedImmersion (r i) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (hr i).flip (inferInstanceAs (IsClosedImmersion (j i)))
  have ran (i : I) : Set.range (r i) = t ⁻¹' Set.range (j i) :=
    Scheme.Pullback.range_fst_of_isPullback (hr i)
  have mark {n : ℕ} (P : PointedPrestableFamily S n) (x : (P.pullback s).total) :
      (∃ a, x ∈ Set.range ((P.pullback s).marking a)) ↔
        ∃ a, pullback.fst P.toBase s x ∈ Set.range (P.marking a) := by
    apply exists_congr
    intro a
    rw [Scheme.Pullback.range_fst_of_isPullback (P.isPullback_pullback_marking s a)]
    rfl
  refine qrrClutchCount (fun i => (A i).pullback s) (G.pullback s)
    (fun i => GenusZero.of_isPullback (IsPullback.of_hasPullback _ s) (ha i))
    (GenusZero.of_isPullback (IsPullback.of_hasPullback _ s) hg) r ?_ ?_ ?_ i hE
  · intro i
    apply pullback.hom_ext
    · erw [Category.assoc, G.pullback_map_fst, (A i).pullback_map_fst, ← Category.assoc,
        show r i ≫ pullback.fst G.curve.toBase s = _ from (hr i).w, Category.assoc, map]
      rfl
    · rw [Category.assoc, show (G.pullback s).map ≫ pullback.snd q s = _ from (G.pullback s).w]
      exact ((B i).pullback s).w.trans ((A i).pullback s).w.symm
  · intro z
    obtain ⟨i, hi⟩ := cover (t z)
    exact ⟨i, by rw [ran]; exact hi⟩
  · intro i x
    have e : t (r i x) = j i (pullback.fst (A i).curve.toBase s x) := by
      erw [← Scheme.Hom.comp_apply, (hr i).w, Scheme.Hom.comp_apply]
    change (∃ a, x ∈ Set.range (((A i).curve.pullback s).marking a)) ↔
      (∃ a, r i x ∈ Set.range ((G.curve.pullback s).marking a)) ∨ _
    erw [mark, mark, marks]
    simp only [ran, show pullback.fst G.curve.toBase s = t from rfl, e]
    exact or_congr Iff.rfl (exists_congr fun l => and_congr Iff.rfl
      (show j i (pullback.fst (A i).curve.toBase s x) ∈ Set.range (j l) ↔
        t (r i x) ∈ Set.range (j l) by rw [e]))

end HodgeAtoms
