module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.curve_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.node_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.torsor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.forest_labelling
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry TopologicalSpace

universe u

namespace HodgeAtoms.Stack

/-- The pattern of a split normalization of a genus-zero marked prestable curve: the maps
`ν i` form a quotient cocone of `C.total` (jointly epimorphic, with descent for families
agreeing on each pair of node branches), the component graph they define is connected, and
it is a forest: for every field `κ`, values prescribed on the node pairs, compatible with
swapping the two branches of a node (the value changes sign), are differences of a
labelling of the components. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization"]
theorem splitNormalizationPattern {K : Type u} [Field K] {n m : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n)
    (hCgenus : GenusZero C.toBase)
    (ν : Fin m → (projectiveLine K ⟶ C.total))
    (hν : ∀ i, ν i ≫ C.toBase = projectiveLine K ↘ Spec (.of K))
    (hfin : ∀ i, IsFinite (ν i))
    (hsurj : ∀ x : C.total, ∃ i y, ν i y = x)
    (hinj : ∀ i i' y y', ν i y = ν i' y' → ν i y ∈ C.toBase.smoothLocus →
      i = i' ∧ y = y')
    (hopen : ∀ i, IsOpenImmersion ((ν i) ∣_ C.toBase.smoothLocus))
    (hbranch : ∀ i y, ν i y ∉ C.toBase.smoothLocus →
      ∃ p : Spec (.of K) ⟶ projectiveLine K,
        p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ ∧ y ∈ Set.range p) :
    (∀ (Z : Scheme.{u}) (f g : C.total ⟶ Z),
      (∀ i, ν i ≫ f = ν i ≫ g) → f = g) ∧
    (∀ (Z : Scheme.{u}) (f : Fin m → (projectiveLine K ⟶ Z)),
      (∀ (i j : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
        (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
        p ≫ ν i = p' ≫ ν j →
        ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus →
        ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus →
        p ≫ f i = p' ≫ f j) →
      ∃ φ : C.total ⟶ Z, ∀ i, ν i ≫ φ = f i) ∧
    (∀ i j : Fin m, Relation.ReflTransGen
      (fun a b => ∃ (p p' : Spec (.of K) ⟶ projectiveLine K)
        (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
        p ≫ ν a = p' ≫ ν b ∧
        ¬ Set.range (p ≫ ν a) ⊆ C.toBase.smoothLocus ∧
        ¬ Set.range (p' ≫ ν b) ⊆ C.toBase.smoothLocus) i j) ∧
    (∀ (κ : Type u) [Field κ]
      (b : ∀ (i j : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
        (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
        p ≫ ν i = p' ≫ ν j →
        ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus →
        ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus →
        ¬ (i = j ∧ p = p') → κ)
      (hb : ∀ (i j : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
        (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hnode : p ≫ ν i = p' ≫ ν j)
        (hni : ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus)
        (hnj : ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus)
        (hdiag : ¬ (i = j ∧ p = p')),
        b i j p p' hp hp' hnode hni hnj hdiag =
          -b j i p' p hp' hp hnode.symm hnj hni
            (fun h => hdiag ⟨h.1.symm, h.2.symm⟩)),
      ∃ a : Fin m → κ, ∀ (i j : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
        (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hnode : p ≫ ν i = p' ≫ ν j)
        (hni : ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus)
        (hnj : ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus)
        (hdiag : ¬ (i = j ∧ p = p')),
        a i - a j = b i j p p' hp hp' hnode hni hnj hdiag) := by
  classical
  -- Sections over `Spec K` are determined by their underlying point.
  have hsec : ∀ {X : Scheme.{u}} {q : X ⟶ Spec (.of K)} (f g : Spec (.of K) ⟶ X),
      f ≫ q = 𝟙 _ → g ≫ q = 𝟙 _ →
      f (IsLocalRing.closedPoint K) = g (IsLocalRing.closedPoint K) → f = g :=
    fun f g hf hg h => eq_of_apply_closedPoint_eq_of_comp_eq_id hf hg h
  -- Two branch sections at the same point of `C` give the same map to `C`.
  have hbranch_eq : ∀ {i j : Fin m} {p p' : Spec (.of K) ⟶ projectiveLine K}
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      (p ≫ ν i) (IsLocalRing.closedPoint K) = (p' ≫ ν j) (IsLocalRing.closedPoint K) →
      p ≫ ν i = p' ≫ ν j := by
    intro i j p p' hp hp' hpt
    exact @hsec _ C.toBase (p ≫ ν i) (p' ≫ ν j)
      (by rw [Category.assoc, hν i, hp]) (by rw [Category.assoc, hν j, hp']) hpt
  -- The value of a branch section at any point of `Spec K` is the branch point.
  have hpt_eq : ∀ {Y : Scheme.{u}} (f : Spec (.of K) ⟶ Y) (t : Spec (.of K)),
      f t = f (IsLocalRing.closedPoint K) := by
    intro Y f t
    congr 1
    exact Subsingleton.elim _ _
  -- `C.total` is connected: it is the fibre of the prestable family over `Spec K`.
  have hconnTotal : ConnectedSpace C.total := by
    haveI : ConnectedSpace ↥(pullback C.toBase (𝟙 (Spec (.of K)))) :=
      GeometricallyConnected.geometrically_connectedSpace (𝟙 (Spec (.of K)))
        (pullback.fst C.toBase (𝟙 (Spec (.of K))))
        (pullback.snd C.toBase (𝟙 (Spec (.of K))))
        (IsPullback.of_hasPullback C.toBase (𝟙 (Spec (.of K))))
    have hbij : Function.Bijective (pullback.fst C.toBase (𝟙 (Spec (.of K)))) :=
      ConcreteCategory.bijective_of_isIso _
    have hne : Nonempty C.total :=
      ⟨pullback.fst C.toBase (𝟙 (Spec (.of K))) (Classical.arbitrary _)⟩
    have hpre : PreconnectedSpace C.total := by
      refine ⟨?_⟩
      have himg := isPreconnected_univ.image _
        (pullback.fst C.toBase (𝟙 (Spec (.of K)))).continuous.continuousOn
      have hrange : (pullback.fst C.toBase (𝟙 (Spec (.of K)))) '' Set.univ = Set.univ := by
        rw [Set.image_univ]
        exact Set.range_eq_univ.mpr hbij.surjective
      rwa [hrange] at himg
    exact { toNonempty := hne, toPreconnectedSpace := hpre }
  haveI := hconnTotal
  -- Part 3: the component graph is connected.
  have hpart3 : ∀ i j : Fin m, Relation.ReflTransGen
      (fun a b => ∃ (p p' : Spec (.of K) ⟶ projectiveLine K)
        (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
        p ≫ ν a = p' ≫ ν b ∧
        ¬ Set.range (p ≫ ν a) ⊆ C.toBase.smoothLocus ∧
        ¬ Set.range (p' ≫ ν b) ⊆ C.toBase.smoothLocus) i j := by
    intro i j
    by_contra hcon
    set Af : Finset (Fin m) := Finset.univ.filter
      (fun a => Relation.ReflTransGen
        (fun a b => ∃ (p p' : Spec (.of K) ⟶ projectiveLine K)
          (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
          (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
          p ≫ ν a = p' ≫ ν b ∧
          ¬ Set.range (p ≫ ν a) ⊆ C.toBase.smoothLocus ∧
          ¬ Set.range (p' ≫ ν b) ⊆ C.toBase.smoothLocus) i a) with hAf
    set UA : Set C.total := ⋃ a ∈ Af, Set.range (ν a) with hUA
    set UB : Set C.total := ⋃ a ∈ Finset.univ \ Af, Set.range (ν a) with hUB
    have hclosed : ∀ a : Fin m, IsClosed (Set.range (ν a)) := by
      intro a
      haveI := hfin a
      have h := (ν a).isClosedMap Set.univ isClosed_univ
      rwa [Set.image_univ] at h
    have hUAclosed : IsClosed UA := isClosed_biUnion_finset (fun a _ => hclosed a)
    have hUBclosed : IsClosed UB := isClosed_biUnion_finset (fun a _ => hclosed a)
    have hcover : ∀ x : C.total, x ∈ UA ∨ x ∈ UB := by
      intro x
      obtain ⟨a, y, hy⟩ := hsurj x
      by_cases ha : a ∈ Af
      · exact Or.inl (Set.mem_biUnion ha (hy ▸ Set.mem_range_self y))
      · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
          (hy ▸ Set.mem_range_self y))
    have hdisj : ∀ x : C.total, x ∈ UA → x ∉ UB := by
      intro x hxA hxB
      obtain ⟨a, haAf, y, hy⟩ := Set.mem_iUnion₂.mp hxA
      obtain ⟨b, hbAf, y', hy'⟩ := Set.mem_iUnion₂.mp hxB
      have hbnot : b ∉ Af := (Finset.mem_sdiff.mp hbAf).2
      have haRT : Relation.ReflTransGen
          (fun a b => ∃ (p p' : Spec (.of K) ⟶ projectiveLine K)
            (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
            (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
            p ≫ ν a = p' ≫ ν b ∧
            ¬ Set.range (p ≫ ν a) ⊆ C.toBase.smoothLocus ∧
            ¬ Set.range (p' ≫ ν b) ⊆ C.toBase.smoothLocus) i a :=
        (Finset.mem_filter.mp haAf).2
      by_cases hxsm : x ∈ C.toBase.smoothLocus
      · have hab : a = b := (hinj a b y y' (hy.trans hy'.symm) (hy ▸ hxsm)).1
        exact hbnot (hab ▸ haAf)
      · obtain ⟨p, hp, hyp⟩ := hbranch a y (hy ▸ hxsm)
        obtain ⟨p', hp', hyp'⟩ := hbranch b y' (hy' ▸ hxsm)
        obtain ⟨t, ht⟩ := hyp
        obtain ⟨t', ht'⟩ := hyp'
        have hpc : p (IsLocalRing.closedPoint K) = y := (hpt_eq p t).symm.trans ht
        have hp'c : p' (IsLocalRing.closedPoint K) = y' := (hpt_eq p' t').symm.trans ht'
        have heq : p ≫ ν a = p' ≫ ν b := by
          apply hbranch_eq hp hp'
          have e1 : (p ≫ ν a) (IsLocalRing.closedPoint K) = x := by
            calc (p ≫ ν a) (IsLocalRing.closedPoint K)
                = ν a (p (IsLocalRing.closedPoint K)) := rfl
              _ = ν a y := by rw [hpc]
              _ = x := hy
          have e2 : (p' ≫ ν b) (IsLocalRing.closedPoint K) = x := by
            calc (p' ≫ ν b) (IsLocalRing.closedPoint K)
                = ν b (p' (IsLocalRing.closedPoint K)) := rfl
              _ = ν b y' := by rw [hp'c]
              _ = x := hy'
          rw [e1, e2]
        have hrange1 : Set.range (p ≫ ν a) = {x} := by
          rw [Set.range_eq_singleton_iff]
          intro s
          calc (p ≫ ν a) s = ν a (p s) := rfl
            _ = ν a (p (IsLocalRing.closedPoint K)) := by rw [hpt_eq p s]
            _ = ν a y := by rw [hpc]
            _ = x := hy
        have hrange2 : Set.range (p' ≫ ν b) = {x} := by
          rw [Set.range_eq_singleton_iff]
          intro s
          calc (p' ≫ ν b) s = ν b (p' s) := rfl
            _ = ν b (p' (IsLocalRing.closedPoint K)) := by rw [hpt_eq p' s]
            _ = ν b y' := by rw [hp'c]
            _ = x := hy'
        have hRTb : Relation.ReflTransGen
            (fun a b => ∃ (p p' : Spec (.of K) ⟶ projectiveLine K)
              (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
              (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
              p ≫ ν a = p' ≫ ν b ∧
              ¬ Set.range (p ≫ ν a) ⊆ C.toBase.smoothLocus ∧
              ¬ Set.range (p' ≫ ν b) ⊆ C.toBase.smoothLocus) i b :=
          Relation.ReflTransGen.tail haRT ⟨p, p', hp, hp', heq,
            by rw [hrange1]; exact fun h => hxsm (Set.singleton_subset_iff.mp h),
            by rw [hrange2]; exact fun h => hxsm (Set.singleton_subset_iff.mp h)⟩
        exact hbnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hRTb⟩)
    have hiA : i ∈ Af :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Relation.ReflTransGen.refl⟩
    have hjB : j ∈ Finset.univ \ Af := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ j, fun hj => hcon ?_⟩
      exact (Finset.mem_filter.mp hj).2
    have hneA : (ν i (Classical.arbitrary _)) ∈ UA :=
      Set.mem_biUnion hiA (Set.mem_range_self _)
    have hneB : (ν j (Classical.arbitrary _)) ∈ UB :=
      Set.mem_biUnion hjB (Set.mem_range_self _)
    have hcompl : UAᶜ = UB := by
      ext x
      simp only [Set.mem_compl_iff]
      constructor
      · intro hx
        rcases hcover x with h | h
        · exact absurd h hx
        · exact h
      · intro hx hxA
        exact hdisj x hxA hx
    have hUAeq : UA = UBᶜ := by
      rw [← hcompl, compl_compl]
    have hclopen : IsClopen UA := ⟨hUAclosed, by
      rw [hUAeq]
      exact hUBclosed.isOpen_compl⟩
    rcases isClopen_iff.mp hclopen with h | h
    · rw [h] at hneA
      exact hneA
    · exact hdisj _ (h.symm ▸ Set.mem_univ _) hneB
  -- Common facts about the curve and the branches.
  have hred : AlgebraicGeometry.IsReduced C.total := isReduced_of_prestableFamily_field K C.toBase
  have : IsProper C.toBase := inferInstance
  have : CompactSpace C.total := QuasiCompact.compactSpace_of_compactSpace C.toBase
  have : QuasiSeparatedSpace C.total := quasiSeparatedSpace_of_quasiSeparated C.toBase
  have := hfin
  set Sm : C.total.Opens := C.toBase.smoothLocus with hSm
  have hrange : ∀ (i : Fin m) (p : Spec (.of K) ⟶ projectiveLine K),
      ¬ Set.range (p ≫ ν i) ⊆ Sm ↔ ν i (p (IsLocalRing.closedPoint K)) ∉ Sm := by
    intro i p
    refine not_congr ⟨fun h => h ⟨_, rfl⟩, ?_⟩
    rintro h _ ⟨t, rfl⟩
    rw [hpt_eq (p ≫ ν i) t]
    exact h
  have himm : ∀ i, IsOpenImmersion ((ν i ⁻¹ᵁ Sm).ι ≫ ν i) := fun i => by
    rw [← morphismRestrict_ι]
    have := hopen i
    infer_instance
  have hinjSm : ∀ i i' y y', ν i y = ν i' y' → ν i y ∈ Sm → i = i' :=
    fun i i' y y' h hs => (hinj i i' y y' h hs).1
  have hev : ∀ (i : Fin m) (q : Spec (.of K) ⟶ projectiveLine K) (V : C.total.Opens),
      ν i (q (IsLocalRing.closedPoint K)) ∈ V → ⊤ ≤ q ⁻¹ᵁ (ν i ⁻¹ᵁ V) := by
    intro i q V h t _
    change ν i (q t) ∈ V
    rwa [Subsingleton.elim t (IsLocalRing.closedPoint K)]
  have happLE : ∀ {X : Scheme.{u}} {f g : Spec (.of K) ⟶ X}, f = g → ∀ (V : X.Opens)
      (e : ⊤ ≤ f ⁻¹ᵁ V) (e' : ⊤ ≤ g ⁻¹ᵁ V), f.appLE V ⊤ e = g.appLE V ⊤ e' := by
    intro X f g h V e e'
    subst h
    rfl
  -- Part 1: maps out of `C` are detected on the lines.
  have hpart1 : ∀ (Z : Scheme.{u}) (f g : C.total ⟶ Z),
      (∀ i, ν i ≫ f = ν i ≫ g) → f = g := by
    intro Z f g h
    have : ∀ i : ULift.{u} (Fin m), QuasiCompact (ν i.down) := fun i => inferInstance
    exact hom_ext_of_jointly_surjective (ι := ULift.{u} (Fin m)) (fun i => ν i.down)
      (fun x => by
        obtain ⟨i, y, h⟩ := hsurj x
        exact ⟨⟨i⟩, y, h⟩) f g (fun i => h i.down)
  -- Part 2: descent.
  have hpart2 : ∀ (Z : Scheme.{u}) (f : Fin m → (projectiveLine K ⟶ Z)),
      (∀ (i j : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
        (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
        p ≫ ν i = p' ≫ ν j →
        ¬ Set.range (p ≫ ν i) ⊆ Sm →
        ¬ Set.range (p' ≫ ν j) ⊆ Sm →
        p ≫ f i = p' ≫ f j) →
      ∃ φ : C.total ⟶ Z, ∀ i, ν i ≫ φ = f i := by
    intro Z f hcompat
    have hwd : ∀ i j y y', ν i y = ν j y' → f i y = f j y' := by
      intro i j y y' h
      by_cases hs : ν i y ∈ Sm
      · obtain ⟨rfl, rfl⟩ := hinj i j y y' h hs
        rfl
      · obtain ⟨p, hp, t, ht⟩ := hbranch i y hs
        obtain ⟨p', hp', t', ht'⟩ := hbranch j y' (h ▸ hs)
        have hc : p (IsLocalRing.closedPoint K) = y := (hpt_eq p t).symm.trans ht
        have hc' : p' (IsLocalRing.closedPoint K) = y' := (hpt_eq p' t').symm.trans ht'
        have e : p ≫ ν i = p' ≫ ν j := by
          refine hbranch_eq hp hp' ?_
          change ν i (p (IsLocalRing.closedPoint K)) = ν j (p' (IsLocalRing.closedPoint K))
          rw [hc, hc', h]
        have := hcompat i j p p' hp hp' e ((hrange i p).2 (by rwa [hc]))
          ((hrange j p').2 (by rw [hc', ← h]; exact hs))
        have := congrArg (fun g : Spec (.of K) ⟶ Z => g (IsLocalRing.closedPoint K)) this
        change f i (p (IsLocalRing.closedPoint K)) = f j (p' (IsLocalRing.closedPoint K)) at this
        rwa [hc, hc'] at this
    choose ix yx hxy using hsurj
    let φ₀ : C.total → Z := fun x => f (ix x) (yx x)
    have hφ₀ : ∀ i y, φ₀ (ν i y) = f i y := fun i y => hwd _ _ _ _ (hxy _)
    have hcont : Continuous φ₀ := by
      rw [continuous_iff_isClosed]
      intro F hF
      have : φ₀ ⁻¹' F = ⋃ i, ν i '' (f i ⁻¹' F) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
        constructor
        · intro hx
          exact ⟨ix x, yx x, hx, hxy x⟩
        · rintro ⟨i, y, hy, rfl⟩
          rwa [hφ₀]
      rw [this]
      exact isClosed_iUnion_of_finite fun i =>
        (ν i).isClosedMap _ (hF.preimage (f i).continuous)
    let W : Z.affineOpens → C.total.Opens := fun V => ⟨φ₀ ⁻¹' V.1, V.1.isOpen.preimage hcont⟩
    have he : ∀ (V : Z.affineOpens) (i : Fin m), ν i ⁻¹ᵁ W V ≤ f i ⁻¹ᵁ V.1 := by
      intro V i y hy
      have : φ₀ (ν i y) ∈ V.1 := hy
      rwa [hφ₀] at this
    have hsur : ∀ x : C.total, ∃ i y, ν i y = x := fun x => ⟨_, _, hxy x⟩
    have hsec' : ∀ (V : Z.affineOpens) (a : Γ(Z, V.1)), ∃ s : Γ(C.total, W V), ∀ i,
        ((ν i).app (W V)).hom s = ((f i).appLE V.1 (ν i ⁻¹ᵁ W V) (he V i)).hom a := by
      intro V a
      refine exists_app_eq_of_locally ν hsur (W V) _ fun x hx => ?_
      have hres : ∀ (U : C.total.Opens) (hU : U ≤ W V) (i : Fin m),
          ((projectiveLine K).presheaf.map (homOfLE ((ν i).preimage_mono hU)).op).hom
              (((f i).appLE V.1 (ν i ⁻¹ᵁ W V) (he V i)).hom a) =
            ((f i).appLE V.1 (ν i ⁻¹ᵁ U) (((ν i).preimage_mono hU).trans (he V i))).hom a := by
        intro U hU i
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
      by_cases hs : x ∈ Sm
      · refine ⟨W V ⊓ Sm, inf_le_left, ⟨hx, hs⟩, ?_⟩
        exact exists_app_eq_of_le_of_isOpenImmersion ν Sm (hopen := himm) hinjSm hsur
          (W V ⊓ Sm) inf_le_right _
      · obtain ⟨U, hxU, hUW, -, i₁, i₂, q₁, q₂, hq₁, hq₂, hx₁, hx₂, -, -, hglue, -⟩ :=
          exists_two_branches_at_node C.toBase ν hν hsur hinj hopen hbranch x hs (W V) hx
        have e₁ := hev i₁ q₁ U (hx₁.symm ▸ hxU)
        have e₂ := hev i₂ q₂ U (hx₂.symm ▸ hxU)
        have eν : q₁ ≫ ν i₁ = q₂ ≫ ν i₂ :=
          hbranch_eq hq₁ hq₂ (hx₁.trans hx₂.symm)
        have ef : q₁ ≫ f i₁ = q₂ ≫ f i₂ :=
          hcompat i₁ i₂ q₁ q₂ hq₁ hq₂ eν ((hrange _ _).2 (by rw [hx₁]; exact hs))
            ((hrange _ _).2 (by rw [hx₂]; exact hs))
        have hval : ∀ (i : Fin m) (q : Spec (.of K) ⟶ projectiveLine K)
            (e : ⊤ ≤ q ⁻¹ᵁ (ν i ⁻¹ᵁ U)),
            (q.appLE (ν i ⁻¹ᵁ U) ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
              (((f i).appLE V.1 (ν i ⁻¹ᵁ U) (((ν i).preimage_mono hUW).trans (he V i))).hom a) =
            ((q ≫ f i).appLE V.1 ⊤ (e.trans (q.preimage_mono
              (((ν i).preimage_mono hUW).trans (he V i))))  ≫
              (Scheme.ΓSpecIso (.of K)).hom).hom a := by
          intro i q e
          rw [← CommRingCat.comp_apply, ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
        obtain ⟨U', hU', hxU', b, hb⟩ := hglue e₁ e₂
          (fun i => ((f i).appLE V.1 (ν i ⁻¹ᵁ U)
            (((ν i).preimage_mono hUW).trans (he V i))).hom a) (by
          rw [hval, hval, happLE ef])
        refine ⟨U', hU'.trans hUW, hxU', b, fun i => ?_⟩
        rw [hb, hres U' (hU'.trans hUW), ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    choose θf hθ using hsec'
    have huniq : ∀ (V : C.total.Opens) (s s' : Γ(C.total, V)),
        (∀ i, ((ν i).app V).hom s = ((ν i).app V).hom s') → s = s' :=
      fun V s s' h => eq_of_app_eq_of_jointly_surjective ν hsur V s s' h
    let θ : ∀ V : Z.affineOpens, Γ(Z, V.1) →+* Γ(C.total, W V) := fun V =>
      { toFun := θf V
        map_one' := huniq _ _ _ fun i => by rw [hθ, map_one, map_one]
        map_mul' := fun a b => huniq _ _ _ fun i => by rw [map_mul, hθ, hθ, hθ, map_mul]
        map_zero' := huniq _ _ _ fun i => by rw [hθ, map_zero, map_zero]
        map_add' := fun a b => huniq _ _ _ fun i => by rw [map_add, hθ, hθ, hθ, map_add] }
    let g : ∀ V : Z.affineOpens, (W V).toScheme ⟶ Z := fun V =>
      (W V).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (θ V)) ≫ V.2.fromSpec
    have hg : ∀ (V : Z.affineOpens) (i : Fin m),
        (ν i ∣_ W V) ≫ g V = (ν i ⁻¹ᵁ W V).ι ≫ f i := by
      intro V i
      have hθa : CommRingCat.ofHom (θ V) ≫ (ν i).app (W V) =
          (f i).appLE V.1 (ν i ⁻¹ᵁ W V) (he V i) := by
        ext a
        exact hθ V a i
      change (ν i ∣_ W V) ≫ (W V).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (θ V)) ≫ V.2.fromSpec = _
      rw [← Scheme.Opens.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, hθa,
        Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc]
      exact (congrArg (_ ≫ ·) (IsAffineOpen.toSpecΓ_fromSpec V.2)).trans
        (Scheme.Hom.resLE_comp_ι _ _)
    have hW : IsOpenCover W := by
      rw [IsOpenCover, eq_top_iff]
      intro x _
      obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (X := Z) (x := φ₀ x)
        (U := ⊤) trivial
      exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩
    have hres : ∀ (i : Fin m) {A B : C.total.Opens} (h : A ≤ B),
        (ν i ∣_ A) ≫ C.total.homOfLE h =
          (projectiveLine K).homOfLE ((ν i).preimage_mono h) ≫ (ν i ∣_ B) := by
      intro i A B h
      rw [← cancel_mono B.ι]
      simp [morphismRestrict_ι]
    have hover : ∀ V V' : Z.affineOpens,
        C.total.homOfLE (inf_le_left : W V ⊓ W V' ≤ W V) ≫ g V =
          C.total.homOfLE (inf_le_right : W V ⊓ W V' ≤ W V') ≫ g V' := by
      intro V V'
      have : ∀ i : ULift.{u} (Fin m), QuasiCompact (ν i.down ∣_ (W V ⊓ W V')) :=
        fun i => inferInstance
      refine hom_ext_of_jointly_surjective (ι := ULift.{u} (Fin m))
        (fun i => ν i.down ∣_ (W V ⊓ W V')) (fun z => ?_) _ _ (fun i => ?_)
      · obtain ⟨i, y, h⟩ := hsur z.1
        have hy : y ∈ ν i ⁻¹ᵁ (W V ⊓ W V') := by
          change ν i y ∈ W V ⊓ W V'
          rw [h]
          exact z.2
        refine ⟨⟨i⟩, ⟨y, hy⟩, Subtype.ext ?_⟩
        exact (morphismRestrict_base_coe (ν i) (W V ⊓ W V') ⟨y, hy⟩).trans h
      · rw [reassoc_of% (hres i.down inf_le_left), reassoc_of% (hres i.down inf_le_right),
          hg, hg, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
    let 𝒰 := C.total.openCoverOfIsOpenCover W hW
    have hcompat' : ∀ V V' : Z.affineOpens,
        pullback.fst (W V).ι (W V').ι ≫ g V = pullback.snd (W V).ι (W V').ι ≫ g V' := by
      intro V V'
      have P := isPullback_opens_inf (W V) (W V')
      rw [← cancel_epi P.isoPullback.hom, P.isoPullback_hom_fst_assoc,
        P.isoPullback_hom_snd_assoc]
      exact hover V V'
    let φ : C.total ⟶ Z := 𝒰.glueMorphisms g hcompat'
    have hφ : ∀ V, (W V).ι ≫ φ = g V := fun V => 𝒰.ι_glueMorphisms g hcompat' V
    refine ⟨φ, fun i => ?_⟩
    have hW' : IsOpenCover (fun V => ν i ⁻¹ᵁ W V) := by
      rw [IsOpenCover, eq_top_iff]
      intro y _
      obtain ⟨V, hV⟩ := Opens.mem_iSup.mp (show ν i y ∈ iSup W by rw [hW]; trivial)
      exact Opens.mem_iSup.mpr ⟨V, hV⟩
    refine ((projectiveLine K).openCoverOfIsOpenCover _ hW').hom_ext _ _ fun V => ?_
    change (ν i ⁻¹ᵁ W V).ι ≫ ν i ≫ φ = (ν i ⁻¹ᵁ W V).ι ≫ f i
    rw [← morphismRestrict_ι_assoc]
    exact (congrArg (_ ≫ ·) (hφ V)).trans (hg V i)
  -- Part 4: the forest property.
  refine ⟨hpart1, hpart2, hpart3, fun κ _ b hb => ?_⟩
  letI : C.total.Over (Spec (.of K)) := ⟨C.toBase⟩
  have : PrestableFamily (C.total ↘ Spec (.of K)) :=
    (inferInstance : PrestableFamily C.toBase)
  let N := {x : C.total // x ∉ Sm}
  have hN : ((Sm : Set C.total)ᶜ).Finite :=
    Scheme.finite_compl_smoothLocus (K := K) C.total
      (inferInstance : PrestableFamily (C.total ↘ Spec (.of K))).atWorstNodalOfRelativeDimensionOne
  let E : Type u := { d : Fin m × Fin m × (Spec (.of K) ⟶ projectiveLine K) ×
      (Spec (.of K) ⟶ projectiveLine K) //
    ∃ (_ : d.2.2.1 ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (_ : d.2.2.2 ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (_ : d.2.2.1 ≫ ν d.1 = d.2.2.2 ≫ ν d.2.1)
      (_ : ¬ Set.range (d.2.2.1 ≫ ν d.1) ⊆ Sm)
      (_ : ¬ Set.range (d.2.2.2 ≫ ν d.2.1) ⊆ Sm), ¬ (d.1 = d.2.1 ∧ d.2.2.1 = d.2.2.2) }
  have : Finite E := by
    let T : Set (projectiveLine K) := ⋃ i : Fin m, ν i ⁻¹' (Sm : Set C.total)ᶜ
    have hT : T.Finite := Set.finite_iUnion fun i =>
      hN.preimage' fun x _ => (ν i).finite_preimage_singleton x
    have : Finite T := hT.to_subtype
    let F : E → Fin m × Fin m × T × T := fun w =>
      (w.1.1, w.1.2.1,
        ⟨w.1.2.2.1 (IsLocalRing.closedPoint K), by
          obtain ⟨_, _, _, h, _, _⟩ := w.2
          exact Set.mem_iUnion.mpr ⟨w.1.1, (hrange _ _).1 h⟩⟩,
        ⟨w.1.2.2.2 (IsLocalRing.closedPoint K), by
          obtain ⟨_, _, _, _, h, _⟩ := w.2
          exact Set.mem_iUnion.mpr ⟨w.1.2.1, (hrange _ _).1 h⟩⟩)
    refine Finite.of_injective F fun w w' h => ?_
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨hp, hp', -⟩ := w.2
    obtain ⟨hr, hr', -⟩ := w'.2
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext (hsec _ _ hp hr h3)
      (hsec _ _ hp' hr' h4))))
  let swap : E → E := fun w => ⟨(w.1.2.1, w.1.1, w.1.2.2.2, w.1.2.2.1), by
    obtain ⟨hp, hp', hn, h, h', hd⟩ := w.2
    exact ⟨hp', hp, hn.symm, h', h, fun e => hd ⟨e.1.symm, e.2.symm⟩⟩⟩
  have hK : ∀ b : E → K, (∀ w, b (swap w) = -b w) →
      ∃ a : Fin m → K, ∀ w : E, a w.1.1 - a w.1.2.1 = b w := by
    intro b hb
    have : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C.total.ringCatSheaf) 1) :=
      subsingleton_cohomology_one_of_genusZero C.toBase hCgenus
    have hbr := fun x : N => exists_two_branches_at_node C.toBase ν hν hsurj hinj hopen hbranch
      x.1 x.2 ⊤ trivial
    choose U hxU _ hUonly i₁ i₂ q₁ q₂ hq₁ hq₂ hx₁ hx₂ hne hall _ hconst using hbr
    have eν : ∀ x, q₁ x ≫ ν (i₁ x) = q₂ x ≫ ν (i₂ x) := fun x =>
      hbranch_eq (hq₁ x) (hq₂ x) ((hx₁ x).trans (hx₂ x).symm)
    let w : N → E := fun x => ⟨(i₁ x, i₂ x, q₁ x, q₂ x), hq₁ x, hq₂ x, eν x,
      (hrange _ _).2 (by rw [hx₁ x]; exact x.2), (hrange _ _).2 (by rw [hx₂ x]; exact x.2), hne x⟩
    choose U' hU' hxU' t ht using fun x : N => hconst x (b (w x))
    let V : Option N → C.total.Opens := fun a => a.elim Sm U'
    have hV : ⨆ a, V a = ⊤ := by
      rw [eq_top_iff]
      intro z _
      by_cases hz : z ∈ Sm
      · exact Opens.mem_iSup.mpr ⟨none, hz⟩
      · exact Opens.mem_iSup.mpr ⟨some ⟨z, hz⟩, hxU' ⟨z, hz⟩⟩
    let mm : ∀ (a : Option N) (i : ULift.{u} (Fin m)),
        Γ(projectiveLine K, ν i.down ⁻¹ᵁ V a) := fun a =>
      match a with
      | none => fun _ => 0
      | some x => fun i => t x i.down
    have : ∀ i : ULift.{u} (Fin m), AlgebraicGeometry.IsReduced (projectiveLine K) :=
      fun _ => inferInstance
    obtain ⟨s, hs⟩ := exists_global_sections_of_subsingleton_cohomology_one
      (ι := ULift.{u} (Fin m)) (Y := fun _ => projectiveLine K) (fun i => ν i.down)
      (fun W c c' h => eq_of_app_eq_of_jointly_surjective ν hsurj W c c' fun i => h ⟨i⟩)
      V hV mm (fun a a' => by
        by_cases haa : a = a'
        · subst haa
          exact ⟨0, fun i => by rw [map_zero]; exact (sub_self _).symm⟩
        have hle : V a ⊓ V a' ≤ Sm := by
          rintro z ⟨hz, hz'⟩
          by_contra hzs
          rcases a with _ | x
          · exact hzs hz
          rcases a' with _ | y
          · exact hzs hz'
          refine haa (congrArg some (Subtype.ext ?_))
          exact (hUonly x z (hU' x hz) hzs).symm.trans (hUonly y z (hU' y hz') hzs)
        obtain ⟨c, hc⟩ := exists_app_eq_of_le_of_isOpenImmersion ν Sm (hopen := himm) hinjSm
          hsurj (V a ⊓ V a') hle (fun i =>
            ((projectiveLine K).presheaf.map
              (homOfLE ((ν i).preimage_mono inf_le_left)).op).hom (mm a ⟨i⟩) -
            ((projectiveLine K).presheaf.map
              (homOfLE ((ν i).preimage_mono inf_le_right)).op).hom (mm a' ⟨i⟩))
        exact ⟨c, fun i => hc i.down⟩)
    have hcst := fun i : Fin m =>
      (projectiveLine.bijective_baseRingToGlobalSections K).surjective (s ⟨i⟩)
    choose cs hcs using hcst
    refine ⟨cs, fun d => ?_⟩
    have hbase : ∀ (i : Fin m) (q : Spec (.of K) ⟶ projectiveLine K)
        (hq : q ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) (A : (projectiveLine K).Opens)
        (e : ⊤ ≤ q ⁻¹ᵁ A),
        (q.appLE A ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
          (((projectiveLine K).presheaf.map (homOfLE (le_top : A ≤ ⊤)).op).hom (s ⟨i⟩)) =
        cs i := by
      intro i q hq A e
      rw [← hcs i, Scheme.Modules.baseRingToGlobalSections_apply]
      have h1 : (projectiveLine K ↘ Spec (.of K)).appTop ≫ q.appLE ⊤ ⊤ le_top = 𝟙 _ := by
        have e0 : q.appLE ⊤ ⊤ le_top = q.appTop := by
          rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
          rfl
        rw [e0, ← Scheme.Hom.comp_appTop, hq]
        simp
      have h2 : (Scheme.ΓSpecIso (.of K)).inv ≫ (projectiveLine K ↘ Spec (.of K)).appTop ≫
          (projectiveLine K).presheaf.map (homOfLE (le_top : A ≤ ⊤)).op ≫
          q.appLE A ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom = 𝟙 _ := by
        rw [Scheme.Hom.map_appLE_assoc, reassoc_of% h1, Iso.inv_hom_id]
      exact ConcreteCategory.congr_hom h2 (cs i)
    have hnode : ∀ x : N, cs (i₁ x) - cs (i₂ x) = b (w x) := by
      intro x
      obtain ⟨c, hc⟩ := hs (some x)
      have e₁ := hev (i₁ x) (q₁ x) (U' x) ((hx₁ x).symm ▸ hxU' x)
      have e₂ := hev (i₂ x) (q₂ x) (U' x) ((hx₂ x).symm ▸ hxU' x)
      have hval : ∀ (i : Fin m) (q : Spec (.of K) ⟶ projectiveLine K)
          (hq : q ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
          (e : ⊤ ≤ q ⁻¹ᵁ (ν i ⁻¹ᵁ U' x)),
          ((q ≫ ν i).appLE (U' x) ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom).hom c =
            cs i - (q.appLE (ν i ⁻¹ᵁ U' x) ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom).hom (t x i) := by
        intro i q hq e
        have h1 : ((q ≫ ν i).appLE (U' x) ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom).hom c =
            (q.appLE (ν i ⁻¹ᵁ U' x) ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
              (((ν i).app (U' x)).hom c) := by
          have e2 : (ν i).app (U' x) ≫ q.appLE (ν i ⁻¹ᵁ U' x) ⊤ e =
              (q ≫ ν i).appLE (U' x) ⊤ e := by
            rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
          rw [← e2]
          rfl
        have h2 : ((ν i).app (U' x)).hom c =
            ((projectiveLine K).presheaf.map
              (homOfLE (le_top : ν i ⁻¹ᵁ U' x ≤ ⊤)).op).hom (s ⟨i⟩) - t x i := hc ⟨i⟩
        rw [h1, h2, map_sub, hbase i q hq]
      have h1 := hval _ _ (hq₁ x) e₁
      have h2 := hval _ _ (hq₂ x) e₂
      rw [happLE (eν x) (U' x) e₁ e₂] at h1
      have h3 := h1.symm.trans h2
      rw [← ht x e₁ e₂]
      linear_combination h3
    obtain ⟨⟨i, j, p, p'⟩, hp, hp', hn, h, h', hd⟩ := d
    change cs i - cs j = _
    let x : N := ⟨ν i (p (IsLocalRing.closedPoint K)), (hrange _ _).1 h⟩
    have hj : ν j (p' (IsLocalRing.closedPoint K)) = x.1 :=
      (congrArg (fun g : Spec (.of K) ⟶ C.total => g (IsLocalRing.closedPoint K)) hn).symm
    rcases hall x i p hp rfl with ⟨hi, hpq⟩ | ⟨hi, hpq⟩ <;>
      rcases hall x j p' hp' hj with ⟨hj', hpq'⟩ | ⟨hj', hpq'⟩
    · exact (hd ⟨hi.trans hj'.symm, hpq.trans hpq'.symm⟩).elim
    · have : (⟨(i, j, p, p'), hp, hp', hn, h, h', hd⟩ : E) = w x :=
        Subtype.ext (Prod.ext hi (Prod.ext hj' (Prod.ext hpq hpq')))
      rw [this, hi, hj']
      exact hnode x
    · have : (⟨(i, j, p, p'), hp, hp', hn, h, h', hd⟩ : E) = swap (w x) :=
        Subtype.ext (Prod.ext hi (Prod.ext hj' (Prod.ext hpq hpq')))
      rw [this, hb, hi, hj', ← hnode x, neg_sub]
    · exact (hd ⟨hi.trans hj'.symm, hpq.trans hpq'.symm⟩).elim
  obtain ⟨a, ha⟩ := exists_labelling_of_surjective_over_field (V := Fin m) (W := E)
    (fun w => w.1.1) (fun w => w.1.2.1) swap (fun w => rfl) (fun w => rfl) (fun w => rfl)
    (fun w e => by
      obtain ⟨_, _, _, _, _, hd⟩ := w.2
      have e' := congrArg Subtype.val e
      exact hd ⟨(congrArg (fun d => d.1) e').symm, (congrArg (fun d => d.2.2.1) e').symm⟩)
    (k := K) hK (κ := κ)
    (fun w => b w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
      w.2.2.2.2.2.1 w.2.2.2.2.2.2)
    (fun w => by
      obtain ⟨⟨i, j, p, p'⟩, hp, hp', hn, h, h', hd⟩ := w
      exact hb j i p' p hp' hp hn.symm h' h (fun e => hd ⟨e.1.symm, e.2.symm⟩))
  exact ⟨a, fun i j p p' hp hp' hn h h' hd => ha ⟨(i, j, p, p'), hp, hp', hn, h, h', hd⟩⟩

end HodgeAtoms.Stack
