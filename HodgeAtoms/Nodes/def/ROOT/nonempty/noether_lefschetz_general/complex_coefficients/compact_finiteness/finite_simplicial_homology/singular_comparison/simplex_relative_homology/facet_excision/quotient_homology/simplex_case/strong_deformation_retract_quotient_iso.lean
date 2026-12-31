module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

public section

open CategoryTheory

namespace HodgeAtoms

/-- Relative acyclicity of the retracting neighborhood and its image in the
quotient. The first assertion follows directly from relative homotopy invariance;
the second requires descending the deformation through the quotient. No
nonemptiness of S is assumed; compactness of the interval supplies continuity
of the descended homotopy. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_homology.singular_comparison.simplex_relative_homology.facet_excision.quotient_homology.simplex_case.strong_deformation_retract_quotient_iso.good_pair_neighborhood_relative_acyclicity"]
theorem goodPairNeighborhoodRelativeAcyclicity
    {T : Type} [TopologicalSpace T] (S U : Set T)
    (hU : IsOpen U) (hSU : S ⊆ U)
    (F : C(U × unitInterval, U))
    (hstart : ∀ x : U, F (x, 0) = x)
    (hend : ∀ x : U, (F (x, 1)).val ∈ S)
    (hfixed : ∀ a : U, a.val ∈ S → ∀ s : unitInterval, F (a, s) = a)
    (n : ℕ) :
    let q := Quot.mk (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))
    Limits.IsZero ((TopPair.ofInclusion (X := TopCat.of T) hSU).singularHomology
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n) ∧
    Limits.IsZero ((TopPair.ofInclusion
      (X := TopCat.of (Quot (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))))
      (Set.image_mono hSU : q '' S ⊆ q '' U)).singularHomology
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n) := by
  intro q
  constructor
  · let ρ : C(U, U) := ⟨fun x => F (x, 1),
      F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let H : (ContinuousMap.id U).Homotopy ρ :=
      { toFun := fun p => F (p.2, p.1)
        continuous_toFun := F.continuous.comp (continuous_snd.prodMk continuous_fst)
        map_zero_left := hstart
        map_one_left := fun _ => rfl }
    have hH := TopPair.ofInclusionHomotopy (X := TopCat.of T)
      (Y := TopCat.of T) (hst := hSU) (hst' := hSU) H (fun t x hx => by
        change (F (x, t)).val ∈ S
        rw [hfixed x hx t]
        exact hx)
    rw [TopPair.ofInclusionMap_id] at hH
    let g : (TopPair.ofInclusion (X := TopCat.of T) hSU).fst ⟶
        (TopPair.ofInclusion (X := TopCat.of T) hSU).snd :=
      TopCat.ofHom ⟨fun x => ⟨(F (x, 1)).val, hend x⟩,
        (continuous_subtype_val.comp ρ.continuous).subtype_mk _⟩
    exact TopPair.isZero_singularHomology_of_homotopy hH g
      (TopCat.ext fun x => by
        exact (TopPair.ofInclusionMap_fst_apply (X := TopCat.of T) (Y := TopCat.of T) (hst := hSU) (hst' := hSU) ρ _ x).symm) (ModuleCat.of ℚ (ULift.{0} ℚ)) n
  · classical
    let Q := Quot (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))
    have hequiv : Equivalence (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S)) := by
      refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
      · rintro x y (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro x y z (rfl | hxy) hyz
        · exact hyz
        · rcases hyz with rfl | hyz
          · exact Or.inr hxy
          · exact Or.inr ⟨hxy.1, hyz.2⟩
    have heq {x y : T} : q x = q y ↔ x = y ∨ (x ∈ S ∧ y ∈ S) :=
      ⟨fun h => hequiv.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h =>
        Quot.sound (r := fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S)) h⟩
    have hpre (V : Set T) (hSV : S ⊆ V) : q ⁻¹' (q '' V) = V := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        rcases heq.mp hyx with rfl | ⟨_, hxS⟩
        · exact hy
        · exact hSV hxS
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
    have hopen : IsOpen (q '' U) := hq.isOpen_preimage.mp (by
      rw [hpre U hSU]
      exact hU)
    let qu : U → q '' U := fun x => ⟨q x.val, x.val, x.property, rfl⟩
    have hqu : Topology.IsQuotientMap qu := by
      let e : U ≃ₜ q ⁻¹' (q '' U) := Homeomorph.setCongr (hpre U hSU).symm
      exact (hq.restrictPreimage_isOpen hopen).comp e.isQuotientMap
    let rep : q '' U → U := Function.surjInv hqu.surjective
    have hrep (z : q '' U) : qu (rep z) = z := Function.surjInv_eq hqu.surjective z
    have hdesc (t : unitInterval) (x y : U) (hxy : qu x = qu y) :
        qu (F (x, t)) = qu (F (y, t)) := by
      have hv : q x.val = q y.val := congrArg Subtype.val hxy
      rcases heq.mp hv with he | ⟨hxS, hyS⟩
      · have he' : x = y := Subtype.ext he
        rw [he']
      · rw [hfixed x hxS t, hfixed y hyS t]
        exact hxy
    let G : unitInterval × (q '' U) → q '' U := fun p => qu (F (rep p.2, p.1))
    have hGqu (t : unitInterval) (x : U) : G (t, qu x) = qu (F (x, t)) :=
      hdesc t (rep (qu x)) x (hrep (qu x))
    have hGc : Continuous G := hqu.continuous_lift_prod_right (by
      have he : (fun p : unitInterval × U => G (p.1, qu p.2)) =
          (fun p : unitInterval × U => qu (F (p.2, p.1))) :=
        funext fun p => hGqu p.1 p.2
      rw [he]
      exact hqu.continuous.comp (F.continuous.comp
        (continuous_snd.prodMk continuous_fst)))
    have hGstart (z : q '' U) : G (0, z) = z := by
      change qu (F (rep z, 0)) = z
      rw [hstart]
      exact hrep z
    have hGend (z : q '' U) : (G (1, z)).val ∈ q '' S :=
      ⟨(F (rep z, 1)).val, hend (rep z), rfl⟩
    have hGfixed (z : q '' U) (hz : z.val ∈ q '' S) (t : unitInterval) :
        G (t, z) = z := by
      have hrS : (rep z).val ∈ S := by
        rw [← hpre S (Set.Subset.refl S)]
        change q (rep z).val ∈ q '' S
        have hr : q (rep z).val = z.val := congrArg Subtype.val (hrep z)
        rw [hr]
        exact hz
      change qu (F (rep z, t)) = z
      rw [hfixed (rep z) hrS t]
      exact hrep z
    let ρ : C(q '' U, q '' U) := ⟨fun z => G (1, z),
      hGc.comp (continuous_const.prodMk continuous_id)⟩
    let H : (ContinuousMap.id (q '' U)).Homotopy ρ :=
      { toFun := G
        continuous_toFun := hGc
        map_zero_left := hGstart
        map_one_left := fun _ => rfl }
    have hH := TopPair.ofInclusionHomotopy (X := TopCat.of Q) (Y := TopCat.of Q)
      (hst := Set.image_mono hSU) (hst' := Set.image_mono hSU) H
      (fun t z hz => by
        change (G (t, z)).val ∈ q '' S
        rw [hGfixed z hz t]
        exact hz)
    rw [TopPair.ofInclusionMap_id] at hH
    let g : (TopPair.ofInclusion (X := TopCat.of Q)
        (Set.image_mono hSU : q '' S ⊆ q '' U)).fst ⟶
        (TopPair.ofInclusion (X := TopCat.of Q)
        (Set.image_mono hSU : q '' S ⊆ q '' U)).snd :=
      TopCat.ofHom ⟨fun z => ⟨(G (1, z)).val, hGend z⟩,
        (continuous_subtype_val.comp ρ.continuous).subtype_mk _⟩
    exact TopPair.isZero_singularHomology_of_homotopy hH g
      (TopCat.ext fun z => by
        exact (TopPair.ofInclusionMap_fst_apply (X := TopCat.of Q) (Y := TopCat.of Q)
          (hst := Set.image_mono hSU) (hst' := Set.image_mono hSU) ρ _ z).symm)
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n

/-- Excision comparison after thickening S to U: the natural quotient map
induces an isomorphism on the relative homology of (T,U) and (T/S,q(U)).
This uses only closedness of S and the open neighborhood condition, and does
not assume any deformation or any comparison for (T,S). -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_homology.singular_comparison.simplex_relative_homology.facet_excision.quotient_homology.simplex_case.strong_deformation_retract_quotient_iso.quotient_pair_excision_comparison"]
theorem quotientPairExcisionComparison
    {T : Type} [TopologicalSpace T] (S U : Set T)
    (hSclosed : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (B := U)
        (B' := (Quot.mk (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))) '' U)
        (TopCat.ofHom ⟨Quot.mk (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S)),
          continuous_quot_mk⟩ :
          TopCat.of T ⟶ TopCat.of (Quot (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))))
        (fun x hx => ⟨x, hx, rfl⟩))
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n) := by
  let q : T → Quot (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S)) :=
    Quot.mk (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))
  let Q := Quot (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))
  let R := ModuleCat.of ℚ (ULift.{0} ℚ)
  have hequiv : Equivalence (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S)) := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro x y z (rfl | hxy) hyz
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact Or.inr ⟨hxy.1, hyz.2⟩
  have heq {x y : T} : q x = q y ↔ x = y ∨ (x ∈ S ∧ y ∈ S) :=
    ⟨fun h => hequiv.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h =>
      Quot.sound (r := fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S)) h⟩
  have hpre (V : Set T) (hV : S ⊆ V ∨ V ⊆ Sᶜ) : q ⁻¹' (q '' V) = V := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases heq.mp hyx with rfl | ⟨hyS, hxS⟩
      · exact hy
      · rcases hV with hin | hout
        · exact hin hxS
        · exact False.elim ((hout hy) hyS)
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
  have hqU : IsOpen (q '' U) := hq.isOpen_preimage.mp (by
    rw [hpre U (Or.inl hSU)]
    exact hU)
  have hqS : IsClosed (q '' S) := hq.isClosed_preimage.mp (by
    rw [hpre S (Or.inl (Set.Subset.refl S))]
    exact hSclosed)
  let qc : ↥(Sᶜ) → Q := fun x => q x.val
  have hqc : Topology.IsOpenEmbedding qc := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_quot_mk.comp continuous_subtype_val) ?_ ?_
    · intro x y hxy
      apply Subtype.ext
      rcases heq.mp hxy with h | h
      · exact h
      · exact False.elim (x.property h.1)
    · intro V hV
      have hopen : IsOpen (Subtype.val '' V : Set T) :=
        hSclosed.isOpen_compl.isOpenMap_subtype_val V hV
      have hin : (Subtype.val '' V : Set T) ⊆ Sᶜ := by
        rintro _ ⟨x, _, rfl⟩
        exact x.property
      have himage : IsOpen (q '' (Subtype.val '' V)) := hq.isOpen_preimage.mp (by
        rw [hpre _ (Or.inr hin)]
        exact hopen)
      exact (show q '' (Subtype.val '' V) = qc '' V from
        (Set.image_comp q Subtype.val V).symm) ▸ himage
  let qmap : TopCat.of T ⟶ TopCat.of Q := TopCat.ofHom ⟨q, continuous_quot_mk⟩
  let f := TopPair.ofSubsetMap (B := U) (B' := q '' U) qmap
    (fun x hx => ⟨x, hx, rfl⟩)
  let e := TopPair.excisionMap (X := TopCat.of T) Sᶜ U
  let g := e ≫ f
  have hg (x : ↥(Sᶜ)) : TopPair.Hom.fst g x = qc x := by
    dsimp only [g, e, f]
    erw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    erw [TopPair.ofSubsetMap_fst_apply, TopPair.excisionMap_fst_apply]
    rfl
  have hgemb : Topology.IsEmbedding (TopPair.Hom.fst g) := by
    have he : (fun x => TopPair.Hom.fst g x) = qc := funext hg
    exact (congrArg (fun a : ↥(Sᶜ) → Q => Topology.IsEmbedding a) he).mpr hqc.isEmbedding
  have hfull : ∀ x, TopPair.Hom.fst g x ∈ Set.range
      (TopPair.ofSubset (X := TopCat.of Q) (q '' U)).map →
      x ∈ Set.range (TopPair.interPair (X := TopCat.of T) Sᶜ U).map := by
    intro x hx
    erw [TopPair.range_ofSubset_map, hg] at hx
    have hxin : x.val ∈ U := by
      have : x.val ∈ q ⁻¹' (q '' U) := hx
      rwa [hpre U (Or.inl hSU)] at this
    exact ⟨⟨x, hxin⟩, rfl⟩
  have hcover : ⋃ b : Bool, (if b then q '' U else (q '' S)ᶜ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z ∈ q '' S
    · exact Set.mem_iUnion.mpr ⟨true, Set.image_mono hSU hz⟩
    · exact Set.mem_iUnion.mpr ⟨false, hz⟩
  have hpieces : ∀ b : Bool, (if b then q '' U else (q '' S)ᶜ) ⊆
      Set.range (TopPair.ofSubset (X := TopCat.of Q) (q '' U)).map ∨
      (if b then q '' U else (q '' S)ᶜ) ⊆ Set.range (TopPair.Hom.fst g) := by
    intro b
    cases b
    · right
      intro z hz
      obtain ⟨x, rfl⟩ := Quot.exists_rep z
      have hx : x ∈ Sᶜ := fun hx => hz ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, hg _⟩
    · left
      intro z hz
      exact ⟨⟨z, hz⟩, rfl⟩
  have hgi : IsIso (TopPair.singularHomologyMap g R n) :=
    TopPair.isIso_singularHomologyMap_of_open_cover R g hgemb hfull
      (fun b : Bool => if b then q '' U else (q '' S)ᶜ)
      (fun b => by cases b; exacts [hqS.isOpen_compl, hqU]) hcover hpieces n
  have hei : IsIso (TopPair.singularHomologyMap e R n) :=
    TopPair.isIso_singularHomologyMap_excisionMap_compl (X := TopCat.of T) R U S
      (by rw [hSclosed.closure_eq, hU.interior_eq]; exact hSU) n
  have : IsIso (TopPair.singularHomologyMap e R n ≫ TopPair.singularHomologyMap f R n) := by
    rw [← TopPair.singularHomologyMap_comp]
    exact hgi
  exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap e R n)
    (TopPair.singularHomologyMap f R n)


/--
For a closed subspace S, an open neighborhood U with a strong deformation
retraction onto S makes (T,S) a good pair. The quotient comparison is the
standard good-pair argument: use relative homotopy invariance for the
neighborhood retraction, excise the neighborhood complement, and compare the
resulting relative chain maps with the quotient pair. The relative chains and homology are Tau Ceti's `TopPair.singularChainComplex`
and `TopPair.singularHomology`. Excision and homotopy invariance are provided by
`TopPair.isIso_singularHomologyMap_excisionMap` and
`TopPair.Homotopy.congr_singularHomologyMap`; the tagged neighborhood acyclicity and excision lemmas below prove the two comparison steps.
-/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_homology.singular_comparison.simplex_relative_homology.facet_excision.quotient_homology.simplex_case.strong_deformation_retract_quotient_iso"]
theorem relativeSingularQuotientIsoOfStrongDeformationRetract
    {T : Type} [TopologicalSpace T] (S U : Set T)
    (hSclosed : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U)
    (F : C(U × unitInterval, U))
    (hstart : ∀ x : U, F (x, 0) = x)
    (hend : ∀ x : U, (F (x, 1)).val ∈ S)
    (hfixed : ∀ a : U, a.val ∈ S → ∀ s : unitInterval, F (a, s) = a)
    (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (B := S)
        (B' := (Quot.mk (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))) '' S)
        (TopCat.ofHom ⟨Quot.mk (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S)),
          continuous_quot_mk⟩ :
          TopCat.of T ⟶ TopCat.of (Quot (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))))
        (fun x hx => ⟨x, hx, rfl⟩))
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n) := by
  let q : T → Quot (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S)) :=
    Quot.mk (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))
  let Q := Quot (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S))
  let R := ModuleCat.of ℚ (ULift.{0} ℚ)
  have thickening {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
      (hzero : ∀ k : ℕ, Limits.IsZero
        ((TopPair.ofInclusion (X := TopCat.of X) hAB).singularHomology R k)) :
      IsIso (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B := A) (B' := B) (𝟙 (TopCat.of X)) hAB) R n) := by
    let tr := TauCeti.TopTriple.of
      (TopCat.ofHom (ContinuousMap.inclusion hAB))
      (TopCat.ofHom (ContinuousMap.subtypeVal B))
      (Topology.IsEmbedding.inclusion hAB) Topology.IsEmbedding.subtypeVal
    have hm : Mono (TopPair.singularHomologyMap
        (TauCeti.TopTriple.totalToOuter.app tr) R n) :=
      (tr.singularHomology_exact_total R n).mono_g ((hzero n).eq_of_src _ _)
    have he : Epi (TopPair.singularHomologyMap
        (TauCeti.TopTriple.totalToOuter.app tr) R n) := by
      cases n with
      | zero => infer_instance
      | succ k =>
        exact (tr.singularHomology_exact_outer R (k + 1) k).epi_f
          ((hzero k).eq_of_tgt _ _)
    have hmap : TauCeti.TopTriple.totalToOuter.app tr =
        TopPair.ofSubsetMap (B := A) (B' := B) (𝟙 (TopCat.of X)) hAB :=
      TopPair.hom_ext_of_fst _ (by
        apply TopCat.ext
        intro x
        rw [TauCeti.TopTriple.totalToOuter_app_fst]
        exact (TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of X)) hAB x).symm)
    rw [← hmap]
    exact isIso_of_mono_of_epi (TopPair.singularHomologyMap
      (TauCeti.TopTriple.totalToOuter.app tr) R n)
  have hacyc := goodPairNeighborhoodRelativeAcyclicity S U hU hSU
    F hstart hend hfixed
  have h₁ := thickening hSU (fun k => (hacyc k).1)
  have h₂ := thickening (Set.image_mono hSU : q '' S ⊆ q '' U)
    (fun k => (hacyc k).2)
  have h₃ := quotientPairExcisionComparison S U hSclosed hU hSU n
  let qmap : TopCat.of T ⟶ TopCat.of Q := TopCat.ofHom ⟨q, continuous_quot_mk⟩
  let f := TopPair.ofSubsetMap (B := S) (B' := q '' S) qmap
    (fun x hx => ⟨x, hx, rfl⟩)
  let fU := TopPair.ofSubsetMap (B := U) (B' := q '' U) qmap
    (fun x hx => ⟨x, hx, rfl⟩)
  let i := TopPair.ofSubsetMap (B := S) (B' := U) (𝟙 (TopCat.of T)) hSU
  let j := TopPair.ofSubsetMap (B := q '' S) (B' := q '' U) (𝟙 (TopCat.of Q))
    (Set.image_mono hSU)
  have hsquare : f ≫ j = i ≫ fU :=
    TopPair.hom_ext_of_fst _ (by
      simp only [f, j, i, fU, TopPair.Hom.fst_comp]
      erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
        TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      exact (Category.comp_id qmap).trans (Category.id_comp qmap).symm)
  have : IsIso (TopPair.singularHomologyMap i R n) := h₁
  have : IsIso (TopPair.singularHomologyMap j R n) := h₂
  have : IsIso (TopPair.singularHomologyMap fU R n) := h₃
  have : IsIso (TopPair.singularHomologyMap f R n ≫
      TopPair.singularHomologyMap j R n) := by
    rw [← TopPair.singularHomologyMap_comp, hsquare, TopPair.singularHomologyMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right (TopPair.singularHomologyMap f R n)
    (TopPair.singularHomologyMap j R n)

end HodgeAtoms
