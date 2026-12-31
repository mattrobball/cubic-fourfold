module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Basic
public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.ZeroSection

public section

open CategoryTheory Topology

universe u

namespace HodgeAtoms

/-- For a tubular neighborhood of a closed-range embedding, both the restriction
`incE` from the Thom pair of the bundle to the tube pair `(U, U ∖ 0)` and the
tube-chart map `tubMap` from the tube pair to the ambient pair `(N, N ∖ range f)`
induce bijections on native relative singular cohomology over any field `K` with
coefficients `ModuleCat.of K K`. Both follow from Tau Ceti excision for maps of
pairs with open covers: for `incE` the cover is the tube and the nonzero
vectors, and for `tubMap` it is the range of the tube chart and the complement
of the range of `f`, using that the tube agrees with `f` on the zero section. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.gysin_coefficient_compatibility.tube_excision_bijective"]
theorem tubeExcision_bijective
    {B F Namb : Type u} {E : B → Type u}
    [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)]
    [(x : B) → AddCommGroup (E x)] [(x : B) → Module ℝ (E x)]
    [TopologicalSpace Namb]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [(x : B) → TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (f : B → Namb) (U : Set (Bundle.TotalSpace F E)) (toFun : ↥U → Namb)
    (hTub : TauCeti.IsTubularNeighborhood f U toFun)
    (hfclosed : IsClosed (Set.range f))
    (K : Type u) [Field K] (n : ℕ) :
    Function.Bijective
      ⇑(TopPair.singularCohomologyMap
        (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        ((TopPair.ofSubsetMap (X := TopCat.of ↥U)
          (B := {v : ↥U | v.1.2 ≠ 0}) (B' := TauCeti.zeroSectionCompl F E)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (fun _ hv ↦ TauCeti.mem_zeroSectionCompl.2 hv) :
          TopPair.ofSubset (X := TopCat.of ↥U) {v : ↥U | v.1.2 ≠ 0} ⟶
            TauCeti.thomPair F E)) n) ∧
    Function.Bijective
      ⇑(TopPair.singularCohomologyMap
        (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        ((TopPair.ofSubsetMap (X := TopCat.of ↥U) (Y := TopCat.of Namb)
          (B := {v : ↥U | v.1.2 ≠ 0}) (B' := (Set.range f)ᶜ)
          (TopCat.ofHom ⟨toFun, hTub.isOpenEmbedding.continuous⟩)
          (by
            intro v hv hvf
            obtain ⟨x, hx⟩ := hvf
            exact (TauCeti.zeroSectionCompl_eq_compl_range (F := F) (E := E) ▸
              TauCeti.mem_zeroSectionCompl.2 hv)
              ⟨x, congrArg Subtype.val
                (hTub.isOpenEmbedding.injective
                  ((hTub.map_zeroSection x).trans hx))⟩) :
          TopPair.ofSubset (X := TopCat.of ↥U) {v : ↥U | v.1.2 ≠ 0} ⟶
            TopPair.ofSubset (X := TopCat.of Namb) (Set.range f)ᶜ)) n) := by
  constructor
  · -- `incE`: excision for the open cover by the tube and the nonzero vectors.
    have hIso : IsIso (TopPair.singularCohomologyMap
        (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        ((TopPair.ofSubsetMap (X := TopCat.of ↥U)
          (B := {v : ↥U | v.1.2 ≠ 0}) (B' := TauCeti.zeroSectionCompl F E)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (fun _ hv ↦ TauCeti.mem_zeroSectionCompl.2 hv) :
          TopPair.ofSubset (X := TopCat.of ↥U) {v : ↥U | v.1.2 ≠ 0} ⟶
            TauCeti.thomPair F E)) n) := by
      refine TopPair.isIso_singularCohomologyMap_of_open_cover
        (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) _ ?_ ?_
        (fun b : Bool ↦ bif b then U else TauCeti.zeroSectionCompl F E) ?_ ?_ ?_ n
      · have hfun : ⇑(TopPair.Hom.fst
              ((TopPair.ofSubsetMap (X := TopCat.of ↥U)
                (B := {v : ↥U | v.1.2 ≠ 0}) (B' := TauCeti.zeroSectionCompl F E)
                (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
                (fun _ hv ↦ TauCeti.mem_zeroSectionCompl.2 hv) :
                TopPair.ofSubset (X := TopCat.of ↥U) {v : ↥U | v.1.2 ≠ 0} ⟶
                  TauCeti.thomPair F E))) = Subtype.val := by
          funext x
          rw [TopPair.ofSubsetMap_fst_apply
            (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
            (fun _ hv ↦ TauCeti.mem_zeroSectionCompl.2 hv) x]
          simp
          exact rfl
        exact hfun.symm ▸ IsEmbedding.subtypeVal
      · intro x hx
        rw [TopPair.range_ofSubset_map] at hx ⊢
        rw [TopPair.ofSubsetMap_fst_apply
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (fun _ hv ↦ TauCeti.mem_zeroSectionCompl.2 hv) x] at hx
        exact TauCeti.mem_zeroSectionCompl.1 hx
      · intro b
        cases b
        · exact TauCeti.isOpen_zeroSectionCompl F E
        · exact hTub.isOpen
      · apply Set.eq_univ_of_forall
        intro w
        by_cases hwU : w ∈ U
        · exact Set.mem_iUnion_of_mem true hwU
        · have hw0 : w ∈ TauCeti.zeroSectionCompl F E := by
            refine TauCeti.mem_zeroSectionCompl.2 ?_
            intro hwz
            apply hwU
            obtain ⟨b, v⟩ := w
            change v = 0 at hwz
            subst hwz
            exact hTub.zero_mem b
          exact Set.mem_iUnion_of_mem false hw0
      · intro b
        cases b
        · left
          rw [TopPair.range_ofSubset_map]
          exact fun _ hy ↦ hy
        · right
          intro y hy
          obtain ⟨x, hx⟩ : ∃ x : ↥U, (x : Bundle.TotalSpace F E) = y :=
            ⟨⟨y, hy⟩, rfl⟩
          exact ⟨x, by
            rw [TopPair.ofSubsetMap_fst_apply
              (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
              (fun _ hv ↦ TauCeti.mem_zeroSectionCompl.2 hv) x]
            exact hx⟩
    exact ConcreteCategory.bijective_of_isIso _
  · -- `tubMap`: excision for the open cover by the tube range and the complement
    -- of the closed range of `f`.
    have hIso : IsIso (TopPair.singularCohomologyMap
        (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        ((TopPair.ofSubsetMap (X := TopCat.of ↥U) (Y := TopCat.of Namb)
          (B := {v : ↥U | v.1.2 ≠ 0}) (B' := (Set.range f)ᶜ)
          (TopCat.ofHom ⟨toFun, hTub.isOpenEmbedding.continuous⟩)
          (by
            intro v hv hvf
            obtain ⟨x, hx⟩ := hvf
            exact (TauCeti.zeroSectionCompl_eq_compl_range (F := F) (E := E) ▸
              TauCeti.mem_zeroSectionCompl.2 hv)
              ⟨x, congrArg Subtype.val
                (hTub.isOpenEmbedding.injective
                  ((hTub.map_zeroSection x).trans hx))⟩) :
          TopPair.ofSubset (X := TopCat.of ↥U) {v : ↥U | v.1.2 ≠ 0} ⟶
            TopPair.ofSubset (X := TopCat.of Namb) (Set.range f)ᶜ)) n) := by
      refine TopPair.isIso_singularCohomologyMap_of_open_cover
        (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) _ ?_ ?_
        (fun b : Bool ↦ bif b then Set.range toFun else (Set.range f)ᶜ) ?_ ?_ ?_ n
      · have hfun : ⇑(TopPair.Hom.fst
              ((TopPair.ofSubsetMap (X := TopCat.of ↥U) (Y := TopCat.of Namb)
                (B := {v : ↥U | v.1.2 ≠ 0}) (B' := (Set.range f)ᶜ)
                (TopCat.ofHom ⟨toFun, hTub.isOpenEmbedding.continuous⟩)
                (by
                  intro v hv hvf
                  obtain ⟨x, hx⟩ := hvf
                  exact (TauCeti.zeroSectionCompl_eq_compl_range (F := F) (E := E) ▸
                    TauCeti.mem_zeroSectionCompl.2 hv)
                    ⟨x, congrArg Subtype.val
                      (hTub.isOpenEmbedding.injective
                        ((hTub.map_zeroSection x).trans hx))⟩) :
                TopPair.ofSubset (X := TopCat.of ↥U) {v : ↥U | v.1.2 ≠ 0} ⟶
                  TopPair.ofSubset (X := TopCat.of Namb) (Set.range f)ᶜ))) =
            toFun := by
          funext x
          rw [TopPair.ofSubsetMap_fst_apply
            (TopCat.ofHom ⟨toFun, hTub.isOpenEmbedding.continuous⟩)
            (by
              intro v hv hvf
              obtain ⟨x, hx⟩ := hvf
              exact (TauCeti.zeroSectionCompl_eq_compl_range (F := F) (E := E) ▸
                TauCeti.mem_zeroSectionCompl.2 hv)
                ⟨x, congrArg Subtype.val
                  (hTub.isOpenEmbedding.injective
                    ((hTub.map_zeroSection x).trans hx))⟩) x]
          simp
          exact rfl
        exact hfun.symm ▸ hTub.isOpenEmbedding.isEmbedding
      · intro v hv
        rw [TopPair.range_ofSubset_map] at hv ⊢
        rw [TopPair.ofSubsetMap_fst_apply
          (TopCat.ofHom ⟨toFun, hTub.isOpenEmbedding.continuous⟩)
          (by
            intro v hv hvf
            obtain ⟨x, hx⟩ := hvf
            exact (TauCeti.zeroSectionCompl_eq_compl_range (F := F) (E := E) ▸
              TauCeti.mem_zeroSectionCompl.2 hv)
              ⟨x, congrArg Subtype.val
                (hTub.isOpenEmbedding.injective
                  ((hTub.map_zeroSection x).trans hx))⟩) v] at hv
        have hv2 : toFun v ∈ (Set.range f)ᶜ := hv
        obtain ⟨⟨b, w⟩, hvU⟩ := v
        show w ≠ 0
        intro hw
        subst hw
        apply hv2
        have hfx : toFun ⟨⟨b, 0⟩, hvU⟩ = f b := hTub.map_zeroSection b
        rw [hfx]
        exact ⟨b, rfl⟩
      · intro b
        cases b
        · exact hfclosed.isOpen_compl
        · exact hTub.isOpenEmbedding.isOpen_range
      · apply Set.eq_univ_of_forall
        intro y
        by_cases hy : y ∈ Set.range f
        · obtain ⟨b, rfl⟩ := hy
          apply Set.mem_iUnion_of_mem true
          exact ⟨⟨Bundle.zeroSection F E b, hTub.zero_mem b⟩, hTub.map_zeroSection b⟩
        · exact Set.mem_iUnion_of_mem false hy
      · intro b
        cases b
        · left
          rw [TopPair.range_ofSubset_map]
          exact fun _ hy ↦ hy
        · right
          intro y hy
          obtain ⟨x, hx⟩ := hy
          exact ⟨x, by
            rw [TopPair.ofSubsetMap_fst_apply
              (TopCat.ofHom ⟨toFun, hTub.isOpenEmbedding.continuous⟩)
              (by
                intro v hv hvf
                obtain ⟨x, hx⟩ := hvf
                exact (TauCeti.zeroSectionCompl_eq_compl_range (F := F) (E := E) ▸
                  TauCeti.mem_zeroSectionCompl.2 hv)
                  ⟨x, congrArg Subtype.val
                    (hTub.isOpenEmbedding.injective
                      ((hTub.map_zeroSection x).trans hx))⟩) x]
            exact hx⟩
    exact ConcreteCategory.bijective_of_isIso _

end HodgeAtoms
