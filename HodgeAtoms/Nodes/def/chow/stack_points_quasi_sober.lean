module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-! # The point space of a separated finite type Deligne–Mumford stack over a field is quasi-sober

Every closed irreducible subset of `|X|` has a generic point (Stacks Project: the point space of a
quasi-compact and quasi-separated algebraic stack is spectral, in particular sober).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private lemma quasiSober_of_openSurjective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hN : TopologicalSpace.NoetherianSpace X) [QuasiSober X]
    {φ : X → Y} (hfcont : Continuous φ) (hfsurj : Function.Surjective φ) :
    QuasiSober Y where
  sober := by
    intro S hSirr hSclosed
    let T : Set X := φ ⁻¹' S
    have hTclosed : IsClosed T := IsClosed.preimage hfcont hSclosed
    have hTdecomp : ∃ s : Set (Set X), s.Finite ∧ (∀ t ∈ s, IsClosed t) ∧
        (∀ t ∈ s, IsIrreducible t) ∧ T = ⋃₀ s :=
      TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hTclosed
    obtain ⟨S0, hS0fin, hS0closed, hS0irr, hTeq⟩ := hTdecomp
    have h1 : φ '' T = S := by
      rw [Set.image_preimage_eq_inter_range, hfsurj.range_eq]
      simp
    have h1b : φ '' T = ⋃₀ (Set.image (fun t => φ '' t) S0) := by
      rw [hTeq, Set.image_sUnion]
    have hS_eq : S = ⋃₀ (Set.image (fun t => closure (φ '' t)) S0) := by
      apply Set.Subset.antisymm
      · intro y hy
        -- y ∈ S => y = f x for x ∈ T => x ∈ some t0 ∈ S0 => y ∈ closure (φ '' t0)
        have hy' : y ∈ φ '' T := h1.symm ▸ hy
        obtain ⟨x, hxT, rfl⟩ := hy'
        rw [hTeq] at hxT
        obtain ⟨t, htS0, hxt⟩ := Set.mem_sUnion.mp hxT
        exact Set.mem_sUnion.mpr ⟨closure (φ '' t), Set.mem_image_of_mem _ htS0, subset_closure ⟨x, hxt, rfl⟩⟩
      · intro y hy
        obtain ⟨U, hUmem, hyU⟩ := Set.mem_sUnion.mp hy
        obtain ⟨t, ht, rfl⟩ := ((Set.mem_image (fun t => closure (φ '' t)) S0 U)).mp hUmem
        have hftsub : φ '' t ⊆ S := by
          intro z hz
          obtain ⟨x, hxt, rfl⟩ := hz
          have hxT : x ∈ T := by
            have : t ⊆ T := by
              have : t ⊆ ⋃₀ S0 := Set.subset_sUnion_of_mem ht
              rw [← hTeq] at this; exact this
            exact this hxt
          exact hxT
        exact closure_minimal hftsub hSclosed hyU
    have hFamFin : (Set.image (fun t => closure (φ '' t)) S0).Finite := hS0fin.image _
    classical
    let famFinset : Finset (Set Y) := hFamFin.toFinset
    have hfam_eq : (famFinset : Set (Set Y)) = Set.image (fun t => closure (φ '' t)) S0 := by
      simp [famFinset]
    have hSsubFam : S ⊆ ⋃₀ (famFinset : Set (Set Y)) := by
      rw [hfam_eq, ← hS_eq]
    have hFamClosed : ∀ z ∈ famFinset, IsClosed z := by
      intro z hz
      have hz' : z ∈ Set.image (fun t => closure (φ '' t)) S0 := hfam_eq ▸ hz
      obtain ⟨t, _, rfl⟩ := ((Set.mem_image (fun t => closure (φ '' t)) S0 z)).mp hz'
      exact isClosed_closure
    have hex : ∃ z ∈ famFinset, S ⊆ z :=
      (isIrreducible_iff_sUnion_isClosed.mp hSirr) famFinset hFamClosed hSsubFam
    obtain ⟨Z, hZmem, hSZ⟩ := hex
    have hZmemSet : Z ∈ Set.image (fun t => closure (φ '' t)) S0 := hfam_eq ▸ hZmem
    obtain ⟨t0, ht0mem, hZe⟩ := ((Set.mem_image (fun t => closure (φ '' t)) S0 Z)).mp hZmemSet
    have hSclosed_eq : S = closure (φ '' t0) := by
      apply Set.Subset.antisymm
      · rw [hZe]; exact hSZ
      · have : φ '' t0 ⊆ S := by
          intro y hy
          obtain ⟨x, hxt0, rfl⟩ := hy
          have hxT : x ∈ T := by
            have : t0 ⊆ T := by
              have : t0 ⊆ ⋃₀ S0 := Set.subset_sUnion_of_mem ht0mem
              rw [← hTeq] at this; exact this
            exact this hxt0
          exact hxT
        exact closure_minimal this hSclosed
    have ht0irr : IsIrreducible t0 := hS0irr t0 ht0mem
    have ht0closed : IsClosed t0 := hS0closed t0 ht0mem
    obtain ⟨η, hη⟩ := QuasiSober.sober ht0irr ht0closed
    refine ⟨φ η, ?_⟩
    have hηmem : η ∈ t0 := hη.mem
    have hηclosure : closure ({η} : Set X) = t0 := hη.def
    have hfηmem : φ η ∈ S := by
      have : η ∈ T := by
        have : t0 ⊆ T := by rw [hTeq]; exact Set.subset_sUnion_of_mem ht0mem
        exact this hηmem
      exact this
    have hsub1 : closure ({φ η} : Set Y) ⊆ S := closure_minimal (Set.singleton_subset_iff.mpr hfηmem) hSclosed
    have hsub2 : S ⊆ closure ({φ η} : Set Y) := by
      rw [hSclosed_eq]
      have himg_sub : φ '' t0 ⊆ closure ({φ η} : Set Y) := by
        rw [← hηclosure]
        intro y hy
        obtain ⟨x, hx, rfl⟩ := hy
        have hcl : closure ({η} : Set X) ⊆ φ ⁻¹' closure ({φ η} : Set Y) := by
          apply closure_minimal
          · intro x hx
            rw [Set.mem_singleton_iff] at hx
            rw [hx, Set.mem_preimage]
            exact subset_closure rfl
          · exact IsClosed.preimage hfcont isClosed_closure
        exact hcl hx
      exact closure_minimal himg_sub isClosed_closure
    exact Set.Subset.antisymm hsub1 hsub2

/-- For a separated Deligne–Mumford stack `X` of finite type over a field, the point space `|X|`
is quasi-sober: every closed irreducible subset of `|X|` has a generic point. -/
@[blueprint "stack_points_quasi_sober"]
theorem stackPoints_quasiSober {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    QuasiSober (StackPoints X.X) := by
  have hFT := hX.2.2
  -- hFT : IsFiniteTypeStack X  =  IsAlgebraicStack X.X ∧ ∃ A, QuasiCompact (atlasStr) ∧ LocallyOfFiniteType (atlasStr)
  have hAlg : IsAlgebraicStack X.X := hFT.1
  obtain ⟨A, hQC, hLFT⟩ := hFT.2
  -- atlas map
  let φ : A.U → StackPoints X.X :=
    dmFiniteTypeProperStacks.pointOfScheme X.X A.U A.map
  have hAtlasA : Continuous φ ∧ IsOpenMap φ ∧ Function.Surjective φ :=
    points_atlas_and_space_agreement.2 A
  have hCont : Continuous φ := hAtlasA.1
  have hSurj : Function.Surjective φ := hAtlasA.2.2
  -- Noetherian and sober for A.U
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of K)) := inferInstance
  haveI : CompactSpace (Spec (CommRingCat.of K)) := inferInstance
  let fStr : A.U ⟶ Spec (CommRingCat.of K) :=
    X.str ((A.map.app { as := Opposite.op A.U }).toFunctor.obj (have this := { down := { as := (𝟙 A.U : A.U ⟶ A.U) } }; this))
  have hQC' : QuasiCompact fStr := hQC
  have hLFT' : LocallyOfFiniteType fStr := hLFT
  have hLocNoeth : IsLocallyNoetherian A.U :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ fStr hLFT' inferInstance
  have hCompact : CompactSpace A.U :=
    @QuasiCompact.compactSpace_of_compactSpace _ _ fStr hQC' inferInstance
  haveI : AlgebraicGeometry.IsLocallyNoetherian A.U := hLocNoeth
  haveI : CompactSpace A.U := hCompact
  haveI : AlgebraicGeometry.IsNoetherian A.U := AlgebraicGeometry.IsNoetherian.mk
  have hNoeth : TopologicalSpace.NoetherianSpace A.U :=
    AlgebraicGeometry.IsNoetherian.noetherianSpace
  have hSober : QuasiSober A.U := inferInstance
  have hQuasi : QuasiSober (StackPoints X.X) :=
    quasiSober_of_openSurjective (X := A.U) (Y := StackPoints X.X) hNoeth (φ := φ) hCont hSurj
  exact hQuasi

end HodgeAtoms.Stack
