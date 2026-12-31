module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The point-space dimension of an integral closed substack agrees with its atlas dimension. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension"]
theorem integralClosedSubstack_points_dimension {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S]
    [IsLocallyNoetherian S] (X : StackOver S) (W : IntegralClosedSubstack X) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) = W.dimension := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  obtain ⟨U, p, het, hsurj⟩ := W.etaleAtlas_exists
  have hdimU : topologicalKrullDim U = W.dimension := W.dimension_eq_atlas U p het hsurj
  have hSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨het.1, het.2.1, fun T t => ?_⟩
    obtain ⟨R, hP⟩ := het.2.2 T t
    obtain ⟨π, hE⟩ := hP
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hE
    exact ⟨R, π, inferInstance⟩
  let A : SmoothAtlas W.W.toStack.toSchPseudofunctor :=
    { U := U, map := p, isSmooth := hSmooth, isSurjective := hsurj }
  let f : U → dmFiniteTypeProperStacks.points W.W.toStack :=
    fun s => dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U p s
  have hsurjF : Function.Surjective f := (points_atlas_and_space_agreement.2 A).2.2
  let Z : StackOver S := W.W.toStackOver X
  haveI : QuasiSeparatedSpace S := inferInstance
  have hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z :=
    ⟨closedSubstack_is_delignemumford X W, closedSubstack_is_separated X W,
      closedSubstack_is_finite_type X W⟩
  have hQS : QuasiSober (dmFiniteTypeProperStacks.points W.W.toStack) := by
    rcases hZ.2.2 with ⟨hAlg, A, hQC, hLFT⟩
    let φ : A.U → dmFiniteTypeProperStacks.points W.W.toStack :=
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A.U A.map
    have hAtlasA : Continuous φ ∧ IsOpenMap φ ∧ Function.Surjective φ :=
      (points_atlas_and_space_agreement.2 A)
    let fStr : A.U ⟶ S :=
      Z.str ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
    have hQC' : QuasiCompact fStr := hQC
    have hLFT' : LocallyOfFiniteType fStr := hLFT
    have hAcompact : CompactSpace A.U := by
      have hfcompact : IsCompact (fStr ⁻¹' (Set.univ : Set S)) := by
        exact hQC'.isCompact_preimage Set.univ isOpen_univ isCompact_univ
      simpa [← isCompact_univ_iff] using hfcompact
    letI : IsLocallyNoetherian S := inferInstance
    letI : LocallyOfFiniteType fStr := hLFT'
    have hAlocal : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian fStr
    letI : CompactSpace A.U := hAcompact
    letI : IsLocallyNoetherian A.U := hAlocal
    letI : IsNoetherian A.U := ⟨⟩
    have hNoethA : TopologicalSpace.NoetherianSpace A.U :=
      AlgebraicGeometry.IsNoetherian.noetherianSpace
    letI : QuasiSober A.U := inferInstance
    have hquasiSoberOfOpenSurjective (hNoethA : TopologicalSpace.NoetherianSpace A.U) :
        QuasiSober (dmFiniteTypeProperStacks.points W.W.toStack) := by
      refine { sober := ?_ }
      intro T hTirr hTclosed
      let P : Set A.U := φ ⁻¹' T
      have hPclosed : IsClosed P := IsClosed.preimage hAtlasA.1 hTclosed
      have hPdecomp : ∃ s : Set (Set A.U), s.Finite ∧ (∀ t ∈ s, IsClosed t) ∧
          (∀ t ∈ s, IsIrreducible t) ∧ P = ⋃₀ s :=
        TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hPclosed
      obtain ⟨P0, hP0fin, hP0closed, hP0irr, hPeq⟩ := hPdecomp
      have h1 : φ '' P = T := by
        rw [Set.image_preimage_eq_inter_range, hAtlasA.2.2.range_eq]
        simp
      have hTeq : T = ⋃₀ (Set.image (fun t => closure (φ '' t)) P0) := by
        apply Set.Subset.antisymm
        · intro y hy
          have hy' : y ∈ φ '' P := h1.symm ▸ hy
          obtain ⟨x, hxP, rfl⟩ := hy'
          rw [hPeq] at hxP
          obtain ⟨t, htP0, hxt⟩ := Set.mem_sUnion.mp hxP
          exact Set.mem_sUnion.mpr
            ⟨closure (φ '' t), Set.mem_image_of_mem _ htP0, subset_closure ⟨x, hxt, rfl⟩⟩
        · intro y hy
          obtain ⟨V, hVmem, hyV⟩ := Set.mem_sUnion.mp hy
          obtain ⟨t, ht, rfl⟩ := ((Set.mem_image (fun t => closure (φ '' t)) P0 V)).mp hVmem
          have hgtSub : φ '' t ⊆ T := by
            intro z hz
            obtain ⟨x, hxt, rfl⟩ := hz
            have hxP : x ∈ P := by
              have htSub : t ⊆ P := by
                have htUnion : t ⊆ ⋃₀ P0 := Set.subset_sUnion_of_mem ht
                rw [← hPeq] at htUnion
                exact htUnion
              exact htSub hxt
            exact hxP
          exact closure_minimal hgtSub hTclosed hyV
      have hFamFin : (Set.image (fun t => closure (φ '' t)) P0).Finite := hP0fin.image _
      classical
      let famFinset : Finset (Set (dmFiniteTypeProperStacks.points W.W.toStack)) := hFamFin.toFinset
      have hfamEq : (famFinset : Set (Set (dmFiniteTypeProperStacks.points W.W.toStack))) =
          Set.image (fun t => closure (φ '' t)) P0 := by
        simp [famFinset]
      have hTsubFam : T ⊆ ⋃₀ (famFinset : Set (Set (dmFiniteTypeProperStacks.points W.W.toStack))) := by
        rw [hfamEq, ← hTeq]
      have hFamClosed : ∀ V ∈ famFinset, IsClosed V := by
        intro V hV
        have hV' : V ∈ Set.image (fun t => closure (φ '' t)) P0 := hfamEq ▸ hV
        obtain ⟨t, _, rfl⟩ := ((Set.mem_image (fun t => closure (φ '' t)) P0 V)).mp hV'
        exact isClosed_closure
      have hex : ∃ V ∈ famFinset, T ⊆ V :=
        (isIrreducible_iff_sUnion_isClosed.mp hTirr) famFinset hFamClosed hTsubFam
      obtain ⟨V, hVmem, hTV⟩ := hex
      have hVmem' : V ∈ Set.image (fun t => closure (φ '' t)) P0 := hfamEq ▸ hVmem
      obtain ⟨t0, ht0mem, hVe⟩ :=
        ((Set.mem_image (fun t => closure (φ '' t)) P0 V)).mp hVmem'
      have hTclosure : T = closure (φ '' t0) := by
        apply Set.Subset.antisymm
        · rw [hVe]
          exact hTV
        · have hgtSub : φ '' t0 ⊆ T := by
            intro y hy
            obtain ⟨x, hxt0, rfl⟩ := hy
            have hxP : x ∈ P := by
              have ht0Sub : t0 ⊆ P := by
                have ht0Union : t0 ⊆ ⋃₀ P0 := Set.subset_sUnion_of_mem ht0mem
                rw [← hPeq] at ht0Union
                exact ht0Union
              exact ht0Sub hxt0
            exact hxP
          exact closure_minimal hgtSub hTclosed
      have ht0irr : IsIrreducible t0 := hP0irr t0 ht0mem
      have ht0closed : IsClosed t0 := hP0closed t0 ht0mem
      obtain ⟨η, hη⟩ := QuasiSober.sober ht0irr ht0closed
      refine ⟨φ η, ?_⟩
      have hηmem : η ∈ t0 := hη.mem
      have hηclosure : closure ({η} : Set A.U) = t0 := hη.def
      have hφηmem : φ η ∈ T := by
        have hηP : η ∈ P := by
          have ht0Sub : t0 ⊆ P := by
            rw [hPeq]
            exact Set.subset_sUnion_of_mem ht0mem
          exact ht0Sub hηmem
        exact hηP
      have hsub1 : closure ({φ η} : Set (dmFiniteTypeProperStacks.points W.W.toStack)) ⊆ T :=
        closure_minimal (Set.singleton_subset_iff.mpr hφηmem) hTclosed
      have hsub2 : T ⊆ closure ({φ η} : Set (dmFiniteTypeProperStacks.points W.W.toStack)) := by
        rw [hTclosure]
        have himgSub : φ '' t0 ⊆ closure ({φ η} : Set (dmFiniteTypeProperStacks.points W.W.toStack)) := by
          rw [← hηclosure]
          intro y hy
          obtain ⟨x, hx, rfl⟩ := hy
          have hcl : closure ({η} : Set A.U) ⊆ φ ⁻¹'
              closure ({φ η} : Set (dmFiniteTypeProperStacks.points W.W.toStack)) := by
            apply closure_minimal
            · intro x hx
              rw [Set.mem_singleton_iff] at hx
              rw [hx, Set.mem_preimage]
              exact subset_closure rfl
            · exact IsClosed.preimage hAtlasA.1 isClosed_closure
          exact hcl hx
        exact closure_minimal himgSub isClosed_closure
      exact Set.Subset.antisymm hsub1 hsub2
    exact hquasiSoberOfOpenSurjective hNoethA
  haveI : QuasiSober (dmFiniteTypeProperStacks.points W.W.toStack) := hQS
  have hcoheight (x : U) :
      @Order.coheight U (specializationPreorder U) x =
        @Order.coheight (dmFiniteTypeProperStacks.points W.W.toStack)
          (specializationPreorder _) (f x) :=
    etaleChart_coheight Z hZ p het x
  have hdim : topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) =
      topologicalKrullDim U := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight,
      TauCeti.topologicalKrullDim_eq_iSup_coheight]
    apply le_antisymm
    · refine iSup_le fun y => ?_
      obtain ⟨x, rfl⟩ := hsurjF y
      rw [← hcoheight x]
      exact le_iSup (fun z => (@Order.coheight U (specializationPreorder U) z : WithBot ℕ∞)) x
    · refine iSup_le fun x => ?_
      rw [hcoheight x]
      exact le_iSup (fun y => (@Order.coheight (dmFiniteTypeProperStacks.points W.W.toStack)
        (specializationPreorder _) y : WithBot ℕ∞)) (f x)
  exact hdim.trans hdimU

end HodgeAtoms.Stack
