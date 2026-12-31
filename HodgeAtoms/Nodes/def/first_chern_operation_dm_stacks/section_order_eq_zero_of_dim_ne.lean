module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.whole_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.selected_affine_open_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Stalk
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.NoetherianSpace

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem stalk_dim_add_closed_eq {K : Type u} [Field K] {U Z : Scheme.{u}}
    (f : U ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f] (d k : ℕ)
    (hU : IsPureDimensional d U) (j : Z ⟶ U) [AlgebraicGeometry.IsClosedImmersion j]
    (hZ : IsPureDimensional k Z) (z : Z)
    (hz : ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C) :
    (d : WithBot ℕ∞) = ringKrullDim (U.presheaf.stalk (j z)) + (k : WithBot ℕ∞) := by
  let : U.Over (Spec (.of K)) := ⟨f⟩
  have : LocallyOfFiniteType (U ↘ Spec (.of K)) := ‹LocallyOfFiniteType f›
  obtain ⟨C, hC, hzC⟩ := hz
  have hat : topologicalKrullDimAt U (j z) = (d : WithBot ℕ∞) := by
    rw [topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents K]
    refine le_antisymm
      (iSup₂_le fun Y hY ↦ iSup_le fun _ ↦ (isPureDimensional_iff.1 hU Y hY).le) ?_
    exact le_iSup₂_of_le (irreducibleComponent (j z))
      (irreducibleComponent_mem_irreducibleComponents _)
      (le_iSup_of_le mem_irreducibleComponent
        (isPureDimensional_iff.1 hU _ (irreducibleComponent_mem_irreducibleComponents _)).ge)
  have hcl : topologicalKrullDim (closure {j z} : Set U) = (k : WithBot ℕ∞) := by
    have hCcl : closure {z} = C := hzC.def
    have hemb : Topology.IsEmbedding (fun c : C ↦ j c.1) :=
      j.isClosedEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal
    have hrange : Set.range (fun c : C ↦ j c.1) = closure {j z} := by
      have himg := j.isClosedEmbedding.closure_image_eq ({z} : Set Z)
      rw [Set.image_singleton] at himg
      rw [himg, hCcl]
      ext y; simp
    rw [← hrange, ← hemb.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact isPureDimensional_iff.1 hZ C hC
  have hsum := topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure K (j z)
  rw [hat, hcl] at hsum
  exact hsum

private theorem sectionOrder_coheight_ne_one
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (m : ℤ) (hm : 1 ≤ m)
    (hWne : W.dimension ≠ WithBot.some (Int.toNat m : ℕ∞))
    (D : IntegralClosedSubstack a.source)
    (hDdim : D.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞))
    (ce : sectionOrderChartEtale Y W a D) :
    Order.coheight ce.u ≠ 1 := by
  have hSdim_eq : a.sourceWhole.dimension = W.dimension := source_dimension_eq Y W a
  have hS_fin : ∃ d : ℕ, a.sourceWhole.dimension = WithBot.some (d : ℕ∞) := by
    let A := (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1
    obtain ⟨hAff, hNe, _⟩ := selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole
    obtain ⟨s, hs⟩ := selectedAffineOpenFiniteType a.source a.sourceWhole
    have hDimA : topologicalKrullDim A = a.sourceWhole.dimension :=
      coarseDenseAffineDimension a.source a.sourceWhole
    have _ : IsAffine A := hAff
    have _ : Nonempty A := hNe
    have _ : LocallyOfFiniteType s := hs
    have hNeTop : topologicalKrullDim A ≠ ⊤ :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType s
    have hNeBot : topologicalKrullDim A ≠ ⊥ := by
      have hIrrNe : Nonempty (TopologicalSpace.IrreducibleCloseds A) :=
        ⟨⟨closure {Classical.choice hNe}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact Order.krullDim_ne_bot_iff.mpr hIrrNe
    rw [hDimA] at hNeTop hNeBot
    cases hDim : a.sourceWhole.dimension with
    | bot => exact False.elim (hNeBot hDim)
    | coe x =>
      cases x with
      | top => exact False.elim (hNeTop hDim)
      | coe d => exact ⟨d, rfl⟩
  obtain ⟨d, hd⟩ := hS_fin
  let k : ℕ := Int.toNat (m - 1)
  have hd_ne : d ≠ k + 1 := by
    intro hdk
    apply hWne
    rw [← hSdim_eq, hd, hdk]
    have hmk : Int.toNat m = k + 1 := by omega
    rw [hmk]
  -- Take an étale surjective atlas `pS : h_{A_S} ⟶ a.source.X`.
  obtain ⟨A_S, pS, hpSe, hpSs⟩ := a.sourceWhole.isDeligneMumford.exists_etale_atlas
  obtain ⟨pS', hpSe', hpSs'⟩ :=
    whole_atlas a.source a.sourceWhole a.source_is_whole A_S pS hpSe hpSs
  have hApure : IsPureDimensional d A_S :=
    atlas_isPureDimensional K a.source a.sourceWhole d hd A_S pS' hpSe' hpSs'
  let fAS : A_S ⟶ Spec (CommRingCat.of K) :=
    a.source.str ((pS.app (.mk (op A_S))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A_S ⟶ A_S)) from ⟨⟨𝟙 A_S⟩⟩))
  have hfAS : LocallyOfFiniteType fAS :=
    chart_locallyOfFiniteType a.source a.sourceWhole.isFiniteType A_S pS hpSe
  have : IsLocallyNoetherian A_S := LocallyOfFiniteType.isLocallyNoetherian fAS
  -- Pull back `D.W` along `pS` to get a closed subscheme `j : Z ⟶ A_S` with `h_Z ≃ D ×_S h_{A_S}`.
  let i : D.W.toStack.toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver a.source D.W).left
  obtain ⟨R, hR⟩ : ∃ R : SpaceRep i pS,
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase :=
    D.W.isClosedImmersion.2.2 A_S pS
  let g_id : yoneda.obj A_S ⟶ yoneda.obj A_S := 𝟙 _
  let Z : Scheme.{u} := hR.1.pullback g_id
  let j : Z ⟶ A_S := hR.1.snd g_id
  have hj_cl : AlgebraicGeometry.IsClosedImmersion j := hR.property_snd g_id
  let fst : yoneda.obj Z ⟶ R.space := hR.1.fst g_id
  have hpb : IsPullback fst (yoneda.map j) R.toBase g_id := hR.1.isPullback g_id
  have hfst : IsIso fst := hpb.isIso_fst_of_isIso
  let ePS : (schemeStack Z).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    HodgeAtoms.Stack.ofPresheafHom fst
  let eInvPS : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
      (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (inv fst)
  have thinZ : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩) (k₁ l₁ : x ⟶ y), k₁ = l₁ := by
    intro b x y k₁ l₁
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj Z).obj b)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj Z).obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k₁ l₁
  have thinR : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) (k₁ l₁ : x ⟶ y),
      k₁ = l₁ := by
    intro b x y k₁ l₁
    let x' : ULift.{u + 1} (Discrete (R.space.obj b)) := x
    let y' : ULift.{u + 1} (Discrete (R.space.obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k₁ l₁
  let eEquiv (b : Scheme.{u}ᵒᵖ) :
      CategoryTheory.Equivalence.{u, u} ((schemeStack Z).toSchPseudofunctor.obj ⟨b⟩)
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) :=
    CategoryTheory.Equivalence.mk
      (ePS.app ⟨b⟩).toFunctor
      (eInvPS.app ⟨b⟩).toFunctor
      (NatIso.ofComponents
        (fun x => eqToIso (by
          cases x with | up x => cases x with | mk x =>
          change ULift.up (Discrete.mk x) =
            ULift.up (Discrete.mk ((inv fst).app b (fst.app b x)))
          have h := congrArg (fun φ : yoneda.obj Z ⟶ yoneda.obj Z => φ.app b x)
            (IsIso.hom_inv_id fst)
          exact congrArg (fun y => ULift.up (Discrete.mk y)) h.symm))
        (fun _ => thinZ b _ _ _ _))
      (NatIso.ofComponents
        (fun x => eqToIso (by
          cases x with | up x => cases x with | mk x =>
          change ULift.up (Discrete.mk (fst.app b ((inv fst).app b x))) =
            ULift.up (Discrete.mk x)
          have h := congrArg (fun φ : R.space ⟶ R.space => φ.app b x) (IsIso.inv_hom_id fst)
          exact congrArg (fun y => ULift.up (Discrete.mk y)) h))
        (fun _ => thinR b _ _ _ _))
  let R' : SpaceRep i pS :=
    { space := yoneda.obj Z
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj Z
      equiv := fun b => (ePS.app ⟨b⟩).toFunctor ⋙ R.equiv b
      isEquivalence := fun b =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ (ePS.app ⟨b⟩).toFunctor (R.equiv b)
          (eEquiv b).isEquivalence_functor (R.isEquivalence b)
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (Cat.Hom.toNatIso (ePS.naturality u.toLoc)) _ ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (R.naturality u) ≪≫
          (Functor.associator _ _ _).symm }
  let e := R'.bicategoricalEquivalence
  have hCompat : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (φ : (schemeStack Z).toSchPseudofunctor.obj T),
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i pS).app T).toFunctor.obj
        ((e.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j := by
    intro T φ
    change R.toBase.app T.as (fst.app T.as φ.down.as) = φ.down.as ≫ j
    have hw : (fst ≫ R.toBase).app T.as φ.down.as = (yoneda.map j ≫ g_id).app T.as φ.down.as :=
      congrArg (fun τ => τ.app T.as φ.down.as) hpb.w
    simpa [g_id] using hw
  obtain ⟨pZ, hpZe, hpZs⟩ := closed_chart_atlas a.source D.W A_S pS hpSe hpSs Z e
  have hZpure : IsPureDimensional k Z :=
    atlas_isPureDimensional K a.source D k hDdim Z pZ hpZe hpZs
  -- `Z` is nonempty since `pZ : h_Z ⟶ D` is an étale surjective atlas of the irreducible stack `D`.
  let AZ : SmoothAtlas D.W.toStack.toSchPseudofunctor :=
    { U := Z
      map := pZ
      isSmooth := ⟨hpZe.1, hpZe.2.1, fun S s => by
        obtain ⟨R₀, π, hπ⟩ := hpZe.2.2 S s
        have : Etale (yoneda.preimage (π.a ≫ R₀.toBase)) := hπ
        exact ⟨R₀, π, inferInstance⟩⟩
      isSurjective := hpZs }
  have hZ_surj : Function.Surjective (StackPoints.ofScheme pZ) :=
    (points_atlas_and_space_agreement.2 AZ).2.2
  have hD_ne : Nonempty (StackPoints D.W.toStack) := by
    let : TopologicalSpace (StackPoints D.W.toStack) := StackPoints.instTopologicalSpace D.W.toStack
    have : IrreducibleSpace (StackPoints D.W.toStack) := D.irreducible
    exact inferInstance
  obtain ⟨z₀, _⟩ := hZ_surj (Classical.choice hD_ne)
  let C : Set Z := irreducibleComponent z₀
  have hCmem : C ∈ irreducibleComponents Z := irreducibleComponent_mem_irreducibleComponents z₀
  let z : Z := hCmem.1.genericPoint
  have hzC : IsGenericPoint z C :=
    hCmem.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hCmem)
  -- Show `pZ₀(z)` is the generic point of `|D|` using an affine Noetherian chart of `Z`.
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian j
  let A : Scheme.{u} := Z.affineCover.X (Z.affineCover.idx z)
  let gA : A ⟶ Z := Z.affineCover.f (Z.affineCover.idx z)
  have : IsLocallyNoetherian A := isLocallyNoetherian_of_isOpenImmersion gA
  have : IsNoetherianRing Γ(A, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top A⟩
  have : TopologicalSpace.NoetherianSpace A := by
    have hsurj : Function.Surjective A.isoSpec.inv := fun x => ⟨A.isoSpec.hom x, by simp⟩
    exact TopologicalSpace.noetherianSpace_of_surjective A.isoSpec.inv A.isoSpec.inv.continuous hsurj
  obtain ⟨a₀, ha₀⟩ := Z.affineCover.covers z
  let bad : Set (Set A) := {C' ∈ irreducibleComponents A | a₀ ∉ C'}
  have hbad_fin : bad.Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset (fun _ h => h.1)
  let Kbad : Set A := ⋃ C' ∈ bad, C'
  have hKbad_closed : IsClosed Kbad :=
    hbad_fin.isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents C' hC'.1
  have ha₀K : a₀ ∉ Kbad := by
    simp only [Kbad, Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro C' hC'
    exact hC'.2
  let W₁ : Set Z := gA '' Kbadᶜ
  have hW₁_open : IsOpen W₁ := gA.isOpenEmbedding.isOpenMap _ hKbad_closed.isOpen_compl
  have hzW₁ : z ∈ W₁ := ⟨a₀, ha₀K, ha₀⟩
  have hW₁_sub : W₁ ⊆ C := by
    rintro x ⟨y, hyK, rfl⟩
    let C' : Set A := irreducibleComponent y
    have hC'mem : C' ∈ irreducibleComponents A := irreducibleComponent_mem_irreducibleComponents y
    have hyC' : y ∈ C' := mem_irreducibleComponent
    have ha₀C' : a₀ ∈ C' := by
      by_contra hna
      exact hyK (Set.mem_biUnion ⟨hC'mem, hna⟩ hyC')
    have hC''_irr : IsIrreducible (closure (gA '' C')) :=
      (hC'mem.1.image gA gA.continuous.continuousOn).closure
    have hzC'' : z ∈ closure (gA '' C') := subset_closure ⟨a₀, ha₀C', ha₀⟩
    have hC_sub_C'' : C ⊆ closure (gA '' C') := by
      rw [← hzC]
      exact closure_minimal (Set.singleton_subset_iff.mpr hzC'') isClosed_closure
    exact (hCmem.2 hC''_irr hC_sub_C'') (subset_closure ⟨y, hyC', rfl⟩)
  obtain ⟨T_g, t_g, x_g, hx_gen, hce_pt⟩ := ce.hGeneric
  let pZ₀ : StackInGroupoids.Hom (schemeStack Z) D.W.toStack :=
    e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i pS
  have hpZ₀_et : IsRepresentableWith (HoldsViaSome @Etale) pZ₀ :=
    IsRepresentableWith.comp_equivalence e
      (twoFibreProductFst_isRepresentableWith_of_groupoidValued D.W.toStack.isGroupoid hpSe)
  have hpZ₀_open : @IsOpenMap Z (StackPoints D.W.toStack) inferInstance
      (StackPoints.instTopologicalSpace D.W.toStack) (StackPoints.ofScheme pZ₀) := by
    refine etaleAtlas_isOpenMap pZ₀ ?_
    rcases hpZ₀_et with ⟨hSrc, hTgt, hReps⟩
    refine ⟨hSrc, hTgt, fun T₀ q₀ => ?_⟩
    obtain ⟨R₀, π₀, hπ₀⟩ := hReps T₀ q₀
    exact ⟨R₀, π₀, (Etale.iff_flat_and_formallyUnramified.mp hπ₀).1,
      (Etale.iff_flat_and_formallyUnramified.mp hπ₀).2.2⟩
  have hpZ₀_cont : @Continuous Z (StackPoints D.W.toStack) inferInstance
      (StackPoints.instTopologicalSpace D.W.toStack) (StackPoints.ofScheme pZ₀) :=
    continuous_iff_coinduced_le.mpr
      (le_iSup₂ (f := fun (T : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack T) D.W.toStack) =>
        TopologicalSpace.coinduced (StackPoints.ofScheme q) inferInstance) Z pZ₀)
  have hz_genD₀ : @IsGenericPoint (StackPoints D.W.toStack)
      (StackPoints.instTopologicalSpace D.W.toStack)
      (StackPoints.ofScheme pZ₀ z) Set.univ := by
    let : TopologicalSpace (StackPoints D.W.toStack) := StackPoints.instTopologicalSpace D.W.toStack
    have : IrreducibleSpace (StackPoints D.W.toStack) := D.irreducible
    rw [IsGenericPoint, Set.eq_univ_iff_forall]
    intro q
    rw [mem_closure_iff]
    intro O hO hqO
    have hmeet : (Set.univ ∩ ((StackPoints.ofScheme pZ₀ '' W₁) ∩ O)).Nonempty :=
      PreirreducibleSpace.isPreirreducible_univ _ _
        (hpZ₀_open _ hW₁_open) hO
        ⟨StackPoints.ofScheme pZ₀ z, Set.mem_univ _, z, hzW₁, rfl⟩
        ⟨q, Set.mem_univ _, hqO⟩
    rcases hmeet with ⟨_, -, ⟨x, hxW₁, rfl⟩, hfxO⟩
    have hxC : x ∈ closure ({z} : Set Z) := by rw [hzC]; exact hW₁_sub hxW₁
    have hzpre : ((StackPoints.ofScheme pZ₀ ⁻¹' O) ∩ {z}).Nonempty :=
      mem_closure_iff.mp hxC (StackPoints.ofScheme pZ₀ ⁻¹' O) (hpZ₀_cont.isOpen_preimage _ hO) hfxO
    rcases hzpre with ⟨w, hwO, hwz⟩
    rw [Set.mem_singleton_iff] at hwz
    subst hwz
    exact ⟨StackPoints.ofScheme pZ₀ z, hwO, rfl⟩
  have hpZ₀_eq : StackPoints.ofScheme pZ₀ z = StackPoints.ofScheme t_g x_g :=
    integralSubstack_genericPoint_eq a.source D pZ₀ z hz_genD₀ t_g x_g hx_gen
  have hbridge : StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp pZ₀ i) z =
      StackPoints.ofScheme pS (j z) := by
    let jSt := HodgeAtoms.Stack.ofPresheafHom (yoneda.map j)
    have hpre : StackPoints.ofScheme (jSt.vcomp pS) z = StackPoints.ofScheme pS (j z) := by
      refine Quot.sound ⟨Spec (Z.residueField z),
        ⟨Z.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (j.residueFieldMap z), ⟨?_⟩⟩
      have hcomm : Z.fromSpecResidueField z ≫ j =
          Spec.map (j.residueFieldMap z) ≫ A_S.fromSpecResidueField (j z) := by simp
      let F := a.source.X.toSchPseudofunctor
      let idA : (schemeStack A_S).toSchPseudofunctor.obj (.mk (op A_S)) := ⟨⟨𝟙 A_S⟩⟩
      let jZ : (schemeStack A_S).toSchPseudofunctor.obj (.mk (op Z)) := ⟨⟨j⟩⟩
      let e0 : ((F.map (𝟙 (Spec (Z.residueField z))).op.toLoc).toFunctor.obj
          ((F.map (Z.fromSpecResidueField z).op.toLoc).toFunctor.obj
            ((pS.app (.mk (op Z))).toFunctor.obj ⟨⟨𝟙 Z ≫ j⟩⟩))) ≅
          ((F.map (Z.fromSpecResidueField z).op.toLoc).toFunctor.obj
            ((pS.app (.mk (op Z))).toFunctor.obj jZ)) :=
        (Cat.Hom.toNatIso (F.mapId (.mk (op (Spec (Z.residueField z)))))).app _ ≪≫
          (F.map (Z.fromSpecResidueField z).op.toLoc).toFunctor.mapIso
            ((pS.app (.mk (op Z))).toFunctor.mapIso (eqToIso (by dsimp [jZ]; rw [Category.id_comp])))
      let e1 : ((F.map (Z.fromSpecResidueField z).op.toLoc).toFunctor.obj
            ((pS.app (.mk (op Z))).toFunctor.obj jZ)) ≅
          ((F.map (Z.fromSpecResidueField z).op.toLoc).toFunctor.obj
            ((F.map j.op.toLoc).toFunctor.obj ((pS.app (.mk (op A_S))).toFunctor.obj idA))) :=
        (F.map (Z.fromSpecResidueField z).op.toLoc).toFunctor.mapIso
          ((pS.app (.mk (op Z))).toFunctor.mapIso (eqToIso (by
              change jZ = ⟨⟨j ≫ 𝟙 A_S⟩⟩; dsimp [jZ]; rw [Category.comp_id])) ≪≫
            (Cat.Hom.toNatIso (pS.naturality j.op.toLoc)).app idA)
      let e2 : ((F.map (Z.fromSpecResidueField z).op.toLoc).toFunctor.obj
            ((F.map j.op.toLoc).toFunctor.obj ((pS.app (.mk (op A_S))).toFunctor.obj idA))) ≅
          ((F.map (Z.fromSpecResidueField z ≫ j).op.toLoc).toFunctor.obj
            ((pS.app (.mk (op A_S))).toFunctor.obj idA)) :=
        (Cat.Hom.toNatIso (F.mapComp j.op.toLoc (Z.fromSpecResidueField z).op.toLoc)).symm.app _
      let e3 : ((F.map (Z.fromSpecResidueField z ≫ j).op.toLoc).toFunctor.obj
            ((pS.app (.mk (op A_S))).toFunctor.obj idA)) ≅
          ((F.map (Spec.map (j.residueFieldMap z) ≫ A_S.fromSpecResidueField (j z)).op.toLoc).toFunctor.obj
            ((pS.app (.mk (op A_S))).toFunctor.obj idA)) :=
        eqToIso (by rw [hcomm])
      let e4 : ((F.map (Spec.map (j.residueFieldMap z) ≫ A_S.fromSpecResidueField (j z)).op.toLoc).toFunctor.obj
            ((pS.app (.mk (op A_S))).toFunctor.obj idA)) ≅
          ((F.map (Spec.map (j.residueFieldMap z)).op.toLoc).toFunctor.obj
            ((F.map (A_S.fromSpecResidueField (j z)).op.toLoc).toFunctor.obj
              ((pS.app (.mk (op A_S))).toFunctor.obj idA))) :=
        (Cat.Hom.toNatIso (F.mapComp (A_S.fromSpecResidueField (j z)).op.toLoc
          (Spec.map (j.residueFieldMap z)).op.toLoc)).app _
      exact e0 ≪≫ e1 ≪≫ e2 ≪≫ e3 ≪≫ e4
    refine Eq.trans ?_ hpre
    dsimp [StackPoints.ofScheme]
    let T : LocallyDiscrete Scheme.{u}ᵒᵖ := .mk (op Z)
    let idZ : (schemeStack Z).toSchPseudofunctor.obj T := ⟨⟨𝟙 Z⟩⟩
    let pull := (e.hom.app T).toFunctor.obj idZ
    refine coarseGenericPoint_eq_of_iso _ _ ?_ z
    have hleft : ((Pseudofunctor.StrongTrans.vcomp pZ₀ i).app T).toFunctor.obj idZ =
        (i.app T).toFunctor.obj pull.fst := rfl
    have hright : ((jSt.vcomp pS).app T).toFunctor.obj idZ =
        (pS.app T).toFunctor.obj pull.snd := by
      change (pS.app T).toFunctor.obj ⟨⟨𝟙 Z ≫ j⟩⟩ = (pS.app T).toFunctor.obj pull.snd
      refine congrArg (pS.app T).toFunctor.obj (ULift.ext (Discrete.ext ?_))
      have hc := hCompat T idZ
      change pull.snd.down.as = idZ.down.as ≫ j at hc
      simpa [idZ, Category.id_comp] using hc.symm
    exact (eqToIso hleft).trans (pull.iso.trans (eqToIso hright).symm)
  have hpt_eq : StackPoints.ofScheme pS (j z) = StackPoints.ofScheme ce.p ce.u :=
    hbridge.symm.trans ((congrArg D.W.pointsMap hpZ₀_eq).trans hce_pt.symm)
  -- Common étale refinement between `pS` at `j z` and `ce.p` at `ce.u`.
  obtain ⟨W₀, a₁, b₁, w₀, _, ha₁, hb₁, ha₁w, hb₁w, _, _⟩ :=
    pointedEtaleChartRefinement pS ce.p hpSe ce.hp (j z) ce.u hpt_eq
  have : IsLocallyNoetherian ce.U := ce.hLocallyNoetherian
  have hstalk_eq : ringKrullDim (A_S.presheaf.stalk (j z)) =
      ringKrullDim (ce.U.presheaf.stalk ce.u) := by
    rw [← ha₁w, ← hb₁w, a₁.ringKrullDim_stalk_eq_of_etale w₀, b₁.ringKrullDim_stalk_eq_of_etale w₀]
  have hsum := stalk_dim_add_closed_eq fAS d k hApure j hZpure z ⟨C, hCmem, hzC⟩
  rw [hstalk_eq, ringKrullDim_stalk_eq_coheight] at hsum
  intro hco
  rw [hco] at hsum
  have hdk : (d : ℕ∞) = 1 + (k : ℕ∞) := by exact_mod_cast hsum
  have hdk_nat : d = k + 1 := by
    have : d = 1 + k := by exact_mod_cast hdk
    omega
  exact hd_ne hdk_nat

/-- For an integral closed substack `W` of a stack `Y` over a field `K`, a normalization `a` of
`W`, an invertible sheaf `M` on `a.source.X`, and a nonzero rational section `s` of `M`, the
section order of `s` along an integral closed substack `D` of `a.source` of dimension `m - 1`
(with `1 ≤ m`) vanishes whenever `W.dimension ≠ m`. Indeed, on an étale chart of `a.source`
around the generic point of `D`, the chart point does not have codimension one, so `Scheme.ord`
vanishes there. -/
@[blueprint "section_order_eq_zero_of_dim_ne"]
theorem sectionOrder_eq_zero_of_dim_ne
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (m : ℤ) (hm : 1 ≤ m)
    (hWne : W.dimension ≠ WithBot.some (Int.toNat m : ℕ∞))
    (D : IntegralClosedSubstack a.source)
    (hDdim : D.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞)) :
    sectionOrder Y W a M s hs D = 0 := by
  unfold sectionOrder
  set c := Classical.choice (sectionOrderChartData_exists Y W a M s hs D)
  let : IsIntegral c.etale.U := c.etale.hIntegral
  let : IsLocallyNoetherian c.etale.U := c.etale.hLocallyNoetherian
  let : SheafOfModules.isInvertible c.etale.U c.triv.Mchart := c.triv.hInvertible
  obtain ⟨V, t, huV⟩ := Scheme.Modules.exists_mem_trivialization c.triv.Mchart c.etale.u
  have : Nonempty V := ⟨⟨c.etale.u, huV⟩⟩
  rw [HodgeAtoms.Chow.rationalSectionDivisor_apply c.triv.Mchart c.triv.e c.triv.hDense t huV]
  exact Scheme.ord_eq_zero_of_coheight_neq_one
    (sectionOrder_coheight_ne_one Y W a m hm hWne D hDdim c.etale) _

end HodgeAtoms.Stack
