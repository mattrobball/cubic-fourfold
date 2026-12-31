module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_acyclic_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.counit_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.chart_over_open

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The image of a genus zero prestable family in the projective bundle of sections of a line
bundle of nonnegative degree on every component and positive total degree: a proper scheme over the
base receiving a surjection from the curve, with affine charts over the affine opens of the base on
which the surjection induces an isomorphism of functions. The map `j` to the projective bundle of
sections of `L`, built from the counit of `π_* L`, factors as the contraction `c` followed by the
closed immersion of the scheme-theoretic image `j.imageι`, and `j` is over `S`. -/
theorem exists_contraction_image {C S : Scheme.{u}} (π : C ⟶ S) [PrestableFamily π]
    (hgenus : Stack.GenusZero π) (L : InvertibleSheaf C)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C L.obj]
    [((Scheme.Modules.pushforward π).obj L.obj).IsQuasicoherent]
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)))
    (hpos : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ S) (c : C ⟶ Y) (_hc : c ≫ p = π)
      (i : Y ⟶ ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundle)
      (j : C ⟶ ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundle),
      IsProper p ∧ Surjective c ∧
      IsClosedImmersion i ∧ j = c ≫ i ∧
        j ≫ ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundleπ = π ∧
      (∀ s : S, ∃ (U : S.Opens), IsAffineOpen U ∧ s ∈ U ∧ ∃ r : ℕ,
        Nonempty (Module.Basis (Fin r) Γ(S, U) Γ((Scheme.Modules.pushforward π).obj L.obj, U))) ∧
      ∀ (U : S.Opens), IsAffineOpen U → ∀ (r : ℕ)
        (b : Module.Basis (Fin r) Γ(S, U) Γ((Scheme.Modules.pushforward π).obj L.obj, U)),
        ∃ O : Fin r → Y.Opens, p ⁻¹ᵁ U ≤ ⨆ i, O i ∧ ∀ i, IsAffineOpen (O i) ∧ O i ≤ p ⁻¹ᵁ U ∧
          c ⁻¹ᵁ O i = L.obj.nonvanishingLocus (show Γ(L.obj, π ⁻¹ᵁ U) from b i) ∧
          IsIso (c.app (O i)) := by
  have hacy := Stack.genusZero_acyclic_pushforward π hgenus L hnonneg
  have : IsProper π := inferInstance
  have : L.obj.IsQuasicoherent := inferInstance
  have : ((Scheme.Modules.pushforward π).obj L.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hacy.1
  have : ((Scheme.Modules.pushforward π).obj L.obj).IsFiniteType := by
    obtain ⟨q, -, hq⟩ :=
      (_root_.SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        ((Scheme.Modules.pushforward π).obj L.obj)).mp hacy.1
    exact q.isFiniteType
  have : Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj) :=
    genusZero_epi_counit π hgenus L hnonneg
  obtain ⟨j, hj, hjU⟩ := exists_sectionMap π L
  set πP := ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundleπ with hπP
  have : IsProper πP := Scheme.Modules.isProper_projectiveBundleπ _
  have : IsProper (j ≫ πP) := by
    rw [hj]
    infer_instance
  have : IsProper j := IsProper.of_comp j πP
  have hc : j.toImage ≫ j.imageι ≫ πP = π := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, hj]
  have : IsProper (j.toImage ≫ j.imageι ≫ πP) := by
    rw [hc]
    infer_instance
  have : IsProper j.toImage := IsProper.of_comp j.toImage (j.imageι ≫ πP)
  have hsurj : Surjective j.toImage := by
    refine ⟨fun y => ?_⟩
    have h1 : IsClosed (Set.range j.toImage) := j.toImage.isClosedMap.isClosed_range
    have h2 : DenseRange j.toImage := j.toImage.denseRange
    have h3 : y ∈ closure (Set.range j.toImage) := h2 y
    rwa [h1.closure_eq] at h3
  refine ⟨j.image, j.imageι ≫ πP, j.toImage, hc, j.imageι, j, inferInstance, hsurj, ?_, ?_, ?_,
    fun s => ?_, fun U hU r b => ?_⟩
  · infer_instance
  · exact (Scheme.Hom.toImage_imageι j).symm
  · exact hj
  · let E' : FiniteLocallyFreeSheaf S := ⟨(Scheme.Modules.pushforward π).obj L.obj, hacy.1⟩
    obtain ⟨κ, _, -, V, hsV, t, ht⟩ := E'.exists_bijective_linearCombination s
    obtain ⟨U, hU, hsU, hUV⟩ := exists_isAffineOpen_mem_and_subset hsV
    exact ⟨U, hU, hsU, Fintype.card κ, ⟨(Module.Basis.ofEquivFun
      (LinearEquiv.ofBijective _ (ht U (homOfLE hUV))).symm).reindex (Fintype.equivFin κ)⟩⟩
  obtain ⟨W, t, hWaff, hWsup, hWbasic, hWt⟩ := hjU ⟨U, hU⟩
  have hWle : ∀ x, W x ≤ πP ⁻¹ᵁ U := fun x => hWsup ▸ le_iSup W x
  set β : Fin r → Γ(L.obj, π ⁻¹ᵁ U) := fun i => b i with hβ
  have hjW : ∀ x, j ⁻¹ᵁ W x ≤ π ⁻¹ᵁ U := fun x =>
    (j.preimage_mono (hWle x)).trans (by rw [← Scheme.Hom.comp_preimage, hj])
  have hV : ∀ i, j ⁻¹ᵁ W (b i) = L.obj.nonvanishingLocus (β i) := by
    intro i
    have key : ∀ x ∈ π ⁻¹ᵁ U, ∃ V' : C.Opens, x ∈ V' ∧
        V' ⊓ j ⁻¹ᵁ W (b i) = V' ⊓ L.obj.nonvanishingLocus (β i) := by
      intro x hx
      obtain ⟨A, hA, hxA, hAU⟩ := exists_isAffineOpen_mem_and_subset hx
      obtain ⟨e₀, he₀⟩ := L.obj.exists_mem_nonvanishingLocus_of_isAffineOpen hA hxA
      have hV'aff : IsAffineOpen (L.obj.nonvanishingLocus e₀) := hA.nonvanishingLocus e₀
      have hV'A : L.obj.nonvanishingLocus e₀ ≤ A := L.obj.nonvanishingLocus_le e₀
      have hV'U : L.obj.nonvanishingLocus e₀ ≤ π ⁻¹ᵁ U := hV'A.trans hAU
      set e := L.obj.presheaf.map (homOfLE hV'A).op e₀ with he'
      have he : L.obj.nonvanishingLocus e₀ ≤ L.obj.nonvanishingLocus e := by
        rw [he', Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl le_rfl
      have hbij : Function.Bijective fun c : Γ(C, L.obj.nonvanishingLocus e₀) => c • e :=
        ⟨Scheme.Modules.injective_smul_of_le_nonvanishingLocus he,
          Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he⟩
      obtain ⟨f, hf⟩ := hbij.2 (L.obj.presheaf.map (homOfLE hV'U).op (β i))
      have h1 := hWbasic (b i) _ hV'aff hV'U e hbij f hf.symm
      have h2 := L.obj.basicOpen_eq_inf_nonvanishingLocus (homOfLE hV'U) (β i) he hf
      exact ⟨_, he₀, h1.trans h2⟩
    refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨V', hxV', h⟩ := key x (hjW _ hx)
      have : x ∈ V' ⊓ j ⁻¹ᵁ W (b i) := ⟨hxV', hx⟩
      rw [h] at this
      exact this.2
    · obtain ⟨V', hxV', h⟩ := key x (L.obj.nonvanishingLocus_le _ hx)
      have : x ∈ V' ⊓ L.obj.nonvanishingLocus (β i) := ⟨hxV', hx⟩
      rw [← h] at this
      exact this.2
  have hchart := genusZero_chart_over_affineOpen π hgenus L hnonneg hpos U hU b
  have hOV : ∀ i, j.toImage ⁻¹ᵁ (j.imageι ⁻¹ᵁ W (b i)) = L.obj.nonvanishingLocus (β i) := by
    intro i
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toImage_imageι]
    exact hV i
  refine ⟨fun i => j.imageι ⁻¹ᵁ W (b i), fun y hy => ?_, fun i => ⟨?_, ?_, hOV i, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hsurj.surj y
    have hx : x ∈ π ⁻¹ᵁ U := by
      rw [← hc, Scheme.Hom.comp_preimage]
      exact hy
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hchart.1 hx)
    refine Opens.mem_iSup.2 ⟨i, ?_⟩
    change x ∈ j.toImage ⁻¹ᵁ (j.imageι ⁻¹ᵁ W (b i))
    rw [hOV]
    exact hi
  · exact (hWaff (b i)).preimage j.imageι
  · rw [Scheme.Hom.comp_preimage]
    exact j.imageι.preimage_mono (hWle _)
  · rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨j.toImage_app_injective ⟨W (b i), hWaff (b i)⟩, ?_⟩
    obtain ⟨hVU, ⟨q, hq, -, -, hqs⟩, -⟩ := hchart.2 i
    have hle : L.obj.nonvanishingLocus (β i) ≤ j ⁻¹ᵁ W (b i) := (hV i).ge
    have hjs : Function.Surjective (j.appLE (W (b i)) (L.obj.nonvanishingLocus (β i)) hle) := by
      have hcomp : eval₂Hom (π.appLE U (L.obj.nonvanishingLocus (β i)) hVU).hom q =
          (j.appLE (W (b i)) (L.obj.nonvanishingLocus (β i)) hle).hom.comp
            (eval₂Hom (πP.appLE U (W (b i)) (hWle _)).hom fun k => t (b i) (b k)) := by
        refine MvPolynomial.ringHom_ext (fun c => ?_) fun k => ?_
        · rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C]
          have h : πP.appLE U (W (b i)) (hWle _) ≫
              j.appLE (W (b i)) (L.obj.nonvanishingLocus (β i)) hle =
              π.appLE U (L.obj.nonvanishingLocus (β i)) hVU := by
            rw [Scheme.Hom.appLE_comp_appLE]
            simp only [hj]
          exact (congrArg (fun m => m.hom c) h).symm
        · rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']
          have hnv : L.obj.nonvanishingLocus (β i) ≤ L.obj.nonvanishingLocus
              (L.obj.presheaf.map (homOfLE hVU).op (β i)) := by
            rw [Scheme.Modules.nonvanishingLocus_map]
            exact le_inf le_rfl le_rfl
          refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnv ?_
          exact (hq k).trans (hWt (b i) (b k) _ hle hVU).symm
      intro z
      obtain ⟨a, ha⟩ := hqs z
      rw [hcomp] at ha
      exact ⟨_, ha⟩
    have hfac : j.imageι.app (W (b i)) ≫ j.toImage.appLE (j.imageι ⁻¹ᵁ W (b i))
        (L.obj.nonvanishingLocus (β i)) (hOV i).ge =
        j.appLE (W (b i)) (L.obj.nonvanishingLocus (β i)) hle := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      simp only [Scheme.Hom.toImage_imageι]
    have hcs : Function.Surjective (j.toImage.appLE (j.imageι ⁻¹ᵁ W (b i))
        (L.obj.nonvanishingLocus (β i)) (hOV i).ge) := by
      intro z
      obtain ⟨a, ha⟩ := hjs z
      rw [← hfac] at ha
      exact ⟨_, ha⟩
    have : IsIso (homOfLE (hOV i).ge) := by
      rw [show homOfLE (hOV i).ge = eqToHom (hOV i).symm from rfl]
      infer_instance
    intro z
    obtain ⟨a, ha⟩ := hcs (C.presheaf.map (homOfLE (hOV i).ge).op z)
    refine ⟨a, (ConcreteCategory.bijective_of_isIso
      (C.presheaf.map (homOfLE (hOV i).ge).op)).injective ?_⟩
    exact ha

end HodgeAtoms
