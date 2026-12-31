module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_algebraic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.BlowUp.Defs
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.hodge_splitting
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.codim_one_iso
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.cap_criterion
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.cycle_cap_hodge
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.chow_pushforward_surjective
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.cycle_class_map
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowdown_blowup_birational
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowdown_push_pull.cap_naturality
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.of_iso
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.poincare_duality_eq_cap
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import Hironaka.Scheme.IdealSheaf.Order.Exceptional
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Hironaka.Scheme.BlowUp.Glue.Trivial
import StacksFrontier.AlgebraicGeometry.Blowup.GlobalExceptionalCurveDifferentials

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Chow
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- If `W` is the blowup of the smooth projective complex fourfold `V` along a smooth irreducible
proper closed subscheme and `W` is again a smooth projective fourfold, algebraicity of rational
degree-four Hodge classes passes from `V` to `W`. -/
@[blueprint "fourfold_hodge_algebraic_blowup"]
theorem fourfoldHodgeAlgebraic_blowup
    (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
    [IsLocallyNoetherian V.left] [IsProjective V.hom]
    [LocallyOfFiniteType V.hom]
    [Smooth V.hom] [SmoothOfRelativeDimension 4 V.hom]
    [T2Space (ComplexPoint V)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint V), ParacompactSpace U]
    (W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral W.left]
    [IsLocallyNoetherian W.left] [IsProjective W.hom]
    [LocallyOfFiniteType W.hom]
    [Smooth W.hom] [SmoothOfRelativeDimension 4 W.hom]
    [T2Space (ComplexPoint W)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint W), ParacompactSpace U]
    (C : V.left.IdealSheafData) (b : W.left ⟶ V.left)
    (hC : C.support ≠ ⊤) (hCsmooth : Smooth (C.subschemeι ≫ V.hom))
    (hCirr : IrreducibleSpace C.subscheme)
    (hb : b ≫ V.hom = W.hom) (e : W.left ≅ C.blowUp) (he : e.hom ≫ C.blowUpπ = b)
    (hV : FourfoldHodgeAlgebraic V) : FourfoldHodgeAlgebraic W := by
  classical
  -- `C.subscheme` is smooth and irreducible, hence integral and of constant relative dimension `d ≤ 3`.
  have hη : IsGenericPoint (C.subschemeι (genericPoint C.subscheme)) (C.support : Set V.left) := by
    change closure {C.subschemeι (genericPoint C.subscheme)} = (C.support : Set V.left)
    rw [← Set.image_singleton, C.subschemeι.isClosedEmbedding.closure_image_eq,
      genericPoint_spec C.subscheme, Set.image_univ, C.range_subschemeι]
  have : AlgebraicGeometry.IsIntegral C.subscheme :=
    AlgebraicGeometry.isIntegral_subscheme_of_smooth V.hom C hη
  let d : ℕ := TopologicalSpace.dim C.subscheme
  have : SmoothOfRelativeDimension d (C.subschemeι ≫ V.hom) :=
    AlgebraicGeometry.SmoothOfRelativeDimension.of_isIntegral (f := C.subschemeι ≫ V.hom)
  have hd_le : d ≤ 3 := by
    have hVdim : Order.krullDim V.left = 4 :=
      AlgebraicGeometry.SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := V.hom) (d := 4)
    have hCdim : Order.krullDim C.subscheme = d :=
      AlgebraicGeometry.SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := C.subschemeι ≫ V.hom) (d := d)
    have hη_ne : C.subschemeι (genericPoint C.subscheme) ≠ genericPoint V.left := by
      intro heq
      have hmem0 : C.subschemeι (genericPoint C.subscheme) ∈ (C.support : Set V.left) :=
        C.range_subschemeι ▸ Set.mem_range_self _
      have hmem : genericPoint V.left ∈ (C.support : Set V.left) := heq ▸ hmem0
      have htop : (⊤ : TopologicalSpace.Closeds V.left) ≤ C.support := by
        intro y _
        have hcl : y ∈ closure ({genericPoint V.left} : Set V.left) := by
          rw [genericPoint_spec V.left]
          trivial
        exact (C.support.isClosed.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hmem)) hcl
      exact hC (top_unique htop)
    by_contra hd
    have h3lt : (3 : WithBot ℕ∞) < Order.krullDim C.subscheme := by
      rw [hCdim]
      have : (3 : ℕ∞) < (d : ℕ∞) := by exact_mod_cast (show 3 < d by omega)
      exact WithBot.coe_lt_coe.mpr this
    rw [Order.krullDim_eq_iSup_length] at h3lt
    obtain ⟨l, hl⟩ := lt_iSup_iff.mp (WithBot.coe_lt_coe.mp h3lt)
    have hlast_le : C.subschemeι (l (Fin.last l.length)) ≤
        C.subschemeι (genericPoint C.subscheme) := by
      rw [Scheme.le_iff_specializes]
      exact ((genericPoint_spec C.subscheme).specializes (Set.mem_univ _)).map
        C.subschemeι.continuous
    have hη_lt : C.subschemeι (genericPoint C.subscheme) < genericPoint V.left := by
      rw [lt_iff_le_not_ge]
      refine ⟨Scheme.le_iff_specializes.mpr ((genericPoint_spec V.left).specializes (Set.mem_univ _)),
        fun hge => hη_ne ((Scheme.le_iff_specializes.mp hge).antisymm
          ((genericPoint_spec V.left).specializes (Set.mem_univ _))).eq⟩
    have hmono : StrictMono (C.subschemeι.base) := by
      intro z₁ z₂ hlt
      rw [lt_iff_le_not_ge] at hlt ⊢
      refine ⟨Scheme.le_iff_specializes.mpr
          ((Scheme.le_iff_specializes.mp hlt.1).map C.subschemeι.continuous),
        fun hge => hlt.2 ?_⟩
      have heq := ((Scheme.le_iff_specializes.mp hge).antisymm
        ((Scheme.le_iff_specializes.mp hlt.1).map C.subschemeι.continuous)).eq
      exact (C.subschemeι.isClosedEmbedding.injective heq).ge
    let l' : LTSeries V.left :=
      (l.map C.subschemeι.base hmono).snoc (genericPoint V.left)
        (lt_of_le_of_lt hlast_le hη_lt)
    have hl'_le : (l'.length : WithBot ℕ∞) ≤ 4 := by
      rw [← hVdim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr (le_iSup (fun p : LTSeries V.left => (p.length : ℕ∞)) l')
    have hlen1' : 3 < l.length := by exact_mod_cast hl
    have hlen2' : l.length + 1 ≤ 4 := by
      have h' : ((l'.length : ℕ) : WithBot ℕ∞) ≤ ((4 : ℕ) : WithBot ℕ∞) := hl'_le
      exact_mod_cast h'
    omega
  -- Split into codimension `1` (`d = 3`, blowup is an isomorphism) vs codimension `r ≥ 2`.
  by_cases hd3 : d = 3
  · have : SmoothOfRelativeDimension 3 (C.subschemeι ≫ V.hom) := by rwa [← hd3]
    have : IsIso C.blowUpπ := isIso_blowUpπ_of_smooth_dim_three V C
    have : IsIso b := by rw [← he]; infer_instance
    exact fourfoldHodgeAlgebraic_of_iso V W (asIso b).symm
      (by rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]; exact hb.symm) hV
  · let r : ℕ := 4 - d
    have hr : 2 ≤ r := by omega
    have hrn : r ≤ 4 := by omega
    have hdr : 4 - r = d := by omega
    have : SmoothOfRelativeDimension (4 - r) (C.subschemeι ≫ V.hom) := by
      rwa [hdr]
    -- Identify `W` with `X := Over.mk (C.blowUpπ ≫ V.hom)` over `Spec ℂ`.
    let X : Over (Spec (CommRingCat.of ℂ)) := Over.mk (C.blowUpπ ≫ V.hom)
    let eOver : W ≅ X :=
      Over.isoMk e (by
        change e.hom ≫ C.blowUpπ ≫ V.hom = W.hom
        rw [← Category.assoc, he, hb])
    have hew : e.inv ≫ W.hom = X.hom := eOver.inv.w
    have : AlgebraicGeometry.IsIntegral X.left :=
      AlgebraicGeometry.IsIntegral.of_isIso e.hom
    have : IsLocallyNoetherian X.left := isLocallyNoetherian_of_isOpenImmersion e.inv
    have : IsProjective X.hom := by
      have : IsProjective (e.inv ≫ W.hom) :=
        HodgeAtoms.closedSubscheme_isProjective ℂ W.hom e.inv
      rwa [hew] at this
    have : LocallyOfFiniteType X.hom := by
      have : LocallyOfFiniteType (e.inv ≫ W.hom) := inferInstance
      rwa [hew] at this
    have : Smooth X.hom := by
      have : Smooth (e.inv ≫ W.hom) := inferInstance
      rwa [hew] at this
    have : SmoothOfRelativeDimension 4 X.hom :=
      Stacks.AlgebraicGeometry.smoothOfRelativeDimension_of_iso X.hom W.hom e (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id]; exact eOver.hom.w)
    have : T2Space (ComplexPoint X) := by
      let fTop := complexAnalytification.map eOver.inv
      let gTop := complexAnalytification.map eOver.hom
      have hinj : Function.Injective fTop := by
        intro x₁ x₂ hx
        have h := congrArg gTop hx
        change (fTop ≫ gTop) x₁ = (fTop ≫ gTop) x₂ at h
        rw [← CategoryTheory.Functor.map_comp, eOver.inv_hom_id,
          CategoryTheory.Functor.map_id] at h
        exact h
      have : T2Space (complexAnalytification.obj W) := inferInstanceAs (T2Space (ComplexPoint W))
      exact T2Space.of_injective_continuous hinj fTop.hom.continuous
    have : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
      openParacompactSpace X
    have : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.hom)
    have : LocallyOfFiniteType (V.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType V.hom)
    have : AlgebraicGeometry.IsIntegral (Over.mk (C.subschemeι ≫ V.hom)).left :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral C.subscheme)
    have : Smooth (Over.mk (C.subschemeι ≫ V.hom)).hom := hCsmooth
    have : IsProjective (Over.mk (C.subschemeι ≫ V.hom)).hom :=
      HodgeAtoms.closedSubscheme_isProjective ℂ V.hom C.subschemeι
    -- By `fourfoldHodgeAlgebraic_of_iso`, it suffices to prove `FourfoldHodgeAlgebraic X`.
    suffices hX : FourfoldHodgeAlgebraic X from
      fourfoldHodgeAlgebraic_of_iso X W e.symm hew hX
    -- Use `fourfoldHodgeAlgebraic_iff_cap` on `X` and `V`.
    rw [fourfoldHodgeAlgebraic_iff_cap X]
    have hVcap := (fourfoldHodgeAlgebraic_iff_cap V).mp hV
    let π : X ⟶ V := Over.homMk C.blowUpπ rfl
    have : IsProper π.left := Scheme.IdealSheafData.blowUp.isProper_π C
    have hBir : Scheme.BirationalOver π.left (𝟙 V.left) :=
      blowdown_blowup_birational V.left X.left C C.blowUpπ hC (Iso.refl _) (Category.id_comp _)
    have hSurj : Function.Surjective π.left := by
      let U : V.left.Opens := C.support.compl
      have hTarget : Dense (U : Set V.left) := by
        apply U.isOpen.dense
        change (C.support.compl : Set V.left).Nonempty
        by_contra h
        exact hC (by simpa using Set.not_nonempty_iff_eq_empty.mp h)
      have : IsIso (C.blowUpπ ∣_ U) :=
        Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support C
      have hcl : IsClosed (Set.range π.left) := (Scheme.Hom.isClosedMap π.left).isClosed_range
      have hsub : (U : Set V.left) ⊆ Set.range π.left := by
        intro y hy
        let x' : (C.blowUpπ ⁻¹ᵁ U : C.blowUp.Opens) := (inv (C.blowUpπ ∣_ U)) ⟨y, hy⟩
        refine ⟨x'.1, ?_⟩
        have hcomm : (inv (C.blowUpπ ∣_ U) ≫ (C.blowUpπ ⁻¹ᵁ U).ι) ≫ C.blowUpπ = U.ι := by
          rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc,
            IsIso.inv_hom_id, Category.id_comp]
        exact congrArg (fun f : U.toScheme ⟶ V.left => f ⟨y, hy⟩) hcomm
      have huniv : Set.range π.left = Set.univ := by
        rw [← hcl.closure_eq]
        exact Set.eq_univ_of_subset (closure_mono hsub) hTarget.closure_eq
      intro y
      exact Set.mem_range.mp (huniv.symm ▸ Set.mem_univ y)
    have : CompactSpace V.left :=
      ⟨by simpa using QuasiCompact.isCompact_preimage (f := V.hom) Set.univ isOpen_univ isCompact_univ⟩
    let : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    let : V.left.Over (Spec (CommRingCat.of ℂ)) := ⟨V.hom⟩
    have : π.left.IsOver (Spec (CommRingCat.of ℂ)) := ⟨π.w⟩
    intro x hx
    -- Step 1: Decompose `cap_X(x) = cap_X(π^* α) + pcc_X(a)`.
    obtain ⟨α, hα, a, hcapx, _⟩ := blowup_hodge_cap_split V C r hr hrn x hx
    -- Step 2: By `hV`, `cap_V(α) = pcc_V(zV)` for some `zV`.
    obtain ⟨zV, hzV⟩ := LinearMap.mem_range.mp (hVcap α hα)
    -- Step 3: Lift `zV` along the surjective Chow pushforward `π_* : CH_2(X)_ℚ → CH_2(V)_ℚ`.
    obtain ⟨zX, hzX⟩ := chowGroup_map_rat_surjective ℂ π.left hSurj (2 : ℤ) zV
    -- Step 4: Write `pcc_X(zX) = cap_X(w)` for a Hodge `(2, 2)` class `w` on `X`.
    obtain ⟨w, hw, hcapw⟩ := exists_hodge_cap_eq_cycleClass X zX
    -- Step 5: Apply `blowup_hodge_cap_split` to `w`: `cap_X(w) = cap_X(π^* αw) + pcc_X(aw)`, `π_* pcc_X(aw) = 0`.
    obtain ⟨αw, _, aw, hcapw_split, hpush_aw⟩ := blowup_hodge_cap_split V C r hr hrn w hw
    -- Step 6: Push forward `cap_X(w) = cap_X(π^* αw) + pcc_X(aw)` to get `cap_V(αw) = cap_V(α)`.
    have hpush_lhs : homologyMap ℚ 4 (complexAnalytification.map π)
        (complexPointRationalCap X 4 2 (by decide)
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom w)) =
        complexPointRationalCap V 4 2 (by decide)
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint V)) 4).hom.hom α) := by
      have hpm := projectiveCycleClass_map X V π 2 zX
      change projectiveCycleClass V (2 : ℤ) _ =
        homologyMap ℚ 4 (complexAnalytification.map π) (projectiveCycleClass X (2 : ℤ) zX) at hpm
      rw [hcapw, ← hpm, hzX, hzV]
    have hpush_rhs : homologyMap ℚ 4 (complexAnalytification.map π)
        (complexPointRationalCap X 4 2 (by decide)
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom w)) =
        complexPointRationalCap V 4 2 (by decide)
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint V)) 4).hom.hom αw) := by
      have h1 : homologyMap ℚ 4 (complexAnalytification.map π)
          (complexPointRationalCap X 4 2 (by decide)
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom w)) =
          homologyMap ℚ 4 (complexAnalytification.map π)
            (complexPointRationalCap X 4 2 (by decide)
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom
                (cohomologyMap ℚ 4 (complexAnalytification.map π) αw)) +
              projectiveCycleClass X (2 : ℤ) aw) :=
        congrArg (homologyMap ℚ 4 (complexAnalytification.map π)) hcapw_split
      have hadd := (homologyMap ℚ 4 (complexAnalytification.map π)).map_add
        (complexPointRationalCap X 4 2 (by decide)
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom
            (cohomologyMap ℚ 4 (complexAnalytification.map π) αw)))
        (projectiveCycleClass X (2 : ℤ) aw)
      have h2 : homologyMap ℚ 4 (complexAnalytification.map π)
            (complexPointRationalCap X 4 2 (by decide)
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom
                (cohomologyMap ℚ 4 (complexAnalytification.map π) αw))) +
          homologyMap ℚ 4 (complexAnalytification.map π) (projectiveCycleClass X (2 : ℤ) aw) =
          homologyMap ℚ 4 (complexAnalytification.map π)
            (complexPointRationalCap X 4 2 (by decide)
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom
                (cohomologyMap ℚ 4 (complexAnalytification.map π) αw))) := by
        rw [hpush_aw, add_zero]
      have h3 : homologyMap ℚ 4 (complexAnalytification.map π)
          (complexPointRationalCap X 4 2 (by decide)
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom
              (cohomologyMap ℚ 4 (complexAnalytification.map π) αw))) =
          complexPointRationalCap V 4 2 (by decide)
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint V)) 4).hom.hom αw) := by
        have hnat : (cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom
            (cohomologyMap ℚ 4 (complexAnalytification.map π) αw) =
            (TopCat.singularCohomologyMap (complexAnalytification.map π) 4).hom
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint V)) 4).hom.hom αw) :=
          rationalCochainModelComparison_naturality 4 (complexAnalytification.map π) αw
        rw [hnat]
        exact complexPointRationalCap_push_pull_of_birational X V 4 π hBir 2 (by decide)
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint V)) 4).hom.hom αw)
      exact h1.trans (hadd.trans (h2.trans h3))
    have hcap_eq : complexPointRationalCap V 4 2 (by decide)
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint V)) 4).hom.hom αw) =
        complexPointRationalCap V 4 2 (by decide)
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint V)) 4).hom.hom α) :=
      hpush_rhs.symm.trans hpush_lhs
    -- Since `cap_V ∘ cochainModelComparison` is injective (Poincaré duality), `αw = α`.
    have hα_eq : αw = α := by
      have hpd := smoothProjectivePoincareDuality_eq_cap V 4 2 (by decide)
      have h1 : (cochainModelComparison ℚ (TopCat.of (ComplexPoint V)) 4).hom.hom αw =
          (cochainModelComparison ℚ (TopCat.of (ComplexPoint V)) 4).hom.hom α := by
        apply (smoothProjectivePoincareDuality V 4 2 (by decide)).symm.injective
        change (smoothProjectivePoincareDuality V 4 2 (by decide)).symm.toLinearMap _ =
          (smoothProjectivePoincareDuality V 4 2 (by decide)).symm.toLinearMap _
        rw [hpd]
        exact hcap_eq
      exact (cochainModelComparison ℚ (TopCat.of (ComplexPoint V)) 4).toLinearEquiv.injective h1
    -- Step 7: Combine `cap_X(π^* α) = pcc_X(zX - aw)` with `cap_X(x) = cap_X(π^* α) + pcc_X(a)`.
    refine LinearMap.mem_range.mpr ⟨zX - aw + a, ?_⟩
    rw [map_add, map_sub, hcapx, ← hα_eq, ← hcapw, hcapw_split]
    abel

end HodgeAtoms
