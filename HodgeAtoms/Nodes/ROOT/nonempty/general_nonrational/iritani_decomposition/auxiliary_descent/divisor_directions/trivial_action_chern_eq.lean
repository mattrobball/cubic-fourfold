module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import HodgeAtoms.Nodes.«def».«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.smooth_section_identification.concept_underlying_real_smooth_vector_bundle
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.trivial_borel_comparison
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.Core.Basic

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

/-- For a trivial `ℂˣ`-action on `Y` and a fibrewise trivial lift `ρ` on a line bundle `L`, the
equivariant first Chern class of `L` is the pullback of the ordinary complex first Chern class
(Euler class of the complex-orientation Thom class of the point-indexed core of `L`) along the
finite-model projection `E_2 ×_T Y → Y`. -/
@[blueprint "trivial_action_equivariant_chern_eq"]
theorem trivial_action_equivariant_chern_eq
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρtriv : ∀ (t : ℂˣ) (y : Y) (v : L y), HEq (ρ t y v) v)
    (hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    equivariantFirstChernClass Y L ρ hρ_one hρ_mul hρ_cont =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelProjection Y htriv 2) 2).hom
        (-(Complex.finrank_real_complex ▸
          (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
            (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (TauCeti.pointIndexedCore ℂ ℂ L)).Fiber
            (Module.finrank ℝ ℂ)).hom
            (Classical.choose
              (complexCoeffOrientationThomClass_exists_unique
                (TauCeti.pointIndexedCore ℂ ℂ L)).exists) :
          (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) 2)) := by
  obtain ⟨hbaseSet, hcoordEq⟩ := borelAssociatedLineBundle_trivialAction_comparison
    htriv L ρ hρtriv hρ_one hρ_mul hρ_cont 2
  set Z := borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2 with hZdef
  set Zr := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z with hZrdef
  set Lc := TauCeti.pointIndexedCore ℂ ℂ L with hLcdef
  set Lr := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Lc with hLrdef
  set projf : borelApproximation Y 2 ⟶ TopCat.of Y := finiteModelProjection Y htriv 2 with hprojfdef
  set projc : C(borelApproximation Y 2, Y) :=
    TopCat.Hom.equivContinuousMap _ _ projf with hprojcdef
  have hprojc_apply : ∀ q : borelApproximation Y 2, projc q = projf q := fun q => rfl
  have hprojcont : Continuous projc := projc.continuous
  have hproj_apply : ∀ q : borelApproximation Y 2, projf q = (Quotient.out q).2 := by
    intro q
    show finiteModelProjection Y htriv 2 q = (Quotient.out q).2
    conv_lhs => rw [← Quotient.out_eq q]
    change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
        (Quotient.mk (MulAction.orbitRel ℂˣ _) (Quotient.out q)) = (Quotient.out q).2
    rw [TauCeti.MulAction.orbitRelQuotientLift_mk]
  have hindex2 : ∀ q : borelApproximation Y 2, (Z.indexAt q).2 = projf q := by
    intro q
    rw [hproj_apply q]
    show ((if h : (Quotient.out q).1.val
        (Classical.epsilon (fun i => (Quotient.out q).1.val i ≠ 0)) ≠ 0
      then Units.mk0 _ h else 1)⁻¹ • (Quotient.out q).2) = (Quotient.out q).2
    exact htriv _ _
  have hLrindex : ∀ y : Y, Lr.indexAt y = y := by
    intro y
    show Lc.indexAt y = y
    exact TauCeti.pointIndexedCore_indexAt ℂ ℂ L y
  -- Chart coordinates of the associated bundle and of `L` agree over the projection.
  have hchart_eq : ∀ (a : Fin (2 + 1) × Y) (q : borelApproximation Y 2)
      (hq : q ∈ Z.baseSet a) (v : ℂ),
      ((Lr.localTriv a.2) ⟨projf q, v⟩).2 = ((Zr.localTriv a) ⟨q, v⟩).2 := by
    intro a q hq v
    have hq2 : projf q ∈ (trivializationAt ℂ L a.2).baseSet :=
      ((hbaseSet a q).mp hq).2
    have hq1 : projf q ∈ (trivializationAt ℂ L (projf q)).baseSet :=
      mem_baseSet_trivializationAt ℂ L _
    have hex : ∃ i, (Quotient.out q).1.val i ≠ 0 := by
      by_contra h
      push Not at h
      exact (Quotient.out q).1.property (funext h)
    have ha0 : (Quotient.out q).1.val (Z.indexAt q).1 ≠ 0 :=
      Classical.epsilon_spec hex
    have ha1 : (Quotient.out q).1.val a.1 ≠ 0 := ((hbaseSet a q).mp hq).1
    have hcoord := hcoordEq (Z.indexAt q) a q ha0 ha1
    rw [hindex2 q] at hcoord
    simp only [VectorBundleCore.localTriv_apply, hLrindex]
    show Lr.coordChange (projf q) a.2 (projf q) v = Z.coordChange (Z.indexAt q) a q v
    rw [hcoord]
    simp only [ContinuousLinearMap.comp_apply]
    have hleft : Lr.coordChange (projf q) a.2 (projf q) v =
        ((trivializationAt ℂ L a.2) ⟨projf q,
          (trivializationAt ℂ L (projf q)).symm (projf q) v⟩).2 := by
      show Lc.coordChange (projf q) a.2 (projf q) v = _
      rw [hLcdef, TauCeti.pointIndexedCore_coordChange]
      exact Bundle.Trivialization.coordChangeL_apply _ _ ⟨hq1, hq2⟩ v
    rw [hleft]
    have hclm : (trivializationAt ℂ L a.2).continuousLinearMapAt ℂ (projf q)
        ((trivializationAt ℂ L (projf q)).symmL ℂ (projf q) v) =
        ((trivializationAt ℂ L a.2) ⟨projf q,
          (trivializationAt ℂ L (projf q)).symmL ℂ (projf q) v⟩).2 :=
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hq2 _
    rw [hclm]
    have hpair : (⟨projf q, (trivializationAt ℂ L (projf q)).symm (projf q) v⟩ :
        TotalSpace ℂ L) =
        ⟨projf q, (trivializationAt ℂ L (projf q)).symmL ℂ (projf q) v⟩ := by
      have hsymm : (trivializationAt ℂ L (projf q)).symmL ℂ (projf q) v =
          (trivializationAt ℂ L (projf q)).symm (projf q) v :=
        Bundle.Trivialization.symmL_apply _ hq1 _
      rw [hsymm]
    rw [hpair]
  -- The total-space map over the projection.
  let Φ : TotalSpace ℂ Zr.Fiber → TotalSpace ℂ Lr.Fiber :=
    fun p => ⟨projc p.proj, p.snd⟩
  have hΦapply : ∀ p : TotalSpace ℂ Zr.Fiber, Φ p = ⟨projf p.proj, p.snd⟩ :=
    fun p => rfl
  have hΦcont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨?_, ?_⟩
    · exact (hprojcont.comp Zr.continuous_proj).continuousAt
    · have hcont2 : ContinuousAt
          (fun q : TotalSpace ℂ Zr.Fiber => ((Zr.localTriv (Z.indexAt p.proj)) q).2) p := by
        have hp : p ∈ (Zr.localTriv (Z.indexAt p.proj)).source := by
          rw [VectorBundleCore.mem_localTriv_source]
          exact Zr.mem_baseSet_at _
        exact ((Zr.localTriv (Z.indexAt p.proj)).continuousOn.continuousAt
          ((Zr.localTriv (Z.indexAt p.proj)).open_source.mem_nhds hp)).snd
      refine hcont2.congr ?_
      have hmem : {q : TotalSpace ℂ Zr.Fiber | q.proj ∈ Z.baseSet (Z.indexAt p.proj)} ∈
          nhds p :=
        Zr.continuous_proj.continuousAt.preimage_mem_nhds
          ((Z.isOpen_baseSet _).mem_nhds (Z.mem_baseSet_at _))
      refine Filter.eventually_of_mem hmem (fun q hq => ?_)
      have htriv' : trivializationAt ℂ Lr.Fiber (Φ p).proj =
          Lr.localTriv (Lr.indexAt (Φ p).proj) := by
        show trivializationAt ℂ Lr.Fiber (projc p.proj) = _
        rw [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def]
      rw [htriv', hLrindex]
      show ((Zr.localTriv (Z.indexAt p.proj)) q).2 =
        ((Lr.localTriv (projf p.proj)) (Φ q)).2
      rw [hΦapply q, ← hindex2 p.proj]
      exact (hchart_eq (Z.indexAt p.proj) q.proj hq q.snd).symm
  -- Its induced map of Thom pairs.
  let ΦThom : TauCeti.thomPair ℂ Zr.Fiber ⟶ TauCeti.thomPair ℂ Lr.Fiber :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨Φ, hΦcont⟩) (by
      intro p hp
      have hpne : p.snd ≠ 0 := TauCeti.mem_zeroSectionCompl.1 hp
      exact TauCeti.mem_zeroSectionCompl.2 hpne)
  have hΦfst : ∀ p : TotalSpace ℂ Zr.Fiber, TopPair.Hom.fst ΦThom p = Φ p :=
    fun p => TopPair.ofSubsetMap_fst_apply _ _ _
  have hzero : TauCeti.zeroSectionHom ℂ Zr.Fiber ≫ TopPair.Hom.fst ΦThom =
      projf ≫ TauCeti.zeroSectionHom ℂ Lr.Fiber := by
    refine TopCat.ext fun b => ?_
    simp only [ConcreteCategory.comp_apply]
    rw [TauCeti.zeroSectionHom_apply ℂ Zr.Fiber b,
      TauCeti.zeroSectionHom_apply ℂ Lr.Fiber (projf b)]
    exact hΦfst _
  -- The chosen Thom classes.
  obtain ⟨u', hu', huniq'⟩ := complexCoeffOrientationThomClass_exists_unique Lc
  obtain ⟨u, _hu, huniq⟩ := complexCoeffOrientationThomClass_exists_unique Z
  have hψ : ∀ q : borelApproximation Y 2,
      TauCeti.fiberThomPairMap ℂ Zr.Fiber q ≫ ΦThom =
        (Iso.refl (TopPair.ofSubset (X := TopCat.of (Zr.Fiber q))
          ({0}ᶜ : Set (Zr.Fiber q)))).hom ≫
          TauCeti.fiberThomPairMap ℂ Lr.Fiber (projf q) := by
    intro q
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v => ?_)
    change (TopPair.Hom.fst ΦThom)
        ((TopPair.Hom.fst (TauCeti.fiberThomPairMap ℂ Zr.Fiber q)) v) =
      (TopPair.Hom.fst ((Iso.refl (TopPair.ofSubset (X := TopCat.of (Zr.Fiber q))
          ({0}ᶜ : Set (Zr.Fiber q)))).hom ≫
          TauCeti.fiberThomPairMap ℂ Lr.Fiber (projf q))) v
    rw [TauCeti.fiberThomPairMap_fst_apply ℂ Zr.Fiber q v, hΦfst]
    exact (TauCeti.fiberThomPairMap_fst_apply ℂ Lr.Fiber (projf q) v).symm
  have hThom_pull : TauCeti.IsThomClass ℂ Zr.Fiber
      (TopPair.singularCohomologyMap ΦThom (Module.finrank ℝ ℂ) u') :=
    hu'.1.singularCohomologyMap ΦThom (fun q => projf q)
      (fun q => Iso.refl (TopPair.ofSubset (X := TopCat.of (Zr.Fiber q))
        ({0}ᶜ : Set (Zr.Fiber q)))) hψ
  have hΦu : TopPair.singularCohomologyMap ΦThom (Module.finrank ℝ ℂ) u' = u := by
    refine huniq _ ⟨hThom_pull, fun i q hq => ?_⟩
    have hq' : projf q ∈ Lc.baseSet i.2 := by
      show projf q ∈ ((TauCeti.pointIndexedCore ℂ ℂ L).localTriv i.2).baseSet
      rw [TauCeti.pointIndexedCore_localTriv_baseSet]
      exact ((hbaseSet i q).mp hq).2
    have step1 := (TopPair.singularCohomologyMap_comp_apply
      (TauCeti.fiberThomPairMap ℂ Zr.Fiber q) ΦThom (Module.finrank ℝ ℂ) u').symm
    rw [hψ q] at step1
    have step2 := TopPair.singularCohomologyMap_comp_apply
      (Iso.refl (TopPair.ofSubset (X := TopCat.of (Zr.Fiber q))
        ({0}ᶜ : Set (Zr.Fiber q)))).hom
      (TauCeti.fiberThomPairMap ℂ Lr.Fiber (projf q)) (Module.finrank ℝ ℂ) u'
    rw [step2] at step1
    simp only [Iso.refl_hom, TopPair.singularCohomologyMap_id,
      ConcreteCategory.id_apply] at step1
    refine step1.trans ((hu'.2 i.2 (projf q) hq').trans ?_)
    congr 3
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v => ?_)
    erw [TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply, TopCat.ofHom_apply,
      TopCat.ofHom_apply]
    show (((Lr.localTriv i.2).continuousLinearEquivAt ℝ (projf q) hq')) v =
      (((Zr.localTriv i).continuousLinearEquivAt ℝ q hq)) v
    exact hchart_eq i q hq v
  have heuler_nat := @TauCeti.eulerClass_naturality _ _ _ _ (ModuleCat.of ℂ ℂ) ℂ _ _
    (ModuleCat.of ℂ ℂ) _ _ ℂ _ _ _ _ _ _ _ (VectorBundleCore.fiberBundle _)
    (VectorBundleCore.vectorBundle _) _ _ ℂ _ _ _ _ _ _ _
    (VectorBundleCore.fiberBundle _) (VectorBundleCore.vectorBundle _)
    ΦThom projf hzero (Module.finrank ℝ ℂ)
  have heuler : ConcreteCategory.hom
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          Zr.Fiber (Module.finrank ℝ ℂ)) u =
      ConcreteCategory.hom (TopCat.singularCohomologyMap projf (Module.finrank ℝ ℂ))
        (ConcreteCategory.hom
          (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
            Lr.Fiber (Module.finrank ℝ ℂ)) u') := by
    calc ConcreteCategory.hom
          (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
            Zr.Fiber (Module.finrank ℝ ℂ)) u
        = ConcreteCategory.hom
          (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
            Zr.Fiber (Module.finrank ℝ ℂ))
          (ConcreteCategory.hom (TopPair.singularCohomologyMap ΦThom
            (Module.finrank ℝ ℂ)) u') := by
          rw [hΦu]
      _ = ConcreteCategory.hom (TopPair.singularCohomologyMap ΦThom
            (Module.finrank ℝ ℂ) ≫
            TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
            Zr.Fiber (Module.finrank ℝ ℂ)) u' :=
          (ConcreteCategory.comp_apply _ _ _).symm
      _ = ConcreteCategory.hom
            (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
            Lr.Fiber (Module.finrank ℝ ℂ) ≫
            TopCat.singularCohomologyMap projf (Module.finrank ℝ ℂ)) u' := by
          rw [heuler_nat]
      _ = ConcreteCategory.hom (TopCat.singularCohomologyMap projf
            (Module.finrank ℝ ℂ))
          (ConcreteCategory.hom
            (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
              Lr.Fiber (Module.finrank ℝ ℂ)) u') :=
          ConcreteCategory.comp_apply _ _ _
  -- Casts.
  have hcast_eq : ∀ {W : Type} [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
      {n : ℕ} (h : n = 2)
      (x : (borelApproximation W 2).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      (h ▸ x : ↥(borelCohomology (ModuleCat.of ℂ ℂ) W 2)) =
        cast (congrArg (fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ) W k)) h)
          (cast (congrArg (fun k => ↥((borelApproximation W k).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) h).symm x) := by
    intro W _ _ _ n h x
    subst h
    rfl
  have hcast_eq_ord : ∀ {n : ℕ} (h : n = 2)
      (x : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n),
      (h ▸ x : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) 2) =
        cast (congrArg (fun k => ↥((TopCat.of Y).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) h) x := by
    intro n h x
    subst h
    rfl
  have hcast_map : ∀ {n : ℕ} (h : n = 2)
      (x : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n),
      ConcreteCategory.hom (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) projf 2)
          (cast (congrArg (fun k => ↥((TopCat.of Y).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) h) x) =
        cast (congrArg (fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y k)) h)
          (cast (congrArg (fun k => ↥((borelApproximation Y k).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) h).symm
            (ConcreteCategory.hom (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
              (k := ℂ) (M := ModuleCat.of ℂ ℂ) projf n) x)) := by
    intro n h x
    subst h
    rfl
  have hchoose : Classical.choose (complexCoeffOrientationThomClass_exists_unique
        (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2)).exists = u :=
    huniq _ (Classical.choose_spec
      (complexCoeffOrientationThomClass_exists_unique
        (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2)).exists)
  have hchoose' : Classical.choose (complexCoeffOrientationThomClass_exists_unique
        (TauCeti.pointIndexedCore ℂ ℂ L)).exists = u' :=
    huniq' _ (Classical.choose_spec
      (complexCoeffOrientationThomClass_exists_unique
        (TauCeti.pointIndexedCore ℂ ℂ L)).exists)
  rw [equivariantFirstChernClass_eq_neg_eulerClass_choose Y L ρ hρ_one hρ_mul hρ_cont,
    hchoose, hchoose']
  refine Eq.trans ?_ (map_neg _ _).symm
  refine congrArg Neg.neg ?_
  rw [hcast_eq Complex.finrank_real_complex, hcast_eq_ord Complex.finrank_real_complex]
  erw [hcast_map Complex.finrank_real_complex]
  congr 1
  congr 1

end HodgeAtoms
