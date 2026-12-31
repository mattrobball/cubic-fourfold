module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import TauCeti.Topology.VectorBundle.EulerClass
public import Mathlib.Topology.Category.TopPair
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.Topology.VectorBundle.Pullback
import Mathlib.Topology.FiberBundle.Constructions

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

/-- The map of Thom pairs at stage 2 between the Borel associated line bundles of a
pullback bundle and of the original bundle, over the finite Borel model map: it is the
continuous total-space map sending a fibre vector unchanged over the mapped base point,
it commutes with the zero sections, and it identifies the fibre charts at corresponding
chart indices. -/
theorem borelAssociatedPullbackThomPairMap
    {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (L : Y' → Type) [addL : ∀ y, AddCommGroup (L y)]
    [moduleL : ∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y'), L y →L[ℂ] L (t • y))
    (h₁ : ∀ (y : Y') (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : Y') (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (ρP : ∀ (t : ℂˣ) (y : Y), ((⇑f) *ᵖ L) y →L[ℂ] ((⇑f) *ᵖ L) (t • y))
    (hHEqP : ∀ (t : ℂˣ) (y : Y) (v : ((⇑f) *ᵖ L) y), HEq (ρP t y v) (ρ t (f y) v))
    (hP₁ : ∀ (y : Y) (v : ((⇑f) *ᵖ L) y),
      (⟨(1 : ℂˣ) • y, ρP 1 y v⟩ : TotalSpace ℂ ((⇑f) *ᵖ L)) = ⟨y, v⟩)
    (hPₘ : ∀ (s t : ℂˣ) (y : Y) (v : ((⇑f) *ᵖ L) y),
      (⟨(s * t) • y, ρP (s * t) y v⟩ : TotalSpace ℂ ((⇑f) *ᵖ L)) =
        ⟨s • t • y, ρP s (t • y) (ρP t y v)⟩)
    (hPcont : Continuous (fun p : ℂˣ × TotalSpace ℂ ((⇑f) *ᵖ L) =>
      (⟨p.1 • p.2.1, ρP p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ ((⇑f) *ᵖ L)))) :
    let Z' := borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2
    let Z := @borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
      (fun y => moduleL (f y)) _ _ _
      (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont 2
    let Zr' := underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z'
    let Zr := underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z
    ∃ ΦThom : TauCeti.thomPair ℂ Zr.Fiber ⟶ TauCeti.thomPair ℂ Zr'.Fiber,
      Continuous (fun p : TotalSpace ℂ Zr.Fiber =>
        (⟨borelApproximationMap f hf 2 p.proj, p.snd⟩ : TotalSpace ℂ Zr'.Fiber)) ∧
      (∀ p : TotalSpace ℂ Zr.Fiber, TopPair.Hom.fst ΦThom p =
        (⟨borelApproximationMap f hf 2 p.proj, p.snd⟩ : TotalSpace ℂ Zr'.Fiber)) ∧
      (TauCeti.zeroSectionHom ℂ Zr.Fiber ≫ TopPair.Hom.fst ΦThom =
        borelApproximationMap f hf 2 ≫ TauCeti.zeroSectionHom ℂ Zr'.Fiber) ∧
      (∀ (a : Fin (2 + 1) × Y) (q : borelApproximation Y 2),
        q ∈ Z.baseSet a → ∀ v : ℂ,
          (((Zr').localTriv (a.1, f a.2)) ⟨borelApproximationMap f hf 2 q, v⟩).2 =
            (((Zr).localTriv a) ⟨q, v⟩).2) := by
  obtain ⟨hbaseSet, hcoordEq⟩ := borelAssociatedPullbackComparison f hf L ρ h₁ hₘ hcont
    ρP hHEqP hP₁ hPₘ hPcont 2
  dsimp only
  -- The two Borel associated cores and their underlying real cores.
  set Z' := borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2 with hZ'def
  set Z := @borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
    (fun y => moduleL (f y)) _ _ _
    (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont 2 with hZdef
  set Zr' := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z' with hZr'def
  set Zr := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z with hZrdef
  set φc : C(borelApproximation Y 2, borelApproximation Y' 2) :=
    TopCat.Hom.equivContinuousMap _ _ (borelApproximationMap f hf 2) with hφcdef
  have hφhom : TopCat.ofHom φc = borelApproximationMap f hf 2 := by
    rw [hφcdef, ← TopCat.Hom.equivContinuousMap_symm_apply, Equiv.symm_apply_apply]
  have hφcont : Continuous φc := φc.continuous
  have hφapply : ∀ q : borelApproximation Y 2, φc q = borelApproximationMap f hf 2 q :=
    fun q => rfl
  -- Formula for the preferred chart index of a Borel associated core.
  have formula_indexAt : ∀ {W : Type} [TopologicalSpace W] [MulAction ℂˣ W]
      [ContinuousSMul ℂˣ W]
      (M : W → Type) [∀ w, AddCommGroup (M w)] [∀ w, Module ℂ (M w)]
      [∀ w, TopologicalSpace (M w)] [TopologicalSpace (TotalSpace ℂ M)] [FiberBundle ℂ M]
      [VectorBundle ℂ ℂ M]
      (σ : ∀ (t : ℂˣ) (w : W), M w →L[ℂ] M (t • w))
      (σ₁ : ∀ (w : W) (v : M w), (⟨(1 : ℂˣ) • w, σ 1 w v⟩ : TotalSpace ℂ M) = ⟨w, v⟩)
      (σₘ : ∀ (s t : ℂˣ) (w : W) (v : M w),
        (⟨(s * t) • w, σ (s * t) w v⟩ : TotalSpace ℂ M) =
          ⟨s • t • w, σ s (t • w) (σ t w v)⟩)
      (σcont : Continuous (fun p : ℂˣ × TotalSpace ℂ M =>
        (⟨p.1 • p.2.1, σ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ M)))
      (q : borelApproximation W 2),
      (borelAssociatedLineBundle W M σ σ₁ σₘ σcont 2).indexAt q =
        (Classical.epsilon (fun i => (Quotient.out q).1.val i ≠ 0),
          (if h : (Quotient.out q).1.val
              (Classical.epsilon (fun i => (Quotient.out q).1.val i ≠ 0)) ≠ 0
            then Units.mk0 _ h else 1)⁻¹ • (Quotient.out q).2) := by
    intro W _ _ _ M _ _ _ _ _ _ σ σ₁ σₘ σcont q
    rfl
  have hinvL := (borelLineBundle_coreAxioms Y' L ρ h₁ hₘ hcont 2).2.2.2.2.2
  have hFq : ∀ q : borelApproximation Y 2,
      borelApproximationMap f hf 2 q =
        (Quotient.mk _ ((Quotient.out q).1, f (Quotient.out q).2) :
          borelApproximation Y' 2) := by
    intro q
    conv_lhs => rw [← Quotient.out_eq q]
    exact borelApproximationMap_mk f hf 2 (Quotient.out q).1 (Quotient.out q).2
  -- Preferred chart indices correspond under the Borel map.
  have hindex : ∀ q : borelApproximation Y 2,
      Z'.indexAt (φc q) = ((Z.indexAt q).1, f (Z.indexAt q).2) := by
    intro q
    have hmk : (Quotient.mk _ (Quotient.out (φc q)) : borelApproximation Y' 2) =
        Quotient.mk _ ((Quotient.out q).1, f (Quotient.out q).2) :=
      (Quotient.out_eq _).trans ((hφapply q).trans (hFq q))
    have hidx := (hinvL (Quotient.out (φc q)) ((Quotient.out q).1, f (Quotient.out q).2) hmk).2.1
    rw [hZ'def, hZdef, formula_indexAt L ρ h₁ hₘ hcont (φc q),
      @formula_indexAt Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
        (fun y => moduleL (f y)) _ _ _
        (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont q]
    refine hidx.trans (Prod.ext rfl ?_)
    exact (hf _ _).symm
  -- Chart coordinates of the two associated bundles agree along the Borel map.
  have hchart_eq : ∀ (a : Fin (2 + 1) × Y) (q : borelApproximation Y 2)
      (hq : q ∈ Z.baseSet a) (v : ℂ),
      ((Zr'.localTriv (a.1, f a.2)) ⟨φc q, v⟩).2 = ((Zr.localTriv a) ⟨q, v⟩).2 := by
    intro a q hq v
    have hq' : φc q ∈ Z'.baseSet (a.1, f a.2) := by
      have h := hq
      rw [hbaseSet a] at h
      exact h
    simp only [VectorBundleCore.localTriv_apply]
    show Z'.coordChange (Z'.indexAt (φc q)) (a.1, f a.2) (φc q) v =
      Z.coordChange (Z.indexAt q) a q v
    rw [hindex q, hφapply q, hcoordEq (Z.indexAt q) a q (Z.mem_baseSet_at q) hq]
  -- The total-space pullback map between the associated bundles.
  let Φ : TotalSpace ℂ Zr.Fiber → TotalSpace ℂ Zr'.Fiber :=
    fun p => ⟨φc p.proj, p.snd⟩
  have hΦcont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨?_, ?_⟩
    · exact (hφcont.comp Zr.continuous_proj).continuousAt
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
      have htriv : trivializationAt ℂ Zr'.Fiber (Φ p).proj =
          Zr'.localTriv (Z'.indexAt (φc p.proj)) := by
        show trivializationAt ℂ Zr'.Fiber (φc p.proj) = _
        rw [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def]
        rfl
      rw [htriv, hindex p.proj]
      exact (hchart_eq (Z.indexAt p.proj) q.proj hq q.snd).symm
  -- Its induced map of Thom pairs.
  let ΦThom : TauCeti.thomPair ℂ Zr.Fiber ⟶ TauCeti.thomPair ℂ Zr'.Fiber :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨Φ, hΦcont⟩) (by
      intro p hp
      have hpne : p.snd ≠ 0 := TauCeti.mem_zeroSectionCompl.1 hp
      exact TauCeti.mem_zeroSectionCompl.2 hpne)
  have hΦThom_fst : ∀ p : TotalSpace ℂ Zr.Fiber, TopPair.Hom.fst ΦThom p = Φ p :=
    fun p => TopPair.ofSubsetMap_fst_apply _ _ _
  have hzero : TauCeti.zeroSectionHom ℂ Zr.Fiber ≫ TopPair.Hom.fst ΦThom =
      TopCat.ofHom φc ≫ TauCeti.zeroSectionHom ℂ Zr'.Fiber := by
    refine TopCat.ext fun b => ?_
    simp only [ConcreteCategory.comp_apply]
    rw [TauCeti.zeroSectionHom_apply ℂ Zr.Fiber b,
      TauCeti.zeroSectionHom_apply ℂ Zr'.Fiber ((TopCat.ofHom φc) b)]
    exact hΦThom_fst _
  refine ⟨ΦThom, hΦcont, fun p => hΦThom_fst p, ?_, fun a q hq v => hchart_eq a q hq v⟩
  rw [← hφhom]
  exact hzero

end HodgeAtoms
