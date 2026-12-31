module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild1
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.Topology.VectorBundle.Pullback
import Mathlib.Topology.FiberBundle.Constructions

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

/-- Comparison of the Borel associated line bundle of a pullback bundle with the pullback
of the Borel associated line bundle along the finite Borel model map: chart domains are
preimages of chart domains under `[e, y] ↦ [e, f y]` (with the centre mapped along `f`), and
on overlaps the coordinate changes agree. -/
theorem borelAssociatedPullbackComparison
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
      (⟨p.1 • p.2.1, ρP p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ ((⇑f) *ᵖ L))))
    (k : ℕ) :
    (∀ a : Fin (k + 1) × Y,
      (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y)) (fun y => moduleL (f y)) _ _ _ (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont k).baseSet a =
        ⇑(borelApproximationMap f hf k) ⁻¹'
          (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont k).baseSet (a.1, f a.2)) ∧
    (∀ (a b : Fin (k + 1) × Y) (q : borelApproximation Y k),
      q ∈ (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y)) (fun y => moduleL (f y)) _ _ _ (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont k).baseSet a →
      q ∈ (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y)) (fun y => moduleL (f y)) _ _ _ (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont k).baseSet b →
      (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont k).coordChange (a.1, f a.2) (b.1, f b.2)
          (borelApproximationMap f hf k q) =
        (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y)) (fun y => moduleL (f y)) _ _ _ (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont k).coordChange a b q) := by
  let uOf : Fin (k + 1) → (Fin (k + 1) → ℂ) → ℂˣ := fun i e =>
    if h : e i ≠ 0 then Units.mk0 (e i) h else 1
  have formula_base : ∀ {W : Type} [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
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
      (a : Fin (k + 1) × W) (q : borelApproximation W k),
      q ∈ (borelAssociatedLineBundle W M σ σ₁ σₘ σcont k).baseSet a ↔
        (Quotient.out q).1.val a.1 ≠ 0 ∧
          (uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2 ∈
            (trivializationAt ℂ M a.2).baseSet := by
    intro W _ _ _ M _ _ _ _ _ _ σ σ₁ σₘ σcont a q
    dsimp [borelAssociatedLineBundle, uOf]
    conv_lhs => rw [← Quotient.out_eq q]
    exact Iff.rfl
  have formula_coord : ∀ {W : Type} [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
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
      (a b : Fin (k + 1) × W) (q : borelApproximation W k)
      (ha : (Quotient.out q).1.val a.1 ≠ 0) (hb : (Quotient.out q).1.val b.1 ≠ 0),
      (borelAssociatedLineBundle W M σ σ₁ σₘ σcont k).coordChange a b q =
        (trivializationAt ℂ M b.2).continuousLinearMapAt ℂ
            ((uOf a.1 (Quotient.out q).1.val * (uOf b.1 (Quotient.out q).1.val)⁻¹) •
              ((uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2))
          ∘L σ (uOf a.1 (Quotient.out q).1.val * (uOf b.1 (Quotient.out q).1.val)⁻¹)
              ((uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2)
          ∘L (trivializationAt ℂ M a.2).symmL ℂ
              ((uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2) := by
    intro W _ _ _ M _ _ _ _ _ _ σ σ₁ σₘ σcont a b q ha hb
    apply ContinuousLinearMap.ext
    intro v
    dsimp [borelAssociatedLineBundle, uOf]
    conv_lhs => rw [← Quotient.out_eq q]
    simp [ha, hb]
  have htriv : ∀ z : Y, trivializationAt ℂ ((⇑f) *ᵖ L) z =
      (trivializationAt ℂ L (f z)).pullback f :=
    fun z => FiberBundle.pullback_trivializationAt' f z
  have hFq : ∀ q : borelApproximation Y k,
      borelApproximationMap f hf k q =
        (Quotient.mk _ ((Quotient.out q).1, f (Quotient.out q).2) :
          borelApproximation Y' k) := by
    intro q
    conv_lhs => rw [← Quotient.out_eq q]
    exact borelApproximationMap_mk f hf k (Quotient.out q).1 (Quotient.out q).2
  have hinvL := (borelLineBundle_coreAxioms Y' L ρ h₁ hₘ hcont k).2.2.2.2.2
  have hquot : ∀ q : borelApproximation Y k,
      (Quotient.mk _ (Quotient.out (borelApproximationMap f hf k q)) :
        borelApproximation Y' k) =
        Quotient.mk _ ((Quotient.out q).1, f (Quotient.out q).2) := by
    intro q
    exact (Quotient.out_eq _).trans (hFq q)
  have hbaseP : ∀ (a : Fin (k + 1) × Y) (q : borelApproximation Y k),
      q ∈ (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
          (fun y => moduleL (f y)) _ _ _
          (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont k).baseSet a ↔
        (Quotient.out q).1.val a.1 ≠ 0 ∧
          (uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2 ∈
            (trivializationAt ℂ ((⇑f) *ᵖ L) a.2).baseSet :=
    fun a q => @formula_base Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
      (fun y => moduleL (f y)) _ _ _
      (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont a q
  have hbaseSet : ∀ a : Fin (k + 1) × Y,
      (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
          (fun y => moduleL (f y)) _ _ _
          (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont k).baseSet a =
        ⇑(borelApproximationMap f hf k) ⁻¹'
          (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont k).baseSet (a.1, f a.2) := by
    intro a
    ext q
    rw [hbaseP a q]
    change _ ↔ borelApproximationMap f hf k q ∈
      (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont k).baseSet (a.1, f a.2)
    rw [formula_base L ρ h₁ hₘ hcont (a.1, f a.2) (borelApproximationMap f hf k q)]
    have hmem : ∀ q : borelApproximation Y k,
        ((Quotient.out (borelApproximationMap f hf k q)).1.val a.1 ≠ 0 ∧
          (uOf a.1 (Quotient.out (borelApproximationMap f hf k q)).1.val)⁻¹ •
            (Quotient.out (borelApproximationMap f hf k q)).2 ∈
            (trivializationAt ℂ L (f a.2)).baseSet) ↔
          ((Quotient.out q).1.val a.1 ≠ 0 ∧
            (uOf a.1 (Quotient.out q).1.val)⁻¹ • f (Quotient.out q).2 ∈
            (trivializationAt ℂ L (f a.2)).baseSet) := by
      intro q
      exact (hinvL (Quotient.out (borelApproximationMap f hf k q))
        ((Quotient.out q).1, f (Quotient.out q).2) (hquot q)).1 (a.1, f a.2)
    rw [hmem q, htriv a.2, Bundle.Trivialization.pullback_baseSet]
    simp only [Set.mem_preimage, hf]
  have hcong_symm : ∀ {z₁ z₂ : Y'} (hzz : z₁ = z₂)
      (t : Bundle.Trivialization ℂ (π ℂ L)) [Bundle.Trivialization.IsLinear ℂ t] (w : ℂ),
      HEq (t.symmL ℂ z₁ w) (t.symmL ℂ z₂ w) := by
    intro z₁ z₂ hzz t _ w
    subst hzz
    exact HEq.rfl
  have hcong_rho : ∀ {z₁ z₂ : Y'} (hzz : z₁ = z₂) (r : ℂˣ) (u : L z₁) (u' : L z₂),
      HEq u u' → HEq (ρ r z₁ u) (ρ r z₂ u') := by
    intro z₁ z₂ hzz r u u' huu
    subst hzz
    rw [eq_of_heq huu]
  have hcong_clm : ∀ {z₁ z₂ : Y'} (hzz : z₁ = z₂)
      (t : Bundle.Trivialization ℂ (π ℂ L)) [Bundle.Trivialization.IsLinear ℂ t]
      (u : L z₁) (u' : L z₂),
      HEq u u' → t.continuousLinearMapAt ℂ z₁ u = t.continuousLinearMapAt ℂ z₂ u' := by
    intro z₁ z₂ hzz t _ u u' huu
    subst hzz
    rw [eq_of_heq huu]
  refine ⟨hbaseSet, fun a b q ha hb => ?_⟩
  have ha0 := ((hbaseP a q).mp ha).1
  have hb0 := ((hbaseP b q).mp hb).1
  have haL : borelApproximationMap f hf k q ∈
      (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont k).baseSet (a.1, f a.2) := by
    have h := hbaseSet a
    rw [h] at ha
    exact ha
  have hbL : borelApproximationMap f hf k q ∈
      (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont k).baseSet (b.1, f b.2) := by
    have h := hbaseSet b
    rw [h] at hb
    exact hb
  have ha0L := ((formula_base L ρ h₁ hₘ hcont (a.1, f a.2)
    (borelApproximationMap f hf k q)).mp haL).1
  have hb0L := ((formula_base L ρ h₁ hₘ hcont (b.1, f b.2)
    (borelApproximationMap f hf k q)).mp hbL).1
  have hcoordP := @formula_coord Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
    (fun y => moduleL (f y)) _ _ _
    (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont a b q ha0 hb0
  have hcoordL := formula_coord L ρ h₁ hₘ hcont (a.1, f a.2) (b.1, f b.2)
    (borelApproximationMap f hf k q) ha0L hb0L
  rw [hcoordL, hcoordP]
  have hcoordInv :
      ((trivializationAt ℂ L (f b.2)).continuousLinearMapAt ℂ
          ((uOf a.1 (Quotient.out (borelApproximationMap f hf k q)).1.val *
              (uOf b.1 (Quotient.out (borelApproximationMap f hf k q)).1.val)⁻¹) •
            ((uOf a.1 (Quotient.out (borelApproximationMap f hf k q)).1.val)⁻¹ •
              (Quotient.out (borelApproximationMap f hf k q)).2))
        ∘L ρ (uOf a.1 (Quotient.out (borelApproximationMap f hf k q)).1.val *
            (uOf b.1 (Quotient.out (borelApproximationMap f hf k q)).1.val)⁻¹)
            ((uOf a.1 (Quotient.out (borelApproximationMap f hf k q)).1.val)⁻¹ •
              (Quotient.out (borelApproximationMap f hf k q)).2)
        ∘L (trivializationAt ℂ L (f a.2)).symmL ℂ
            ((uOf a.1 (Quotient.out (borelApproximationMap f hf k q)).1.val)⁻¹ •
              (Quotient.out (borelApproximationMap f hf k q)).2)) =
      ((trivializationAt ℂ L (f b.2)).continuousLinearMapAt ℂ
          ((uOf a.1 (Quotient.out q).1.val * (uOf b.1 (Quotient.out q).1.val)⁻¹) •
            ((uOf a.1 (Quotient.out q).1.val)⁻¹ • f (Quotient.out q).2))
        ∘L ρ (uOf a.1 (Quotient.out q).1.val * (uOf b.1 (Quotient.out q).1.val)⁻¹)
            ((uOf a.1 (Quotient.out q).1.val)⁻¹ • f (Quotient.out q).2)
        ∘L (trivializationAt ℂ L (f a.2)).symmL ℂ
            ((uOf a.1 (Quotient.out q).1.val)⁻¹ • f (Quotient.out q).2)) :=
    (hinvL (Quotient.out (borelApproximationMap f hf k q))
      ((Quotient.out q).1, f (Quotient.out q).2) (hquot q)).2.2.2 (a.1, f a.2) (b.1, f b.2)
      ha0L hb0L
  rw [hcoordInv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply]
  have hw : HEq ((trivializationAt ℂ ((⇑f) *ᵖ L) a.2).symmL ℂ
        ((uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2) v)
      ((trivializationAt ℂ L (f a.2)).symmL ℂ
        ((uOf a.1 (Quotient.out q).1.val)⁻¹ • f (Quotient.out q).2) v) := by
    simp only [htriv a.2, Bundle.Trivialization.pullback_symmL_apply]
    exact hcong_symm (hf (uOf a.1 (Quotient.out q).1.val)⁻¹ (Quotient.out q).2) _ v
  have hρstep : HEq (ρP (uOf a.1 (Quotient.out q).1.val * (uOf b.1 (Quotient.out q).1.val)⁻¹)
        ((uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2)
        ((trivializationAt ℂ ((⇑f) *ᵖ L) a.2).symmL ℂ
          ((uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2) v))
      (ρ (uOf a.1 (Quotient.out q).1.val * (uOf b.1 (Quotient.out q).1.val)⁻¹)
        ((uOf a.1 (Quotient.out q).1.val)⁻¹ • f (Quotient.out q).2)
        ((trivializationAt ℂ L (f a.2)).symmL ℂ
          ((uOf a.1 (Quotient.out q).1.val)⁻¹ • f (Quotient.out q).2) v)) :=
    (hHEqP _ _ _).trans (hcong_rho (hf (uOf a.1 (Quotient.out q).1.val)⁻¹
      (Quotient.out q).2) _ _ _ hw)
  simp only [htriv b.2, Bundle.Trivialization.continuousLinearMapAt_pullback]
  exact (hcong_clm ((hf _ ((uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2)).trans
      (congrArg ((uOf a.1 (Quotient.out q).1.val * (uOf b.1 (Quotient.out q).1.val)⁻¹) • ·)
        (hf (uOf a.1 (Quotient.out q).1.val)⁻¹ (Quotient.out q).2)))
    (trivializationAt ℂ L (f b.2)) _ _ hρstep).symm

end HodgeAtoms
