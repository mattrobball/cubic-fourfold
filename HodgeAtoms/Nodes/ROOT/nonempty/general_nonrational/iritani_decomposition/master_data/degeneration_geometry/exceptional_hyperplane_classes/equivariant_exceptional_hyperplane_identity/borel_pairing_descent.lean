module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Algebra.Group.Units

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

private theorem borelPairing_continuous_aux
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L M : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [∀ y, AddCommGroup (M y)] [∀ y, Module ℂ (M y)]
    [∀ y, TopologicalSpace (M y)] [TopologicalSpace (TotalSpace ℂ M)]
    [FiberBundle ℂ M] [VectorBundle ℂ ℂ M]
    (ρL : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hL₁ : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρL 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hLₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρL (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρL s (t • y) (ρL t y v)⟩)
    (hLcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρL p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (ρM : ∀ (t : ℂˣ) (y : Y), M y →L[ℂ] M (t • y))
    (hM₁ : ∀ (y : Y) (v : M y),
      (⟨(1 : ℂˣ) • y, ρM 1 y v⟩ : TotalSpace ℂ M) = ⟨y, v⟩)
    (hMₘ : ∀ (s t : ℂˣ) (y : Y) (v : M y),
      (⟨(s * t) • y, ρM (s * t) y v⟩ : TotalSpace ℂ M) =
        ⟨s • t • y, ρM s (t • y) (ρM t y v)⟩)
    (hMcont : Continuous (fun p : ℂˣ × TotalSpace ℂ M =>
      (⟨p.1 • p.2.1, ρM p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ M)))
    (pair : ∀ (y : Y), L y →L[ℂ] M y →L[ℂ] ℂ)
    (hpair_cont : Continuous
      (fun q : {p : TotalSpace ℂ L × TotalSpace ℂ M // p.1.1 = p.2.1} =>
        pair q.1.1.1 q.1.1.2 (cast (congrArg M q.2.symm) q.1.2.2)))
    (hpair_inv : ∀ (t : ℂˣ) (y : Y) (v : L y) (w : M y),
      pair (t • y) (ρL t y v) (ρM t y w) = pair y v w)
    (hpair_perf : ∀ (y : Y) (v : L y) (w : M y), v ≠ 0 → w ≠ 0 → pair y v w ≠ 0) :
    Continuous
      (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber × TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
          p.1.1 = p.2.1} =>
        (fun b =>
    ((((pair ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).toLinearMap₁₂.comp
      ((trivializationAt ℂ L ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).symmL ℂ
        ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).toLinearMap).compl₂
      ((trivializationAt ℂ M ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2).symmL ℂ
        ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2).toLinearMap).toContinuousBilinearMap :
      ℂ →L[ℂ] ℂ →L[ℂ] ℂ)) q.1.1.1 q.1.1.2
          (cast (congrArg (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber q.2.symm) q.1.2.2)) := by
    have hIndexEq : ∀ b : borelApproximation Y 2,
        (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b =
          (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b := by
      intro b
      rfl
    let uOf : Fin (2 + 1) → (Fin (2 + 1) → ℂ) → ℂˣ := fun i e =>
      if h : e i ≠ 0 then Units.mk0 (e i) h else 1
    let yAt : Fin (2 + 1) → borelApproximation Y 2 → Y := fun i q =>
      (uOf i (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2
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
        (a : Fin (2 + 1) × W) (q : borelApproximation W 2),
        q ∈ (borelAssociatedLineBundle W M σ σ₁ σₘ σcont 2).baseSet a ↔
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
        (a b : Fin (2 + 1) × W) (q : borelApproximation W 2)
        (ha : (Quotient.out q).1.val a.1 ≠ 0) (hb : (Quotient.out q).1.val b.1 ≠ 0),
        (borelAssociatedLineBundle W M σ σ₁ σₘ σcont 2).coordChange a b q =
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
    have hyAt_cont : ∀ i : Fin (2 + 1),
        ContinuousOn (yAt i) {q : borelApproximation Y 2 | (Quotient.out q).1.val i ≠ 0} := by
      intro i
      letI : Setoid (↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × Y) :=
        MulAction.orbitRel ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × Y)
      have hne_smul : ∀ (t : ℂˣ) (e : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ))),
          (t • e).val i ≠ 0 ↔ e.val i ≠ 0 := by
        intro t e
        change (t : ℂ) * e.val i ≠ 0 ↔ e.val i ≠ 0
        exact ⟨fun h he => h (by simp [he]), fun he => mul_ne_zero (Units.ne_zero t) he⟩
      have hu_smul : ∀ (t : ℂˣ) (e : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ))),
          e.val i ≠ 0 → uOf i (t • e).val = t * uOf i e.val := by
        intro t e he
        have hte : (t : ℂ) * e.val i ≠ 0 := mul_ne_zero (Units.ne_zero t) he
        ext
        simp [uOf, he, hte, Units.smul_def]
      have hy_smul : ∀ (t : ℂˣ) (e : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ))) (y : Y),
          e.val i ≠ 0 → (uOf i (t • e).val)⁻¹ • (t • y) = (uOf i e.val)⁻¹ • y := by
        intro t e y he
        rw [hu_smul t e he, mul_inv_rev, mul_smul, inv_smul_smul]
      have hrel_out : ∀ p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × Y,
          ∃ t : ℂˣ, t • p.1 = (Quotient.out (Quotient.mk' p)).1 ∧
            t • p.2 = (Quotient.out (Quotient.mk' p)).2 := by
        intro p
        have hrel := Quotient.exact (Quotient.out_eq (Quotient.mk' p))
        obtain ⟨t, ht⟩ := MulAction.orbitRel_apply.mp hrel
        exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
      have hne_of_mem : ∀ p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × Y,
          (Quotient.out (Quotient.mk' p)).1.val i ≠ 0 → p.1.val i ≠ 0 := by
        intro p hp
        obtain ⟨t, ht1, _⟩ := hrel_out p
        rw [← ht1] at hp
        exact (hne_smul t p.1).mp hp
      have hUopen : IsOpen {q : borelApproximation Y 2 | (Quotient.out q).1.val i ≠ 0} := by
        have hUeq : {q : borelApproximation Y 2 | (Quotient.out q).1.val i ≠ 0} =
            ⋃ c : Y, (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).baseSet (i, c) := by
          ext q
          constructor
          · intro hq
            simp only [Set.mem_iUnion]
            refine ⟨yAt i q, ?_⟩
            rw [formula_base L ρL hL₁ hLₘ hLcont (i, yAt i q) q]
            exact ⟨hq, mem_baseSet_trivializationAt ℂ L _⟩
          · intro hq
            simp only [Set.mem_iUnion] at hq
            obtain ⟨c, hc⟩ := hq
            exact ((formula_base L ρL hL₁ hLₘ hLcont (i, c) q).mp hc).1
        rw [hUeq]
        exact isOpen_iUnion fun c =>
          (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).isOpen_baseSet _
      have hcoord_cont : Continuous
          (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × Y => p.1.val i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
      have hu_contOn : ContinuousOn
          (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × Y => uOf i p.1.val)
          {p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × Y | p.1.val i ≠ 0} := by
        rw [continuousOn_iff_continuous_domRestrict, Units.continuous_iff]
        constructor
        · refine (hcoord_cont.comp continuous_subtype_val).congr fun x => ?_
          have hx : x.1.1.val i ≠ 0 := x.2
          simp [uOf, hx]
        · refine ((hcoord_cont.comp continuous_subtype_val).inv₀ fun x => x.2).congr fun x => ?_
          have hx : x.1.1.val i ≠ 0 := x.2
          simp [uOf, hx]
      have hrep_cont : ContinuousOn
          (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × Y => (uOf i p.1.val)⁻¹ • p.2)
          {p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × Y | p.1.val i ≠ 0} :=
        hu_contOn.inv.smul continuousOn_snd
      apply (isQuotientMap_quotient_mk'.continuousOn_isOpen_iff hUopen).mpr
      refine ContinuousOn.congr (hrep_cont.mono fun p hp => hne_of_mem p hp) fun p hp => ?_
      obtain ⟨t, ht1, ht2⟩ := hrel_out p
      have hpne : p.1.val i ≠ 0 := hne_of_mem p hp
      change yAt i (Quotient.mk' p) = (uOf i p.1.val)⁻¹ • p.2
      dsimp only [yAt]
      rw [← ht1, ← ht2]
      exact hy_smul t p.1 p.2 hpne
    have hpref : ∀ b : borelApproximation Y 2,
        (Quotient.out b).1.val ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).1 ≠ 0 ∧
          yAt ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).1 b =
            ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2 := by
      intro b
      have hex : ∃ i : Fin (2 + 1), (Quotient.out b).1.val i ≠ 0 := by
        by_contra h
        push Not at h
        exact (Quotient.out b).1.property (funext h)
      have hi : (Quotient.out b).1.val
          (Classical.epsilon (fun i : Fin (2 + 1) => (Quotient.out b).1.val i ≠ 0)) ≠ 0 :=
        Classical.epsilon_spec hex
      refine ⟨hi, ?_⟩
      dsimp [borelAssociatedLineBundle, yAt, uOf]
    have hlocal_eq : ∀ (i0 : Fin (2 + 1)) (c : Y) (b : borelApproximation Y 2)
        (v : (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber b)
        (w : (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber b),
        b ∈ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).baseSet (i0, c) →
        b ∈ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).baseSet (i0, c) →
        pair ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2
            ((trivializationAt ℂ L ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).symmL ℂ
              ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2 v)
            ((trivializationAt ℂ M ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2).symmL ℂ
              ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2 w) =
          pair (yAt i0 b)
            ((trivializationAt ℂ L c).symmL ℂ (yAt i0 b)
              (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) ⟨b, v⟩).2)
            ((trivializationAt ℂ M c).symmL ℂ (yAt i0 b)
              (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c)) ⟨b, w⟩).2) := by
      intro i0 c b v w hbL hbM
      simp only [← hIndexEq b]
      set ip := ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).1 with hipdef
      set yp := ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2 with hypdef
      set r := uOf ip (Quotient.out b).1.val * (uOf i0 (Quotient.out b).1.val)⁻¹ with hrdef
      have hpref_b := hpref b
      rw [← hipdef, ← hypdef] at hpref_b
      obtain ⟨hi_p, hyc⟩ := hpref_b
      have hbL2 := (formula_base L ρL hL₁ hLₘ hLcont (i0, c) b).mp hbL
      have hbM2 := (formula_base M ρM hM₁ hMₘ hMcont (i0, c) b).mp hbM
      have hi0_ne : (Quotient.out b).1.val i0 ≠ 0 := hbL2.1
      have hr_y : r • yp = yAt i0 b := by
        rw [hrdef, ← hyc]
        dsimp only [yAt]
        rw [← mul_smul]
        congr 1
        rw [mul_comm (uOf ip (Quotient.out b).1.val) ((uOf i0 (Quotient.out b).1.val)⁻¹),
          mul_assoc, mul_inv_cancel, mul_one]
      have hyexpr : (uOf ip (Quotient.out b).1.val)⁻¹ • (Quotient.out b).2 = yp := hyc
      have hcoordL := formula_coord L ρL hL₁ hLₘ hLcont
        ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b) (i0, c) b
        (hpref b).1 hi0_ne
      rw [← hipdef, ← hypdef, hyexpr, ← hrdef] at hcoordL
      have hcoordM := formula_coord M ρM hM₁ hMₘ hMcont
        ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b) (i0, c) b
        (by rw [← hIndexEq b]; exact (hpref b).1) hi0_ne
      rw [← hIndexEq b, ← hipdef, ← hypdef, hyexpr, ← hrdef] at hcoordM
      have hbL2' : yAt i0 b ∈ (trivializationAt ℂ L c).baseSet := hbL2.2
      have hbM2' : yAt i0 b ∈ (trivializationAt ℂ M c).baseSet := hbM2.2
      have hcast_symmL_L : ∀ {y1 y2 : Y} (h : y1 = y2) (s : ℂ),
          cast (congrArg L h) ((trivializationAt ℂ L c).symmL ℂ y1 s) =
            (trivializationAt ℂ L c).symmL ℂ y2 s := by
        intro y1 y2 h s
        subst h
        rfl
      have hcast_symmL_M : ∀ {y1 y2 : Y} (h : y1 = y2) (s : ℂ),
          cast (congrArg M h) ((trivializationAt ℂ M c).symmL ℂ y1 s) =
            (trivializationAt ℂ M c).symmL ℂ y2 s := by
        intro y1 y2 h s
        subst h
        rfl
      have hcast_pair : ∀ {y1 y2 : Y} (h : y1 = y2) (x : L y1) (z : M y1),
          pair y2 (cast (congrArg L h) x) (cast (congrArg M h) z) = pair y1 x z := by
        intro y1 y2 h x z
        subst h
        rfl
      have hvecL : ((trivializationAt ℂ L c).symmL ℂ (yAt i0 b)
            (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) ⟨b, v⟩).2) =
          cast (congrArg L hr_y) (ρL r yp ((trivializationAt ℂ L yp).symmL ℂ yp v)) := by
        have hcoord : (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) ⟨b, v⟩).2 =
            (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).coordChange
              ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b) (i0, c) b v := by
          simp only [VectorBundleCore.localTriv_apply]
        have h1 : ((trivializationAt ℂ L c).symmL ℂ (r • yp)
              (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) ⟨b, v⟩).2) =
            ρL r yp ((trivializationAt ℂ L yp).symmL ℂ yp v) := by
          rw [hcoord, hcoordL]
          simp only [ContinuousLinearMap.comp_apply]
          exact (trivializationAt ℂ L c).symmL_continuousLinearMapAt (by rw [hr_y]; exact hbL2') _
        rw [← hcast_symmL_L hr_y]
        exact congrArg _ h1
      have hvecM : ((trivializationAt ℂ M c).symmL ℂ (yAt i0 b)
            (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c)) ⟨b, w⟩).2) =
          cast (congrArg M hr_y) (ρM r yp ((trivializationAt ℂ M yp).symmL ℂ yp w)) := by
        have hcoord : (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c)) ⟨b, w⟩).2 =
            (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).coordChange
              ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b) (i0, c) b w := by
          simp only [VectorBundleCore.localTriv_apply]
        have h1 : ((trivializationAt ℂ M c).symmL ℂ (r • yp)
              (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c)) ⟨b, w⟩).2) =
            ρM r yp ((trivializationAt ℂ M yp).symmL ℂ yp w) := by
          rw [hcoord, ← hIndexEq b, hcoordM]
          simp only [ContinuousLinearMap.comp_apply]
          exact (trivializationAt ℂ M c).symmL_continuousLinearMapAt (by rw [hr_y]; exact hbM2') _
        rw [← hcast_symmL_M hr_y]
        exact congrArg _ h1
      rw [hvecL, hvecM, hcast_pair hr_y]
      exact (hpair_inv r yp _ _).symm
    rw [continuous_iff_continuousAt]
    intro q0
    have hbcont : Continuous
        (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} => q.1.1.1) :=
      (FiberBundle.continuous_proj ℂ
        (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber).comp
        (continuous_fst.comp continuous_subtypeVal)
    set b0 := q0.1.1.1 with hb0def
    set i0 := ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b0).1 with hi0def
    set c := ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b0).2 with hcdef
    set V : Set {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} :=
      {q | q.1.1.1 ∈ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).baseSet (i0, c) ∧
        q.1.1.1 ∈ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).baseSet (i0, c)} with hVdef
    have hVopen : IsOpen V := by
      have h := (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).isOpen_baseSet (i0, c)).inter
        ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).isOpen_baseSet (i0, c))).preimage hbcont
      simpa [hVdef, Set.preimage] using h
    have hpref0 := hpref b0
    have hy0c : yAt i0 b0 = c := hpref0.2
    have hq0V : q0 ∈ V := by
      rw [hVdef]
      constructor
      · rw [formula_base L ρL hL₁ hLₘ hLcont (i0, c) b0]
        refine ⟨hpref0.1, ?_⟩
        have h1 : (uOf i0 (Quotient.out b0).1.val)⁻¹ • (Quotient.out b0).2 = c := hy0c
        rw [h1]
        exact mem_baseSet_trivializationAt ℂ L _
      · rw [formula_base M ρM hM₁ hMₘ hMcont (i0, c) b0]
        refine ⟨hpref0.1, ?_⟩
        have h1 : (uOf i0 (Quotient.out b0).1.val)⁻¹ • (Quotient.out b0).2 = c := hy0c
        rw [h1]
        exact mem_baseSet_trivializationAt ℂ M _
    let G : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} → ℂ := fun q => pair (yAt i0 q.1.1.1)
      ((trivializationAt ℂ L c).symmL ℂ (yAt i0 q.1.1.1)
        (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) q.1.1).2)
      ((trivializationAt ℂ M c).symmL ℂ (yAt i0 q.1.1.1)
        (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c))
          ⟨q.1.1.1, cast (congrArg (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber
            q.2.symm) q.1.2.2⟩).2)
    let Φ : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} →
        {p : TotalSpace ℂ L × TotalSpace ℂ M // p.1.1 = p.2.1} := fun q =>
      ⟨(⟨yAt i0 q.1.1.1, (trivializationAt ℂ L c).symm (yAt i0 q.1.1.1)
          (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) q.1.1).2⟩,
        ⟨yAt i0 q.1.1.1, (trivializationAt ℂ M c).symm (yAt i0 q.1.1.1)
          (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c))
            ⟨q.1.1.1, cast (congrArg (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber
              q.2.symm) q.1.2.2⟩).2⟩), rfl⟩
    have hyAt_b : ContinuousOn
        (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} => yAt i0 q.1.1.1) V := by
      refine (hyAt_cont i0).comp hbcont.continuousOn ?_
      intro q hq
      exact ((formula_base L ρL hL₁ hLₘ hLcont (i0, c) q.1.1.1).mp hq.1).1
    have hcoordL : ContinuousOn
        (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} =>
          (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) q.1.1).2) V := by
      refine continuous_snd.comp_continuousOn
        (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)).continuousOn_toFun.comp
          (continuous_fst.comp continuous_subtypeVal).continuousOn ?_)
      intro q hq
      rw [VectorBundleCore.mem_localTriv_source]
      exact hq.1
    have hcoordM_direct : ContinuousOn
        (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} =>
          (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c)) q.1.2).2) V := by
      refine continuous_snd.comp_continuousOn
        (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c)).continuousOn_toFun.comp
          (continuous_snd.comp continuous_subtypeVal).continuousOn ?_)
      intro q hq
      rw [VectorBundleCore.mem_localTriv_source, ← q.2]
      exact hq.2
    have hcoordM : ContinuousOn
        (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} =>
          (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c))
            ⟨q.1.1.1, cast (congrArg (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber
              q.2.symm) q.1.2.2⟩).2) V := by
      refine hcoordM_direct.congr fun q _ => ?_
      rcases q with ⟨⟨⟨b, v⟩, ⟨b', w⟩⟩, hbp⟩
      simp only [] at hbp
      subst hbp
      rfl
    have hmapsL : Set.MapsTo
        (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} => (yAt i0 q.1.1.1,
          (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) q.1.1).2))
        V ((trivializationAt ℂ L c).baseSet ×ˢ Set.univ) := by
      intro q hq
      exact ⟨((formula_base L ρL hL₁ hLₘ hLcont (i0, c) q.1.1.1).mp hq.1).2, trivial⟩
    have hmapsM : Set.MapsTo
        (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} => (yAt i0 q.1.1.1,
          (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c))
            ⟨q.1.1.1, cast (congrArg (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber
              q.2.symm) q.1.2.2⟩).2))
        V ((trivializationAt ℂ M c).baseSet ×ˢ Set.univ) := by
      intro q hq
      exact ⟨((formula_base M ρM hM₁ hMₘ hMcont (i0, c) q.1.1.1).mp hq.2).2, trivial⟩
    have hvecL : ContinuousOn
        (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} =>
          (⟨yAt i0 q.1.1.1, (trivializationAt ℂ L c).symm (yAt i0 q.1.1.1)
            (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) q.1.1).2⟩ :
            TotalSpace ℂ L)) V :=
      (trivializationAt ℂ L c).continuousOn_symm.comp (hyAt_b.prodMk hcoordL) hmapsL
    have hvecM : ContinuousOn
        (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} =>
          (⟨yAt i0 q.1.1.1, (trivializationAt ℂ M c).symm (yAt i0 q.1.1.1)
            (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c))
              ⟨q.1.1.1, cast (congrArg (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber
                q.2.symm) q.1.2.2⟩).2⟩ : TotalSpace ℂ M)) V :=
      (trivializationAt ℂ M c).continuousOn_symm.comp (hyAt_b.prodMk hcoordM) hmapsM
    have hΦ : ContinuousOn Φ V := by
      rw [continuousOn_iff_continuous_restrict]
      exact ((hvecL.prodMk hvecM).restrict).subtype_mk (fun x => rfl)
    have hG : ContinuousOn G V := by
      refine ContinuousOn.congr
        (f := fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} => pair (Φ q).1.1.1 (Φ q).1.1.2
          (cast (congrArg M (Φ q).2.symm) (Φ q).1.2.2)) ?_ ?_
      · exact hpair_cont.comp_continuousOn hΦ
      · intro q hq
        have hmL : yAt i0 q.1.1.1 ∈ (trivializationAt ℂ L c).baseSet :=
          ((formula_base L ρL hL₁ hLₘ hLcont (i0, c) q.1.1.1).mp hq.1).2
        have hmM : yAt i0 q.1.1.1 ∈ (trivializationAt ℂ M c).baseSet :=
          ((formula_base M ρM hM₁ hMₘ hMcont (i0, c) q.1.1.1).mp hq.2).2
        change pair (yAt i0 q.1.1.1)
            ((trivializationAt ℂ L c).symmL ℂ (yAt i0 q.1.1.1)
              (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) q.1.1).2)
            ((trivializationAt ℂ M c).symmL ℂ (yAt i0 q.1.1.1)
              (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c))
                ⟨q.1.1.1, cast (congrArg (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber
                  q.2.symm) q.1.2.2⟩).2) =
          pair (yAt i0 q.1.1.1)
            ((trivializationAt ℂ L c).symm (yAt i0 q.1.1.1)
              (((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).localTriv (i0, c)) q.1.1).2)
            ((trivializationAt ℂ M c).symm (yAt i0 q.1.1.1)
              (((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).localTriv (i0, c))
                ⟨q.1.1.1, cast (congrArg (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber
                  q.2.symm) q.1.2.2⟩).2)
        rw [(trivializationAt ℂ L c).symmL_apply hmL, (trivializationAt ℂ M c).symmL_apply hmM]
    have hGcont : ContinuousAt G q0 := hG.continuousAt (hVopen.mem_nhds hq0V)
    apply ContinuousAt.congr_of_eventuallyEq hGcont
    apply Filter.eventually_of_mem (hVopen.mem_nhds hq0V)
    intro q hq
    obtain ⟨hbL, hbM⟩ := hq
    rcases q with ⟨⟨⟨b, v⟩, ⟨b', w⟩⟩, hbp⟩
    simp only [] at hbp
    subst hbp
    exact hlocal_eq i0 c b v w hbL hbM

/-- An invariant perfect pairing of `ℂˣ`-equivariant line bundles descends to a continuous
perfect pairing of their stage-2 Borel associated line bundles. -/
@[blueprint "HodgeAtoms.borelPerfectPairing_exists"]
theorem borelPerfectPairing_exists
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L M : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [∀ y, AddCommGroup (M y)] [∀ y, Module ℂ (M y)]
    [∀ y, TopologicalSpace (M y)] [TopologicalSpace (TotalSpace ℂ M)]
    [FiberBundle ℂ M] [VectorBundle ℂ ℂ M]
    (ρL : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hL₁ : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρL 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hLₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρL (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρL s (t • y) (ρL t y v)⟩)
    (hLcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρL p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (ρM : ∀ (t : ℂˣ) (y : Y), M y →L[ℂ] M (t • y))
    (hM₁ : ∀ (y : Y) (v : M y),
      (⟨(1 : ℂˣ) • y, ρM 1 y v⟩ : TotalSpace ℂ M) = ⟨y, v⟩)
    (hMₘ : ∀ (s t : ℂˣ) (y : Y) (v : M y),
      (⟨(s * t) • y, ρM (s * t) y v⟩ : TotalSpace ℂ M) =
        ⟨s • t • y, ρM s (t • y) (ρM t y v)⟩)
    (hMcont : Continuous (fun p : ℂˣ × TotalSpace ℂ M =>
      (⟨p.1 • p.2.1, ρM p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ M)))
    (pair : ∀ (y : Y), L y →L[ℂ] M y →L[ℂ] ℂ)
    (hpair_cont : Continuous
      (fun q : {p : TotalSpace ℂ L × TotalSpace ℂ M // p.1.1 = p.2.1} =>
        pair q.1.1.1 q.1.1.2 (cast (congrArg M q.2.symm) q.1.2.2)))
    (hpair_inv : ∀ (t : ℂˣ) (y : Y) (v : L y) (w : M y),
      pair (t • y) (ρL t y v) (ρM t y w) = pair y v w)
    (hpair_perf : ∀ (y : Y) (v : L y) (w : M y), v ≠ 0 → w ≠ 0 → pair y v w ≠ 0) :
    ∃ pairB : ∀ (b : borelApproximation Y 2),
      (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber b →L[ℂ]
        (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber b →L[ℂ] ℂ,
      Continuous
        (fun q : {p : TotalSpace ℂ (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber ×
            TotalSpace ℂ (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber //
            p.1.1 = p.2.1} =>
          pairB q.1.1.1 q.1.1.2
            (cast (congrArg (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber
              q.2.symm) q.1.2.2)) ∧
      (∀ (b : borelApproximation Y 2)
        (v : (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).Fiber b)
        (w : (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).Fiber b),
        v ≠ 0 → w ≠ 0 → pairB b v w ≠ 0) := by
  have hIndexEq : ∀ b : borelApproximation Y 2,
      (borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b =
        (borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b := by
    intro b
    rfl
  refine ⟨fun b =>
    ((((pair ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).toLinearMap₁₂.comp
      ((trivializationAt ℂ L ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).symmL ℂ
        ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).toLinearMap).compl₂
      ((trivializationAt ℂ M ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2).symmL ℂ
        ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2).toLinearMap).toContinuousBilinearMap :
      ℂ →L[ℂ] ℂ →L[ℂ] ℂ),
    ?_, ?_⟩
  · exact borelPairing_continuous_aux L M ρL hL₁ hLₘ hLcont ρM hM₁ hMₘ hMcont pair hpair_cont hpair_inv hpair_perf
  · intro b v w hv hw
    have hmemL : ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2 ∈
        (trivializationAt ℂ L ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).baseSet :=
      mem_baseSet_trivializationAt ℂ L _
    have hmemM : ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2 ∈
        (trivializationAt ℂ M ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2).baseSet :=
      mem_baseSet_trivializationAt ℂ M _
    have hv' : ((trivializationAt ℂ L ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).symmL ℂ
        ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2) v ≠ 0 := by
      intro h0
      apply hv
      have h1 := congrArg ((trivializationAt ℂ L
        ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).continuousLinearMapAt ℂ
        ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2) h0
      rw [map_zero,
        (trivializationAt ℂ L ((borelAssociatedLineBundle Y L ρL hL₁ hLₘ hLcont 2).indexAt b).2).continuousLinearMapAt_symmL
          hmemL v] at h1
      exact h1
    have hw' : ((trivializationAt ℂ M ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2).symmL ℂ
        ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2) w ≠ 0 := by
      intro h0
      apply hw
      have h1 := congrArg ((trivializationAt ℂ M
        ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2).continuousLinearMapAt ℂ
        ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2) h0
      rw [map_zero,
        (trivializationAt ℂ M ((borelAssociatedLineBundle Y M ρM hM₁ hMₘ hMcont 2).indexAt b).2).continuousLinearMapAt_symmL
          hmemM w] at h1
      exact h1
    simp only [LinearMap.toContinuousBilinearMap_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.coe_coe]
    exact hpair_perf _ _ _ hv' hw'

end HodgeAtoms
