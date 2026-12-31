module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.VectorBundle.Basic
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation

/-!
# Local triviality data of the Borel line bundle `E_k ×_T L`

For `T = ℂˣ` acting on `Y` and a `T`-equivariant complex line bundle `L → Y`, the bundle
`E_k ×_T L → E_k ×_T Y` is trivialized over `{[e, y] : e_i ≠ 0, e_i⁻¹ • y ∈ U}` for each
coordinate `i` and each trivialization of `L` over `U`: the point `[e, y]` has the
representative `(e_i⁻¹ e, e_i⁻¹ y)` with `i`-th coordinate `1`, so the fibre is `L_{e_i⁻¹ y}`.
On overlaps the fibres `L_{e_i⁻¹ y}` and `L_{e_j⁻¹ y}` are identified by the lifted action of
`e_i / e_j`. All these quantities are independent of the representative `(e, y)`.
-/

@[expose] public noncomputable section

open Bundle

namespace HodgeAtoms

/-- For `T = ℂˣ` acting continuously on `Y` and a complex line bundle `L → Y` with a continuous
fibrewise-linear lifted action `ρ` (an action of `T` on the total space covering the action on
`Y`), the charts of `E_k ×_T L` over `E_k ×_T Y`, indexed by a coordinate `i` and a centre `y₀`
(the trivialization `trivializationAt ℂ L y₀`), satisfy the vector-bundle-core axioms: each chart
domain `{[e, y] : e_i ≠ 0, e_i⁻¹ • y ∈ baseSet}` is open, the chosen chart contains its point, the
transition maps `v ↦ τ_{j}(ρ(e_i/e_j)(τ_i⁻¹ v))` are the identity on the diagonal, continuous on
overlaps, and satisfy the cocycle condition. Points are evaluated on the representative
`Quotient.out`, on which all quantities are independent. -/
@[blueprint "change.77862e7fb7211b2e11b3a1a7"]
theorem borelLineBundle_coreAxioms (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (_hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (_hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (_hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (k : ℕ) :
    let uOf : Fin (k + 1) → (Fin (k + 1) → ℂ) → ℂˣ := fun i e =>
      if h : e i ≠ 0 then Units.mk0 _ h else 1
    let yAtOf : Fin (k + 1) → (Fin (k + 1) → ℂ) × Y → Y := fun i p => (uOf i p.1)⁻¹ • p.2
    let memBaseSetOf : Fin (k + 1) × Y → (Fin (k + 1) → ℂ) × Y → Prop := fun a p =>
      p.1 a.1 ≠ 0 ∧ yAtOf a.1 p ∈ (trivializationAt ℂ L a.2).baseSet
    let coordChangeOf : Fin (k + 1) × Y → Fin (k + 1) × Y → (Fin (k + 1) → ℂ) × Y → ℂ →L[ℂ] ℂ :=
      fun a b p =>
        (trivializationAt ℂ L b.2).continuousLinearMapAt ℂ
            ((uOf a.1 p.1 * (uOf b.1 p.1)⁻¹) • yAtOf a.1 p)
          ∘L ρ (uOf a.1 p.1 * (uOf b.1 p.1)⁻¹) (yAtOf a.1 p)
          ∘L (trivializationAt ℂ L a.2).symmL ℂ (yAtOf a.1 p)
    let indexAtOf : (Fin (k + 1) → ℂ) × Y → Fin (k + 1) × Y := fun p =>
      (Classical.epsilon (fun i => p.1 i ≠ 0),
        yAtOf (Classical.epsilon (fun i => p.1 i ≠ 0)) p)
    let rep : borelApproximation Y k → (Fin (k + 1) → ℂ) × Y := fun q =>
      let p := Quotient.out q
      (p.1.val, p.2)
    let baseSet : Fin (k + 1) × Y → Set (borelApproximation Y k) := fun a =>
      {q | memBaseSetOf a (rep q)}
    let coordChange : Fin (k + 1) × Y → Fin (k + 1) × Y → borelApproximation Y k → ℂ →L[ℂ] ℂ :=
      fun a b q => coordChangeOf a b (rep q)
    let indexAt : borelApproximation Y k → Fin (k + 1) × Y := fun q =>
      indexAtOf (rep q)
    (∀ a, IsOpen (baseSet a)) ∧ (∀ q, q ∈ baseSet (indexAt q)) ∧
      (∀ a, ∀ q ∈ baseSet a, ∀ v, coordChange a a q v = v) ∧
      (∀ a b, ContinuousOn (coordChange a b) (baseSet a ∩ baseSet b)) ∧
      (∀ a b c, ∀ q ∈ baseSet a ∩ baseSet b ∩ baseSet c, ∀ v,
        (coordChange b c q) (coordChange a b q v) = coordChange a c q v) ∧
      (∀ p₁ p₂,
        (Quotient.mk _ p₁ : borelApproximation Y k) = Quotient.mk _ p₂ →
          (∀ a, memBaseSetOf a (p₁.1.val, p₁.2) ↔ memBaseSetOf a (p₂.1.val, p₂.2)) ∧
          indexAtOf (p₁.1.val, p₁.2) = indexAtOf (p₂.1.val, p₂.2) ∧
          (∀ i, p₁.1.val i ≠ 0 → yAtOf i (p₁.1.val, p₁.2) = yAtOf i (p₂.1.val, p₂.2)) ∧
        (∀ a b, p₁.1.val a.1 ≠ 0 → p₁.1.val b.1 ≠ 0 →
            coordChangeOf a b (p₁.1.val, p₁.2) = coordChangeOf a b (p₂.1.val, p₂.2))) := by
  let uOf : Fin (k + 1) → (Fin (k + 1) → ℂ) → ℂˣ := fun i e =>
    if h : e i ≠ 0 then Units.mk0 _ h else 1
  let yAtOf : Fin (k + 1) → (Fin (k + 1) → ℂ) × Y → Y := fun i p => (uOf i p.1)⁻¹ • p.2
  let memBaseSetOf : Fin (k + 1) × Y → (Fin (k + 1) → ℂ) × Y → Prop := fun a p =>
    p.1 a.1 ≠ 0 ∧ yAtOf a.1 p ∈ (trivializationAt ℂ L a.2).baseSet
  let coordChangeOf : Fin (k + 1) × Y → Fin (k + 1) × Y →
      (Fin (k + 1) → ℂ) × Y → ℂ →L[ℂ] ℂ := fun a b p =>
    (trivializationAt ℂ L b.2).continuousLinearMapAt ℂ
        ((uOf a.1 p.1 * (uOf b.1 p.1)⁻¹) • yAtOf a.1 p)
      ∘L ρ (uOf a.1 p.1 * (uOf b.1 p.1)⁻¹) (yAtOf a.1 p)
      ∘L (trivializationAt ℂ L a.2).symmL ℂ (yAtOf a.1 p)
  let indexAtOf : (Fin (k + 1) → ℂ) × Y → Fin (k + 1) × Y := fun p =>
    (Classical.epsilon (fun i => p.1 i ≠ 0),
      yAtOf (Classical.epsilon (fun i => p.1 i ≠ 0)) p)
  let rep : borelApproximation Y k → (Fin (k + 1) → ℂ) × Y := fun q =>
    let p := Quotient.out q
    (p.1.val, p.2)
  let baseSet : Fin (k + 1) × Y → Set (borelApproximation Y k) := fun a =>
    {q | memBaseSetOf a (rep q)}
  let coordChange : Fin (k + 1) × Y → Fin (k + 1) × Y →
      borelApproximation Y k → ℂ →L[ℂ] ℂ := fun a b q => coordChangeOf a b (rep q)
  let indexAt : borelApproximation Y k → Fin (k + 1) × Y := fun q => indexAtOf (rep q)
  change (∀ a, IsOpen (baseSet a)) ∧ (∀ q, q ∈ baseSet (indexAt q)) ∧
    (∀ a, ∀ q ∈ baseSet a, ∀ v, coordChange a a q v = v) ∧
    (∀ a b, ContinuousOn (coordChange a b) (baseSet a ∩ baseSet b)) ∧
    (∀ a b c, ∀ q ∈ baseSet a ∩ baseSet b ∩ baseSet c, ∀ v,
      (coordChange b c q) (coordChange a b q v) = coordChange a c q v) ∧
    (∀ p₁ p₂,
      (Quotient.mk _ p₁ : borelApproximation Y k) = Quotient.mk _ p₂ →
        (∀ a, memBaseSetOf a (p₁.1.val, p₁.2) ↔ memBaseSetOf a (p₂.1.val, p₂.2)) ∧
        indexAtOf (p₁.1.val, p₁.2) = indexAtOf (p₂.1.val, p₂.2) ∧
        (∀ i, p₁.1.val i ≠ 0 → yAtOf i (p₁.1.val, p₁.2) = yAtOf i (p₂.1.val, p₂.2)) ∧
        (∀ a b, p₁.1.val a.1 ≠ 0 → p₁.1.val b.1 ≠ 0 →
          coordChangeOf a b (p₁.1.val, p₁.2) = coordChangeOf a b (p₂.1.val, p₂.2)))
  let core := borelAssociatedLineBundle Y L ρ _hρ_one _hρ_mul _hρ_cont k
  have hbase : ∀ a q, q ∈ baseSet a ↔ q ∈ core.baseSet a := by
    intro a q
    change memBaseSetOf a (rep q) ↔ q ∈ core.baseSet a
    dsimp [core, borelAssociatedLineBundle, memBaseSetOf, rep, yAtOf, uOf]
    conv_rhs => rw [← Quotient.out_eq q]
    rfl
  have hcoord : ∀ a b q, q ∈ baseSet a → q ∈ baseSet b →
      coordChange a b q = core.coordChange a b q := by
    intro a b q ha hb
    rcases ha with ⟨ha, _⟩
    rcases hb with ⟨hb, _⟩
    change (Quotient.out q).1.val a.1 ≠ 0 at ha
    change (Quotient.out q).1.val b.1 ≠ 0 at hb
    change coordChangeOf a b (rep q) = core.coordChange a b q
    apply ContinuousLinearMap.ext
    intro v
    change coordChangeOf a b (rep q) v = core.coordChange a b q v
    dsimp [core, borelAssociatedLineBundle, coordChangeOf, rep, yAtOf, uOf]
    conv_rhs => rw [← Quotient.out_eq q]
    simp [ha, hb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have heq : baseSet a = core.baseSet a := by
      ext q
      exact hbase a q
    rw [heq]
    exact core.isOpen_baseSet a
  · intro q
    rw [hbase (indexAt q) q]
    exact core.mem_baseSet_at q
  · intro a q hq v
    have hqcore := (hbase a q).mp hq
    rw [hcoord a a q hq hq]
    exact core.coordChange_self a q hqcore v
  · intro a b
    have hCore : ContinuousOn (core.coordChange a b) (baseSet a ∩ baseSet b) :=
      (core.continuousOn_coordChange a b).mono fun q hq =>
        ⟨(hbase a q).mp hq.1, (hbase b q).mp hq.2⟩
    exact hCore.congr fun q hq => hcoord a b q hq.1 hq.2
  · intro a b c q hq v
    have ha : q ∈ baseSet a := hq.1.1
    have hb : q ∈ baseSet b := hq.1.2
    have hc : q ∈ baseSet c := hq.2
    have hcore : q ∈ core.baseSet a ∩ core.baseSet b ∩ core.baseSet c := by
      exact ⟨⟨(hbase a q).mp ha, (hbase b q).mp hb⟩, (hbase c q).mp hc⟩
    rw [hcoord b c q hb hc, hcoord a b q ha hb, hcoord a c q ha hc]
    exact core.coordChange_comp a b c q hcore v
  · intro p₁ p₂ hquot
    have hrel := Quotient.exact hquot
    rcases p₁ with ⟨e₁, y₁⟩
    rcases p₂ with ⟨e₂, y₂⟩
    obtain ⟨t, hte, hty⟩ : ∃ t : ℂˣ, t • e₂ = e₁ ∧ t • y₂ = y₁ := by
      obtain ⟨t, ht⟩ := MulAction.orbitRel_apply.mp hrel
      exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
    subst hte
    subst hty
    have hne_smul : ∀ (i : Fin (k + 1)) (t : ℂˣ)
        (e : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))),
        (t • e).val i ≠ 0 ↔ e.val i ≠ 0 := by
      intro i t e
      change (t : ℂ) * e.val i ≠ 0 ↔ e.val i ≠ 0
      exact ⟨fun h he => h (by simp [he]), fun he => mul_ne_zero (Units.ne_zero t) he⟩
    have hu_smul : ∀ (i : Fin (k + 1)) (t : ℂˣ)
        (e : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))),
        e.val i ≠ 0 → uOf i (t • e).val = t * uOf i e.val := by
      intro i t e he
      have hte : (t : ℂ) * e.val i ≠ 0 := mul_ne_zero (Units.ne_zero t) he
      ext
      simp [uOf, he, hte, Units.smul_def]
    have hy_smul : ∀ (i : Fin (k + 1)) (t : ℂˣ)
        (e : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))) (y : Y),
        e.val i ≠ 0 → yAtOf i ((t • e).val, t • y) = yAtOf i (e.val, y) := by
      intro i t e y he
      change (uOf i (t • e).val)⁻¹ • (t • y) = (uOf i e.val)⁻¹ • y
      rw [hu_smul i t e he, mul_inv_rev, mul_smul, inv_smul_smul]
    have hratio_smul : ∀ (i j : Fin (k + 1)) (t : ℂˣ)
        (e : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))),
        e.val i ≠ 0 → e.val j ≠ 0 →
        uOf i (t • e).val * (uOf j (t • e).val)⁻¹ =
          uOf i e.val * (uOf j e.val)⁻¹ := by
      intro i j t e hi hj
      rw [hu_smul i t e hi, hu_smul j t e hj, mul_inv_rev,
        mul_comm t (uOf i e.val), mul_comm (uOf j e.val)⁻¹ t⁻¹,
        mul_assoc (uOf i e.val), ← mul_assoc t t⁻¹, mul_inv_cancel, one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      change (((t • e₂).val a.1 ≠ 0) ∧
          yAtOf a.1 ((t • e₂).val, t • y₂) ∈ (trivializationAt ℂ L a.2).baseSet) ↔
        (e₂.val a.1 ≠ 0 ∧ yAtOf a.1 (e₂.val, y₂) ∈ (trivializationAt ℂ L a.2).baseSet)
      constructor
      · rintro ⟨ha, hy⟩
        have he : e₂.val a.1 ≠ 0 := (hne_smul a.1 t e₂).mp ha
        exact ⟨he, by rw [← hy_smul a.1 t e₂ y₂ he]; exact hy⟩
      · rintro ⟨ha, hy⟩
        exact ⟨(hne_smul a.1 t e₂).mpr ha,
          by rw [hy_smul a.1 t e₂ y₂ ha]; exact hy⟩
    · have hpred : (fun i : Fin (k + 1) => (t • e₂).val i ≠ 0) =
          fun i => e₂.val i ≠ 0 := by
        funext i
        exact propext (hne_smul i t e₂)
      have hε : Classical.epsilon (fun i : Fin (k + 1) => (t • e₂).val i ≠ 0) =
          Classical.epsilon (fun i => e₂.val i ≠ 0) := congrArg Classical.epsilon hpred
      have hex : ∃ i : Fin (k + 1), e₂.val i ≠ 0 := by
        by_contra h
        push Not at h
        exact e₂.property (funext h)
      have hi : e₂.val (Classical.epsilon (fun i : Fin (k + 1) => e₂.val i ≠ 0)) ≠ 0 :=
        Classical.epsilon_spec hex
      apply Prod.ext
      · exact hε
      · dsimp only [indexAtOf]
        rw [hε]
        exact hy_smul _ t e₂ y₂ hi
    · intro i hi
      exact hy_smul i t e₂ y₂ ((hne_smul i t e₂).mp hi)
    · intro a b ha hb
      have hia : e₂.val a.1 ≠ 0 := (hne_smul a.1 t e₂).mp ha
      have hib : e₂.val b.1 ≠ 0 := (hne_smul b.1 t e₂).mp hb
      change coordChangeOf a b ((t • e₂).val, t • y₂) = coordChangeOf a b (e₂.val, y₂)
      dsimp only [coordChangeOf]
      rw [hratio_smul a.1 b.1 t e₂ hia hib, hy_smul a.1 t e₂ y₂ hia]

end HodgeAtoms
