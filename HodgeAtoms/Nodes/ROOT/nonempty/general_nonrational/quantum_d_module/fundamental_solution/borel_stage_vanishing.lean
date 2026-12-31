module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.Order.Antidiag.Prod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_unitarity_coeff
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module.api
public import Mathlib.Logic.Equiv.Fin.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_unitarity_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_algebra
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical
namespace HodgeAtoms


/-- A single ordinary stage detects vanishing through order s for bulk words in its range. -/
theorem fsUnit_stage_vanishing {HW DW : Type*}
    [AddCommGroup HW] [Module (Polynomial ℂ) HW]
    [AddCommMonoid DW] [DecidableEq DW] [Finset.HasAntidiagonal DW]
    {L s : ℕ}
    (Y : SmoothProjectiveComplexVariety) (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (corW : DW → ℕ → List HW → Module.Dual (Polynomial ℂ) HW)
    (hsmul : ∀ d k (p : Polynomial ℂ) (x : HW) (xs : List HW),
      corW d k ((p • x) :: xs) = p • corW d k (x :: xs))
    (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
    (degreeW : Fin (L + 1) → ℕ)
    (bulkW : {a : ℕ // 0 < a} → HW)
    (hbulk : ∀ a, bulkW a =
      (Polynomial.X ^ (HodgeAtoms.equivariantBulkIndex L a).2 : Polynomial ℂ) •
        bW (HodgeAtoms.equivariantBulkIndex L a).1)
    (a b : Fin (L+1)) (d : DW) (m : {u : ℕ // 0 < u} →₀ ℕ)
    (hm : ∀ i, equivariantBulkOdd degreeW i = true → m i ≤ 1)
    (hs : ∀ u ∈ m.support, u.val ≤ (s+1)*(L+1))
    (r : ℕ) (hr : r ≤ s) (N : ℕ) (hN : N ≠ 0) :
    let Hs := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let Ds := effectiveNumericalCurveClasses Y.structureMap
    ∀ (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
      (corS : Ds → ℕ → List Hs → Module.Dual ℂ Hs)
      (_ : OrdinaryFundamentalSolutionInputs Y Bs corS)
      (res : HW →+ Hs) (_ : Function.Surjective res)
      (_ : ∀ (z : ℂ) (x : HW), res ((Polynomial.C z) • x) = z • res x)
      (_ : ∀ x : HW, res ((Polynomial.X ^ (s+1) : Polynomial ℂ) • x) = 0)
      (c : ℂ) (_ : c ≠ 0)
      (_ : ∀ x y : HW, Bs (res x) (res y) = c * (BW x y).coeff s)
      (ι : DW →+ Ds) (_ : Function.Injective ι)
      (_ : ∀ d₁ d₂ d, d₁ + d₂ = ι d → ∃ u v, d₁ = ι u ∧ d₂ = ι v)
      (_ : ∀ d k xs y, corS (ι d) k (xs.map res) (res y) = c * (corW d k xs y).coeff s)
      (bS : Module.Basis (Fin ((s+1)*(L+1))) ℂ Hs)
      (_ : ∀ (k : Fin (s+1)) (i : Fin (L+1)),
        bS (finProdFinEquiv (k,i)) = res ((Polynomial.X ^ k.val : Polynomial ℂ) • bW i) ∧
        ∃ y, bS (finProdFinEquiv (k,i)) = DirectSum.of _ (degreeW i + 2*k.val) y),
    let oddW := equivariantBulkOdd degreeW
    (∑ p ∈ Finset.antidiagonal d,
         ∑ q ∈ Finset.antidiagonal m,
         ∑ j₁ ∈ Finset.range (N + 1),
           let c₁ := HodgeAtoms.genusZeroFundamentalSolution BW bulkW oddW corW
             (bW a) (decide (degreeW a % 2 = 1)) p.1 q.1 j₁
           let c₂ := HodgeAtoms.genusZeroFundamentalSolution BW bulkW oddW corW
             (bW b) (decide (degreeW b % 2 = 1)) p.2 q.2 (N - j₁)
           let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
           let mulSign : ℤ := HodgeAtoms.bulkKoszulSign (fun i => if oddW i then 1 else 0) word.get
           let oddCount₂ := q.2.toMultiset.toList.countP oddW
           (-1 : Polynomial ℂ) ^ j₁ * (mulSign : Polynomial ℂ) *
             ∑ t : Fin (L + 1), (bW.repr c₁ t) *
               (-1 : Polynomial ℂ) ^ ((degreeW t % 2) * oddCount₂) *
               BW (bW t) c₂).coeff r = 0 := by
  intro Hs Ds Bs corS hIn res hsurj hresC hnil c hc hP ι hι hdown hC bS hb
  let : Finset.HasAntidiagonal Ds := effectiveCurveAntidiagonal Y.structureMap
    ⟨1, one_pos, fun _ => A, fun _ => hA, fun _ => 1, fun _ => one_pos⟩
  let J := Fin ((s+1)*(L+1))
  let e : J ↪o {u : ℕ // 0 < u} :=
    OrderEmbedding.ofStrictMono (fun x : Fin ((s+1)*(L+1)) => ⟨x.val+1, Nat.succ_pos _⟩)
      (fun _ _ h => Nat.succ_lt_succ h)
  have he (x : J) : (e x).val = x.val + 1 := rfl
  let mS := Finsupp.comapDomain e m e.injective.injOn
  have hmap : mS.mapDomain e = m := by
    apply Finsupp.mapDomain_comapDomain e e.injective
    intro u hu
    have := hs u hu
    refine ⟨⟨u.val-1, by omega⟩, Subtype.ext ?_⟩
    rw [he]
    change u.val - 1 + 1 = u.val
    omega
  let degS (x : J) := equivariantBulkDegree degreeW (e x)
  have ho (x : J) : equivariantBulkOdd degreeW (e x) = decide (degS x % 2 = 1) := by
    simp [equivariantBulkOdd_apply, Nat.odd_iff, degS]
  have hmS (x : J) (hx : decide (degS x % 2 = 1) = true) : mS x ≤ 1 :=
    hm (e x) ((ho x).trans hx)
  have idx (k : Fin (s + 1)) (o : Fin (L + 1)) :
      equivariantBulkIndex L (e (finProdFinEquiv (k,o))) = (o,k.val) := by
    rw [equivariantBulkIndex_def, he, Nat.add_sub_cancel, finProdFinEquiv_apply_val]
    apply Prod.ext
    · apply Fin.ext
      change (o.val + (L + 1) * k.val) % (L + 1) = o.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt o.isLt]
    · change (o.val + (L + 1) * k.val) / (L + 1) = k.val
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos L), Nat.div_eq_of_lt o.isLt, zero_add]
  have hbS (x : J) : bS x = res (bulkW (e x)) := by
    obtain ⟨⟨k,i⟩,rfl⟩ := finProdFinEquiv.surjective x
    rw [hbulk, idx]
    exact (hb k i).1
  have hdeg (x : J) : ∃ y, bS x = DirectSum.of _ (degS x) y := by
    obtain ⟨⟨k,i⟩,rfl⟩ := finProdFinEquiv.surjective x
    unfold degS equivariantBulkDegree
    rw [idx]
    exact (hb k i).2
  have hg := gfs_stage e BW Bs corW corS res hsurj c s hP ι hι hC bulkW
    (equivariantBulkOdd degreeW)
  rw [show (fun x => res (bulkW (e x))) = (fun x => bS x) from (funext hbS).symm,
    funext ho] at hg
  have hk := koszul_mapDomain_orderEmb e
    (fun i => if equivariantBulkOdd degreeW i then 1 else 0)
  simp only [ho] at hk
  have ht := fsUnit_stage_coeff_eq e he BW Bs corW corS res hresC hnil c hP ι hι hdown
    hsmul bW degreeW bulkW hbulk bS hbS hg hk a b d mS r hr N
  rw [hmap] at ht
  exact (mul_eq_zero.mp (ht.trans (ordinaryFSUnitarityNonzero Y A hA bS degS hdeg Bs
    corS hIn _ _ (ι d) mS hmS N (fun h => hN h.1)))).resolve_left hc

end HodgeAtoms
