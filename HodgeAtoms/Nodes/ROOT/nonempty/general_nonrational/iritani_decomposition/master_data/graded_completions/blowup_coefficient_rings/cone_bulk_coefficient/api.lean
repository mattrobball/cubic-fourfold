module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneTensorCoefficient_eq_zero_of_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.degreewiseCoefficientMatches
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelAlgHom
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelLift_mul
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelLift_one
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneTensorCoefficient_eq_zero_of_mem
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.degreewiseCoefficientMatches
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelAlgHom
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelLift_mul
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelLift_one
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "Raw[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- A linear map that intertwines right multiplication by a homogeneous element
retains that identity at any level through which the map factors. -/
private theorem degreewiseCompletionLevelLift_mul_canonical
    {R P N : Type} [CommRing R] [Ring P] [Algebra R P] [AddCommGroup N] [Module R N]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {algMem : ∀ r : R, algebraMap R P r ∈ G 0}
    {mulMem : ∀ u v (a : G u) (b : G v), (a : P) * b ∈ G (u + v)}
    (Q : QuotientComponentProductData G K J algMem mulMem) (n : ℕ)
    (f : P →ₗ[R] N) (hf : ∀ a ∈ J n, f a = 0) (L : N →ₗ[R] N)
    (w : ℤ) (g : G w) (hg : ∀ a : P, f (a * g) = L (f a))
    (x : degreewiseBulkCoordinateCompletion Q) :
    degreewiseCompletionLevelLift Q n f hf (x * degreewiseCompletionCanonicalMap Q (g : P)) =
      L (degreewiseCompletionLevelLift Q n f hf x) := by
  let y : (Q.quotientTower w).lim :=
    TauCeti.ModuleTower.toLimQuotients (K w) (Q.kernel_antitone w) g
  have hy : degreewiseCompletionCanonicalMap Q (g : P) = degreewiseCompletionOf Q w y := by
    rw [degreewiseCompletionOf]
    exact (degreewiseCompletionCanonicalMap_of_mem Q w g).trans
      (DirectSum.lof_eq_of R ℤ (fun u => ↥((Q.quotientTower u).lim)) w y).symm
  have hyg : TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) n (y.val n) =
      Submodule.Quotient.mk g := by
    have hπ : y.val n = TauCeti.ModuleTower.quotientsπ (K w) (Q.kernel_antitone w) n g :=
      TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ _
    rw [hπ, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  rw [hy]
  induction x using degreewiseCompletion_induction Q with
  | h0 => simp only [zero_mul, map_zero]
  | hadd a b ha hb => rw [add_mul, map_add, ha, hb, map_add, map_add]
  | hof u x =>
    obtain ⟨a, ha⟩ := degreewiseCompletion_exists_rep Q n u x
    let b : G (u + w) := ⟨(a : P) * g, mulMem u w a g⟩
    let xy := Q.coordinatewiseProduct u w x y
    have hb : TauCeti.ModuleTower.quotientsObjEquiv (K (u + w)) (Q.kernel_antitone (u + w)) n
        (xy.val n) = Submodule.Quotient.mk b := by
      change TauCeti.ModuleTower.quotientsObjEquiv (K (u + w)) (Q.kernel_antitone (u + w)) n
        ((Q.coordinatewiseProduct u w x y).val n) = _
      rw [Q.degreewise_inverse_limits.2.1 u w x y n, ha, hyg, Q.product_mk]
    let F := degreewiseCompletionLevelLift Q n f hf
    calc
      F (degreewiseCompletionOf Q u x * degreewiseCompletionOf Q w y) =
          F (degreewiseCompletionOf Q (u + w) xy) :=
        congrArg F (degreewiseCompletionOf_mul Q u w x y)
      _ = f b := degreewiseCompletionLevelLift_of Q n f hf (u + w) xy b hb
      _ = L (f a) := hg a
      _ = L (F (degreewiseCompletionOf Q u x)) :=
        congrArg L (degreewiseCompletionLevelLift_of Q n f hf u x a ha).symm

/-- Taking a cone-bulk coefficient commutes with right multiplication by a homogeneous scalar. -/
theorem coneBulkCoefficient_mul_scalar
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (c : M)
    (mb : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]) (w : ℤ) (s : GS w)
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    coneBulkCoefficient data c mb
        (x * degreewiseCompletionCanonicalMap data.quotData
          (((s : S) ⊗ₜ[R] 1) ⊗ₜ[R] 1)) =
      coneBulkCoefficient data c mb x * (s : S) := by
  let Q := data.quotData
  let n := coneBulkCoefficientLevel wt c mb
  let f := coneTensorCoefficient (R := R) (S := S) d c mb
  let raw : Raw[R, S, M, d] := (((s : S) ⊗ₜ[R] 1) ⊗ₜ[R] 1)
  have hraw : raw ∈ data.grading w := by
    obtain ⟨hS, hG⟩ := data.grading_eq
    let Gs : TauCeti.InternalGrading R S ℤ := ⟨GS, hS⟩
    let Gm : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let Gb : TauCeti.InternalGrading R BulkPoly[R, d] ℤ :=
      ⟨fun u => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (u, p),
        (superPolyBulkFiltration R d).2.1⟩
    have hm : (1 : AddMonoidAlgebra R M) ∈ Gm.piece 0 :=
      SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R degM)
    have hb : (1 : BulkPoly[R, d]) ∈ Gb.piece 0 :=
      (superPolyBulkFiltration R d).2.2.1
    rw [hG]
    simpa only [add_zero] using
      TauCeti.InternalGrading.tmul_mem_tensorProduct (Gs.tensorProduct Gm) Gb
        (TauCeti.InternalGrading.tmul_mem_tensorProduct Gs Gm s.2 hm) hb
  have hf (g : Raw[R, S, M, d]) : f (g * raw) = f g * (s : S) := by
    let : Ring BulkPoly[R, d] := Algebra.TensorProduct.instRing
    let : Algebra R BulkPoly[R, d] := Algebra.TensorProduct.instAlgebra
    let : Ring (S ⊗[R] AddMonoidAlgebra R M) := Algebra.TensorProduct.instRing
    let : Algebra R (S ⊗[R] AddMonoidAlgebra R M) := Algebra.TensorProduct.instAlgebra
    let : Ring Raw[R, S, M, d] := Algebra.TensorProduct.instRing
    let : Algebra R Raw[R, S, M, d] := Algebra.TensorProduct.instAlgebra
    induction g using TensorProduct.inductionOn with
    | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
    | tmul a b =>
      induction a using TensorProduct.inductionOn with
      | add a₁ a₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, add_mul, map_add, h₁, h₂, map_add, add_mul]
      | tmul a m =>
        simp [raw, f, coneTensorCoefficient, Algebra.TensorProduct.tmul_mul_tmul]
  let g : data.grading w := ⟨raw, hraw⟩
  let hfv := coneTensorCoefficient_eq_zero_of_mem data c mb
  let L := LinearMap.mulRight R (s : S)
  have h := degreewiseCompletionLevelLift_mul_canonical Q n f hfv L w g hf x
  dsimp only [Q, n, f, hfv, L, g, raw, Subtype.coe_mk] at h
  rw [LinearMap.mulRight_apply] at h
  unfold coneBulkCoefficient
  with_reducible exact h

/-- The cone-bulk coefficient at `(c, mb)` is the level lift of the cone-tensor
coefficient at the coefficient level. -/
theorem coneBulkCoefficient_eq_levelLift
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (c : M)
    (mb : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    coneBulkCoefficient data c mb x =
      degreewiseCompletionLevelLift data.quotData (coneBulkCoefficientLevel wt c mb)
        (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
        (coneTensorCoefficient_eq_zero_of_mem data c mb) x := by
  unfold coneBulkCoefficient
  with_reducible exact Eq.refl _

/-- A coefficient whose curve class has weight below `T + 1` and whose bulk monomial
survives at level `T` is read at a level at most `T + 2`. -/
theorem coneBulkCoefficientLevel_le_of_surviving
    {M : Type} [AddCommMonoid M] {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (c : M) (mb : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]) (T : ℕ)
    (hwt : wt c < ((T + 1 : ℕ) : ℝ))
    (hb : ((∀ a : EvenIdx[d], (a.1.1 ≤ T + 1 → mb.1 a < T + 1) ∧
        (T + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ T + 1 ∧ 0 < T))) :
    coneBulkCoefficientLevel wt c mb ≤ T + 2 := by
  have hfloor : Nat.floor (max 0 (wt c)) ≤ T := by
    have hlt : Nat.floor (max 0 (wt c)) < T + 1 := by
      rw [Nat.floor_lt (le_max_left 0 (wt c))]
      exact max_lt (by exact_mod_cast Nat.succ_pos T) hwt
    omega
  have heven : mb.1.support.sup (fun a => max a.1.1 (mb.1 a)) ≤ T + 1 := by
    apply Finset.sup_le
    intro a ha
    have hne : mb.1 a ≠ 0 := Finsupp.mem_support_iff.mp ha
    by_cases haT : a.1.1 ≤ T + 1
    · exact max_le haT (by have h1 := (hb.1 a).1 haT; omega)
    · exact absurd ((hb.1 a).2 (by omega)) hne
  have hodd : mb.2.sup (fun a => a.1.1) ≤ T + 1 :=
    Finset.sup_le fun a ha => (hb.2 a ha).1
  show max (Nat.floor (max 0 (wt c)))
      (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) ≤
    T + 2
  refine max_le (le_trans hfloor (by omega)) ?_
  have hmax := max_le heven hodd
  omega

end HodgeAtoms.BlowupCoefficientRings
