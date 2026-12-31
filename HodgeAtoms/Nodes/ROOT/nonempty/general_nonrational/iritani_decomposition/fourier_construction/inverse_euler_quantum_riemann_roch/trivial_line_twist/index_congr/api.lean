module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total_commute
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.exp_product

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack

/-- Only the positive character operations of the index bundles enter the normalized twist. -/
theorem qrrTwistingOperationTotal_congr {Y : SmoothProjectiveComplexVariety} (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V V' : W → FiniteLocallyFreeSheaf Y.scheme)
    (h : ∀ i k, k ≠ 0 →
      stableMapIndexChernCharacterTotal n β ((normalChartEtaleModule Y.scheme).obj (V i).obj)
        (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V i)) k =
      stableMapIndexChernCharacterTotal n β ((normalChartEtaleModule Y.scheme).obj (V' i).obj)
        (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V' i)) k) (j : ℕ) :
    qrrTwistingOperationTotal n β W hW V j = qrrTwistingOperationTotal n β W hW V' j := by
  let R := Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m)
  let ch (U : W → FiniteLocallyFreeSheaf Y.scheme) (p : W × ℕ) : R :=
    stableMapIndexChernCharacterTotal n β ((normalChartEtaleModule Y.scheme).obj (U p.1).obj)
      (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (U p.1)) p.2
  let S (U : W → FiniteLocallyFreeSheaf Y.scheme) := Algebra.adjoin ℚ (Set.range (ch U))
  let T := Algebra.adjoin ℚ (Set.range (ch V) ∪ Set.range (ch V'))
  have hS (U) : IsMulCommutative (S U) := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact stableMapIndexChernCharacterTotal_commute _ _ _ _ a.2 b.2
  have hT : IsMulCommutative T := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) _ (⟨b, rfl⟩ | ⟨b, rfl⟩) _ <;>
      exact stableMapIndexChernCharacterTotal_commute _ _ _ _ a.2 b.2
  let _ : CommRing (S V) := { Algebra.semiringToRing ℚ with mul_comm := (hS V).is_comm.comm }
  let _ : CommRing (S V') := { Algebra.semiringToRing ℚ with mul_comm := (hS V').is_comm.comm }
  let _ : CommRing T := { Algebra.semiringToRing ℚ with mul_comm := hT.is_comm.comm }
  let f : S V →ₐ[ℚ] T := Subalgebra.inclusion (Algebra.adjoin_mono Set.subset_union_left)
  let g : S V' →ₐ[ℚ] T := Subalgebra.inclusion (Algebra.adjoin_mono Set.subset_union_right)
  let s (U : W → FiniteLocallyFreeSheaf Y.scheme) (i : W) (k : ℕ) : S U :=
    if k = 0 then 0 else
      ((-1 : ℚ) ^ k * ((k - 1).factorial : ℚ) * ((i : ℤ) : ℚ)⁻¹ ^ k) •
        (⟨ch U (i,k), Algebra.subset_adjoin ⟨(i,k), rfl⟩⟩ : S U)
  have heq : ∀ i k, k ≠ 0 → f (s V i k) = g (s V' i k) := by
    intro i k hk
    apply Subtype.ext
    simp only [s, ite_eq_right hk]
    exact congrArg (fun x : R => ((-1 : ℚ) ^ k * ((k - 1).factorial : ℚ) *
      ((i : ℤ) : ℚ)⁻¹ ^ k) • x) (h i k hk)
  have hm := coeff_prod_exp_subst_congr f g (s V) (s V') (fun _ => ite_eq_left rfl)
    (fun _ => ite_eq_left rfl) heq j
  unfold qrrTwistingOperationTotal
  exact congrArg (fun t : T => t.val) hm

end HodgeAtoms.Stack
