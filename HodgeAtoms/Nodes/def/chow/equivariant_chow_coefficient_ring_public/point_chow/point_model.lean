module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.chern_add
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.fundamental_class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.point_stage
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.chern_commute
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

open Stacks.Chow

/-- A single approximation realizes all degrees at least minus p, including
the character actions between consecutive degrees in that range. -/
theorem equivariantChowPoint_projective_model (p : ℕ) (k : Type u) [Field k] (r : ℕ) :
    let P := equivariantChowPoint (k := k) r
    let φ := equivariantChowCoefficientHom (k := k) (r := r)
    let z := equivariantChowFundamentalClass P 0 (equivariantChowPoint_nonempty k r)
    ∃ n : ℕ, p ≤ n ∧
      ∃ F : ∀ d : ℤ, chowGroup (fieldChowSituation k) (sX_r k n r) d →
          (⨁ i : ℤ, EquivariantChowGroup P i),
        (∀ i d : ℤ, -(p : ℤ) ≤ i → i + ((r * n : ℕ) : ℤ) = d →
          ∃ E : (ℚ ⊗[ℤ] chowGroup (fieldChowSituation k) (sX_r k n r) d) ≃ₗ[ℚ]
            EquivariantChowGroup P i, ∀ x, F d x = inc[P, i] (E ((1 : ℚ) ⊗ₜ[ℤ] x))) ∧
        F _ (fundamentalChowClass (fieldChowSituation k) (sX_r k n r)
          ((r * n : ℕ) : ℤ)) = inc[P, 0] z ∧
        ∀ (j : Fin r) (d : ℤ), ((r * n : ℕ) : ℤ) - p ≤ d →
          ∀ x : chowGroup (fieldChowSituation k) (sX_r k n r) (d + 1),
            let χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
              Finsupp.single (ULift.up j) (1 : ℤ)
            equivariantChowOperatorAt (φ (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] χ))).val P (𝟙 _)
              (F (d + 1) x) = F d ((invCap (fieldChowSituation k) (sX_r k n r)
                (productProjLine k n r j)).capOnChow (fieldChowSituation k) (sX_r k n r) d x) := by
  intro P φ z
  let hP := equivariantChowPoint_nonempty k r
  let n := max p (P.toStackOver.chowDimension + p).toNat
  have hn : P.toStackOver.chowDimension + p ≤ (n : ℤ) := by unfold n; omega
  obtain ⟨a, ha, hdim, G, htop, hs⟩ :=
    equivariantChowPoint_projective_stage (k := k) (r := r) n
      (by change P.toStackOver.chowDimension < _; omega)
  let q := stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) P.stack P.action
  let X := a.mixed q
  let N : ℤ := ↑(r*n)
  let D (i : ℤ) := i + (a.pair.dimension : ℤ) - r
  have hd (i : ℤ) : D i = i + N := by
    unfold D N
    rw [hdim, Nat.mul_succ, Nat.cast_add]
    omega
  have stable (i : ℤ) (hi : -(p : ℤ) ≤ i) : P.toStackOver.chowDimension - i < a.codim := by
    rw [ha]
    omega
  let A (i : ℤ) (hi : -(p : ℤ) ≤ i) :
      EdidinGrahamStablePair (K := k) r i P.toStackOver.chowDimension :=
    ⟨a.codim, stable i hi, a.pair, a.classifying, a.classifies⟩
  let V (i : ℤ) (hi : -(p : ℤ) ≤ i) :
      EquivariantChowGroup P i ≃ₗ[ℚ] rationalChowGroup X.X (D i) :=
    equivariantChowEval P i hP (A i hi)
  let F (d : ℤ) (x : chowGroup (fieldChowSituation k) (sX_r k n r) d) :=
    if h : -(p : ℤ) ≤ d - N then inc[P, d-N] ((V _ h).symm
      (rationalChowReindex (by rw [hd]; omega : d = D (d-N)) (G d ((1 : ℚ) ⊗ₜ[ℤ] x))))
    else 0
  have reprF (i d : ℤ) (hi : -(p : ℤ) ≤ i) (h : d = D i) (x) :
      F d x = inc[P, i] ((V i hi).symm (rationalChowReindex h (G d ((1 : ℚ) ⊗ₜ[ℤ] x)))) := by
    have he : i = d - N := by rw [hd] at h; omega
    subst i
    exact dite_eq_left hi
  refine ⟨n, le_max_left _ _, F, ?_, ?_, ?_⟩
  · intro i d hi he
    have h : d = D i := he.symm.trans (hd i).symm
    clear he
    subst d
    exact ⟨(G _).trans (V i hi).symm, fun x => reprF i _ hi rfl x⟩
  · have h : N = D 0 := by rw [hd, zero_add]
    have hi : -(p : ℤ) ≤ 0 := by omega
    refine (reprF 0 _ hi h _).trans (congrArg (inc[P, 0]) ?_)
    apply (V 0 hi).symm_apply_eq.mpr
    exact (congrArg (rationalChowReindex h) htop).trans
      ((closedSubstackFundamentalChowClass_reindex (X := X) ((P.comparisons 0).mixedDM a)
        (ClosedSubstack.top _) h).trans (equivariantChowFundamentalClass_eval P 0 hP a).symm)
  · intro j d hbound x χ
    let i := d + 1 - N
    change N - p ≤ d at hbound
    have hi : -(p : ℤ) ≤ i := by unfold i; omega
    have hi' : -(p : ℤ) ≤ i - 1 := by unfold i; omega
    have hu : d+1 = D i := by rw [hd]; unfold i; omega
    have hv : d = D (i-1) := by rw [hd]; unfold i; omega
    let t : EquivariantChowTest P := ⟨P, 𝟙 _⟩
    let L := torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ
    let B := stackFiniteLocallyFree_pullback q.left L
    let f := stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) P.stack P.stack P.action P.action (𝟙 _)
    let C := (Classical.choose (equivariantChernOperations_compatible (K := k))) X
      ((P.comparisons 0).mixedDM a)
      (stackFiniteLocallyFree_pullback ((a.toQuotient q).left.vcomp f.left) B) 1
    have transport {u v w : ℤ} (h : u = v) (e : v - 1 = w) (y : rationalChowGroup X.X u) :
        rationalChowReindex e (C v (rationalChowReindex h y)) =
          rationalChowReindex (by omega : u - 1 = w) (C u y) := by
      subst v
      rfl
    let y := G (d+1) ((1 : ℚ) ⊗ₜ[ℤ] x)
    have hstep := equivariantChowChernClass_apply_lof_of_rank_one B t i hP (A i hi)
      (stable _ hi') ((V i hi).symm (rationalChowReindex hu y))
    unfold φ
    rw [equivariantChowCoefficientHom_gen, equivariantChowHomogeneousOperation_coe,
      reprF i _ hi hu, reprF (i-1) _ hi' hv]
    refine hstep.trans (congrArg (inc[P, i-1]) (congrArg (V (i-1) hi').symm ?_))
    have he : D i - 1 = D (i-1) := by unfold D; omega
    refine (congrArg (fun w => rationalChowReindex he (C (D i) w))
      ((V i hi).apply_symm_apply (rationalChowReindex hu y))).trans ?_
    exact (transport hu he y).trans
      ((rationalChowReindex_trans_apply (by omega : d+1-1 = d) hv (C (d+1) y)).symm.trans
        (congrArg (rationalChowReindex hv) (hs j d x)))

end HodgeAtoms.Stack
