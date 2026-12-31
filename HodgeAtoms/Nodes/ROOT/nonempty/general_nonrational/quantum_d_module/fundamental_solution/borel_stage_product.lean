module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.map_domain
import Mathlib.Algebra.Module.LinearMap.Rat
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import Mathlib.Algebra.Algebra.ZMod

public section
open scoped Classical
open Polynomial
namespace HodgeAtoms

theorem stage_signed_descendant {HW Hs I J : Type*} [LinearOrder I] [LinearOrder J]
    [AddCommGroup HW] [Module (Polynomial ℂ) HW] [AddCommGroup Hs] [Module ℂ Hs]
    (e : J ↪o I) (odd : I → Bool) (m : J →₀ ℕ)
    (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
    (res : HW →+ Hs) (hsurj : Function.Surjective res) (c : ℂ) (s : ℕ)
    (hP : ∀ x y, Bs (res x) (res y) = c * (BW x y).coeff s)
    (q : ℚ) (F : List I → Module.Dual (Polynomial ℂ) HW)
    (G : List J → Module.Dual ℂ Hs)
    (h : ∀ w y, G w (res y) = q • (c * (F (w.map e) y).coeff s)) :
    res (BW.symm (q • descendantBulkCoefficient odd (m.mapDomain e) F)) =
      Bs.symm (descendantBulkCoefficient (fun t => odd (e t)) m G) := by
  let T : Module.Dual (Polynomial ℂ) HW →ₗ[ℚ] Module.Dual ℂ Hs :=
    (Bs.toLinearMap.toAddMonoidHom.comp
      (res.comp BW.symm.toLinearMap.toAddMonoidHom)).toRatLinearMap
  have hw : (fun w : List J => (q • T) (F (w.map e))) = G := by
    funext w
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := hsurj z
    change q • Bs (res (BW.symm (F (w.map e)))) (res y) = _
    rw [hP, BW.apply_symm_apply, h]
  rw [descendantBulkCoefficient_mapDomain_strictMono ⇑e e.strictMono]
  apply Bs.injective
  rw [Bs.apply_symm_apply]
  change T (q • descendantBulkCoefficient (odd ∘ e) m (fun w => F (w.map e))) = _
  rw [map_smul]
  exact (descendantBulkCoefficient_map (q • T) (odd ∘ e) m
    (fun w => F (w.map e))).trans (congrArg (descendantBulkCoefficient (odd ∘ e) m) hw)

theorem gradedProductCoefficient_stage {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [DirectSum.GRing M]
    [Module (Polynomial ℂ) (DirectSum ℕ M)] {Hs : Type} [AddCommGroup Hs] [Module ℂ Hs]
    {D I J : Type} [LinearOrder I] [LinearOrder J] (e : J ↪o I) (odd : I → Bool)
    (m : J →₀ ℕ) (BW : DirectSum ℕ M ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) (DirectSum ℕ M))
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
    (res : DirectSum ℕ M →+ Hs) (hsurj : Function.Surjective res) (c : ℂ) (s : ℕ)
    (hP : ∀ x y, Bs (res x) (res y) = c * (BW x y).coeff s)
    (bulk : I → DirectSum ℕ M)
    (cor : D → ℕ → List (DirectSum ℕ M) → Module.Dual (Polynomial ℂ) (DirectSum ℕ M))
    (d : D) (aOdd : Bool) (a b : DirectSum ℕ M) (k : ℕ)
    (hb : ∃ v : M k, b = DirectSum.of M k v) (hne : b ≠ 0)
    (G : List J → Module.Dual ℂ Hs) :
    let n := TauCeti.oddDegree (fun t => if odd (e t) then (1 : ZMod 2) else 0) m
    (∀ w y, G w (res y) = ((-1 : ℚ) ^ (if Odd k ∧ Odd n then 1 else 0)) •
      (c * (cor d 0 (a :: b :: (w.map e).map bulk) y).coeff s)) →
    res (EquivariantConnection.gradedProductCoefficient BW odd bulk cor aOdd a b d (m.mapDomain e)) =
      ((-1 : ℤ) ^ (if aOdd then n else 0)) •
        Bs.symm (descendantBulkCoefficient (fun t => odd (e t)) m G) := by
  intro n h
  have hn : TauCeti.oddDegree (EquivariantConnection.parity odd) (m.mapDomain e) = n := by
    dsimp only [n]
    rw [TauCeti.oddDegree_apply, TauCeti.oddDegree_apply,
      Finsupp.sum_mapDomain_index_inj e.injective]
    simp only [EquivariantConnection.parity_apply]
  obtain ⟨v,rfl⟩ := hb
  have hv : v ≠ 0 := by
    intro hzero
    exact hne (by rw [hzero, map_zero])
  rw [EquivariantConnection.gradedProductCoefficient_eq, hn, DirectSum.support_of _ _ hv,
    Finset.sum_singleton, DirectSum.of_eq_same, map_zsmul]
  exact congrArg (fun z : Hs => ((-1 : ℤ) ^ (if aOdd then n else 0)) • z)
    (stage_signed_descendant e odd m BW Bs res hsurj c s hP _
      (fun w => cor d 0 (a :: DirectSum.of M k v :: w.map bulk)) G h)


open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

theorem ordinary_stage_product {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [DirectSum.GRing M]
    [Module (Polynomial ℂ) (DirectSum ℕ M)] {D I : Type} [LinearOrder I]
    (Y : SmoothProjectiveComplexVariety) {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (e : Fin N ↪o I) (odd : I → Bool)
    (BW : DirectSum ℕ M ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) (DirectSum ℕ M))
    (res : DirectSum ℕ M →+ OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hsurj : Function.Surjective res) (c : ℂ) (s : ℕ)
    (hP : ∀ x y, B (res x) (res y) = c * (BW x y).coeff s)
    (bulk : I → DirectSum ℕ M) (hbulk : ∀ t, b t = res (bulk (e t)))
    (corW : D → ℕ → List (DirectSum ℕ M) → Module.Dual (Polynomial ℂ) (DirectSum ℕ M))
    (d : D) (ds : effectiveNumericalCurveClasses Y.structureMap)
    (hC : ∀ xs y, cor ds 0 (xs.map res) (res y) = c * (corW d 0 xs y).coeff s)
    (i t : Fin N) (x : DirectSum ℕ M) (hx : ∃ v : M (deg t), x = DirectSum.of M (deg t) v)
    (ht : b t = res x) (m : Fin N →₀ ℕ) :
    let n := TauCeti.oddDegree (fun u => if odd (e u) then (1 : ZMod 2) else 0) m
    res (EquivariantConnection.gradedProductCoefficient BW odd bulk corW
      (odd (e i)) (bulk (e i)) x d (m.mapDomain e)) =
      ((-1 : ℤ) ^ (if odd (e i) then n else 0)) •
        B.symm (descendantBulkCoefficient (fun u => odd (e u)) m (fun w =>
          cor ds 0 (b i :: gradedSign (fun k => Odd k ∧ Odd n) (b t) :: w.map b))) := by
  intro n
  have hne : x ≠ 0 := by
    intro h
    exact b.ne_zero t (ht.trans (by rw [h, map_zero]))
  refine gradedProductCoefficient_stage e odd m BW B res hsurj c s hP bulk corW d
    (odd (e i)) (bulk (e i)) x (deg t) hx hne _ ?_
  intro w y
  have he : (bulk (e i) :: x :: (w.map e).map bulk).map res = b i :: b t :: w.map b := by
    have hmap : res ∘ bulk ∘ e = ⇑b := funext fun u => (hbulk u).symm
    simp only [List.map_cons, List.map_map, hmap, ← ht, ← hbulk]
  have hcorr := hC (bulk (e i) :: x :: (w.map e).map bulk) y
  rw [he] at hcorr
  rw [gradedSign_basis Y b deg hb]
  have hscale (r : ℂ) :
      cor ds 0 (b i :: (r • b t) :: w.map b) = r • cor ds 0 (b i :: b t :: w.map b) :=
    ordinaryCor_smul_insert Y B cor hIn ds 0 [b i] (w.map b) r (b t)
  rw [hscale, LinearMap.smul_apply, hcorr]
  by_cases h : Odd (deg t) ∧ Odd n
  · simp only [n] at h ⊢
    simp [h]
  · simp only [n] at h ⊢
    simp [h]

end HodgeAtoms
