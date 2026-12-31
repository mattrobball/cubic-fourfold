module
public import Mathlib.Data.Complex.Basic
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.AtTopBot.Basic

public section
open CategoryTheory AlgebraicTopology Filter
namespace HodgeAtoms

/-- Evaluation of eventually constant scalar sequences extends linearly to all sequences. -/
theorem eventuallyConstantExtension :
    ∃ L : (ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ (x : ℕ → ℂ) c, (∀ᶠ n in atTop, x n = c) → L x = c := by
  classical
  let P : Submodule ℂ (ℕ → ℂ) :=
    { carrier := {x | ∃ c, ∀ᶠ n in atTop, x n = c}
      zero_mem' := ⟨0, Eventually.of_forall fun _ => rfl⟩
      add_mem' := by
        rintro x y ⟨c,h⟩ ⟨d,k⟩
        exact ⟨c+d, (h.and k).mono fun n hn => congrArg₂ (· + ·) hn.1 hn.2⟩
      smul_mem' := by
        rintro a x ⟨c,h⟩
        exact ⟨a*c, h.mono fun n hn => congrArg (a * ·) hn⟩ }
  have h (x : P) : ∃ c, ∀ᶠ n in atTop, x.val n = c := x.property
  choose e he using h
  have uniq (x : P) (c : ℂ) (hc : ∀ᶠ n in atTop, x.val n = c) : e x = c := by
    obtain ⟨n,h₁,h₂⟩ := ((he x).and hc).exists
    exact h₁.symm.trans h₂
  let f : P →ₗ[ℂ] ℂ :=
    { toFun := e
      map_add' := fun x y => uniq _ _ (((he x).and (he y)).mono fun n hn =>
        congrArg₂ (· + ·) hn.1 hn.2)
      map_smul' := fun a x => uniq _ _ ((he x).mono fun n hn => congrArg (a * ·) hn) }
  obtain ⟨L,hL⟩ := f.exists_extend
  refine ⟨L, fun x c hx => ?_⟩
  let y : P := ⟨x,c,hx⟩
  exact (LinearMap.congr_fun hL y).trans (uniq y c hx)

local notation "SC" X:arg k:arg => TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X k

/-- A class lifting separately to every space in a tower admits compatible lifts.
Extend the eventual value of the Kronecker pairings linearly on scalar sequences. -/
theorem compatibleCohomologyLift (X : ℕ → TopCat.{0}) (Y : TopCat.{0})
    (i : ∀ {n m : ℕ}, n ≤ m → (X n ⟶ X m))
    (j : ∀ n, Y ⟶ X n)
    (hi : ∀ {n m r : ℕ} (h : n ≤ m) (g : m ≤ r), i h ≫ i g = i (h.trans g))
    (hj : ∀ {n m : ℕ} (h : n ≤ m), j n ≫ i h = j m)
    (k : ℕ) (y : SC Y k)
    (h : ∀ n, ∃ x : SC (X n) k, (TopCat.singularCohomologyMap (j n) k).hom x = y) :
    ∃ x : ∀ n, SC (X n) k,
      (∀ {n m : ℕ} (g : n ≤ m), (TopCat.singularCohomologyMap (i g) k).hom (x m) = x n) ∧
      ∀ n, (TopCat.singularCohomologyMap (j n) k).hom (x n) = y := by
  classical
  obtain ⟨L,hL⟩ := eventuallyConstantExtension
  choose z hz using h
  let F := (singularHomologyFunctor (ModuleCat ℂ) k).obj (ModuleCat.of ℂ ℂ)
  let a (n m : ℕ) : SC (X n) k :=
    if g : n ≤ m then (TopCat.singularCohomologyMap (i g) k).hom (z m) else 0
  let D (Z : TopCat.{0}) := TopCat.singularCohomologyDualEquiv (k := ℂ) Z k
  have nat {Z W : TopCat.{0}} (f : Z ⟶ W) (b : SC W k) (v : F.obj Z) :
      D Z ((TopCat.singularCohomologyMap f k).hom b) v = D W b ((F.map f).hom v) := by
    unfold D
    rw [TopCat.singularCohomologyDualEquiv_apply, TopCat.singularCohomologyDualEquiv_apply]
    exact congrArg (fun u => u.hom v) (TopCat.singularKronecker_naturality f ℂ k b)
  let x (n : ℕ) := (D (X n)).symm
    (L.comp (LinearMap.pi (fun m => D (X n) (a n m))))
  have hx (n : ℕ) (v : F.obj (X n)) :
      D (X n) (x n) v = L (fun m => D (X n) (a n m) v) := by
    unfold x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨x, ?_, ?_⟩
  · intro n m g
    apply (D (X n)).injective
    apply LinearMap.ext
    intro v
    rw [nat, hx, hx, ← sub_eq_zero, ← map_sub]
    apply hL
    filter_upwards [eventually_ge_atTop m] with r hr
    rw [Pi.sub_apply, sub_eq_zero, ← nat]
    simp only [a, dif_pos hr, dif_pos (g.trans hr)]
    rw [← TopCat.singularCohomologyMap_comp_apply, hi]
  · intro n
    apply (D Y).injective
    apply LinearMap.ext
    intro v
    rw [nat, hx]
    apply hL
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [← nat]
    simp only [a, dif_pos hm]
    rw [← TopCat.singularCohomologyMap_comp_apply, hj, hz]

end HodgeAtoms
