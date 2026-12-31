module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Fixed

/-!
# Subspaces of a group algebra stable under the points of the torus

Let `G` be a commutative group on which the characters `G →* ℂˣ` separate the elements. The points
`t : G →* ℂˣ` of the torus act on the group algebra by multiplying the monomial of `m` with `t m`.
A subspace which contains all translates of an element contains the monomials of its support.
-/

public section

namespace HodgeAtoms

/-- The translate of an element of a group algebra by a point `t` of the torus: the monomial of `m`
is multiplied by `t m`. -/
noncomputable def torusTwist {G : Type*} [CommMonoid G] (t : G →* ℂˣ) :
    MonoidAlgebra ℂ G →ₐ[ℂ] MonoidAlgebra ℂ G :=
  MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ G) G
    { toFun := fun m => MonoidAlgebra.single m (t m : ℂ)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun a b => by simp [MonoidAlgebra.single_mul_single] }

/-- The translate of a monomial. -/
theorem torusTwist_single {G : Type*} [CommMonoid G] (t : G →* ℂˣ) (m : G) (c : ℂ) :
    torusTwist t (MonoidAlgebra.single m c) = MonoidAlgebra.single m (c * (t m : ℂ)) := by
  simp [torusTwist, MonoidAlgebra.lift_single, MonoidAlgebra.smul_single]

/-- The translate of an element, as a sum of monomials. -/
theorem torusTwist_eq_sum {G : Type*} [CommMonoid G] (t : G →* ℂˣ) (g : MonoidAlgebra ℂ G) :
    torusTwist t g = ∑ m ∈ g.coeff.support,
      ((t m : ℂ) * g.coeff m) • MonoidAlgebra.single m (1 : ℂ) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single g]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [torusTwist_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one, mul_comm]

/-- A subspace of a group algebra which contains all translates of an element by the points of the
torus contains the monomials of the support of this element. -/
theorem single_mem_of_forall_torusTwist_mem {G : Type*} [CommGroup G]
    (hG : ∀ m m' : G, (∀ t : G →* ℂˣ, t m = t m') → m = m')
    (V : Submodule ℂ (MonoidAlgebra ℂ G)) {g : MonoidAlgebra ℂ G}
    (hg : ∀ t : G →* ℂˣ, torusTwist t g ∈ V) {m : G} (hm : g.coeff m ≠ 0) :
    MonoidAlgebra.single m (1 : ℂ) ∈ V := by
  classical
  by_contra hmV
  obtain ⟨l, hl, hlV⟩ := Submodule.exists_le_ker_of_notMem hmV
  let ev : G → ((G →* ℂˣ) →* ℂ) := fun a =>
    { toFun := fun t => (t a : ℂ)
      map_one' := by simp
      map_mul' := fun s t => by simp }
  have hev : Function.Injective ev := fun a b hab =>
    hG a b fun t => Units.ext (DFunLike.congr_fun hab t)
  have h1 := (linearIndependent_monoidHom (G →* ℂˣ) ℂ).comp ev hev
  have h2 := linearIndependent_iff'.1 h1 g.coeff.support
    (fun a => g.coeff a * l (MonoidAlgebra.single a 1)) (by
      funext t
      have h3 : l (torusTwist t g) = 0 := hlV (hg t)
      rw [torusTwist_eq_sum, map_sum] at h3
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h3]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]
      show g.coeff a * l (MonoidAlgebra.single a 1) * (t a : ℂ) = _
      ring) m (Finsupp.mem_support_iff.2 hm)
  exact (mul_ne_zero hm hl) h2

/-- The characters of a finitely generated free abelian group separate its elements. -/
theorem eq_of_forall_torusPoint_eq {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (m m' : Multiplicative M)
    (h : ∀ t : Multiplicative M →* ℂˣ, t m = t m') : m = m' := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  let u : ℂˣ := Units.mk0 2 two_ne_zero
  have hu (n : ℤ) (hn : u ^ n = 1) : n = 0 := by
    have h2 : ((u ^ n : ℂˣ) : ℂ) = 1 := by rw [hn, Units.val_one]
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0] at h2
    have h1 : (2 : ℝ) ^ n = 1 := Complex.ofReal_injective (by
      rw [Complex.ofReal_zpow, Complex.ofReal_one, Complex.ofReal_ofNat]
      exact h2)
    exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h1
  refine Multiplicative.toAdd.injective (b.repr.injective (Finsupp.ext fun j => ?_))
  have h3 := h ((zpowersHom ℂˣ u).comp
    (AddMonoidHom.toMultiplicative (b.coord j).toAddMonoidHom))
  have h4 : u ^ (b.repr m.toAdd j) = u ^ (b.repr m'.toAdd j) := h3
  have h5 := hu (b.repr m.toAdd j - b.repr m'.toAdd j) (by rw [zpow_sub, h4, mul_inv_cancel])
  omega

end HodgeAtoms
