module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stackLine_field_ne_zero

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Q : StackInGroupoids.{u}}

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "fib" K:max => Q.toSchPseudofunctor.obj (LocallyDiscrete.mk (op (pt K)))
local notation "tot" => Q.toSchPseudofunctor.CoGrothendieck
local notation "ringQ" => TauCeti.SheafOfModules.ringCatSheaf
  (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)

set_option backward.isDefEq.respectTransparency false in
/-- A single comparison acting with infinite order on the character and
finite order on the marked line forces their simultaneous weight to vanish. -/
theorem stackLine_fixed_torsion_weight_zero (P L : StackFiniteLocallyFreeModule Q)
    {K F : Type u} [Field K] [Field F] (x : fib K) (z : fib F)
    (hP : ∀ s, (P.pullback ⟨pt K,x⟩).rank s = 1)
    (hL : ∀ s, (L.pullback ⟨pt K,x⟩).rank s = 1)
    (b : P.carrier.val.obj (op (⟨pt K, x⟩ : tot))) (hb : b ≠ 0)
    (v : L.carrier.val.obj (op (⟨pt K, x⟩ : tot))) (hv : v ≠ 0)
    (f g : (⟨pt F, z⟩ : tot) ⟶ ⟨pt K, x⟩)
    (a : ℤ) (u : ((ringQ).obj.obj (op (⟨pt F,z⟩ : tot)))ˣ)
    (hp : P.carrier.val.map g.op b = (u ^ a).val • P.carrier.val.map f.op b)
    (hl : L.carrier.val.map g.op v = u.val • L.carrier.val.map f.op v)
    (t : Fˣ) (ht : ∀ j : ℤ, t ^ j = 1 → j = 0)
    (r : F) (m : ℕ) (hm : m ≠ 0) (hr : r ^ m = 1)
    (he : L.carrier.val.map g.op v = specSectionScalar (Q := Q) z t.val • L.carrier.val.map f.op v)
    (hd : P.carrier.val.map g.op b = specSectionScalar (Q := Q) z r • P.carrier.val.map f.op b) :
    a = 0 := by
  let E := specSectionScalar (Q := Q) z
  let U := Units.map E.symm.toMonoidHom u
  have htU : U = t := by
    apply Units.ext
    apply specSectionScalar_smul_injective L (x := z) (L.carrier.val.map f.op v)
      (stackLine_field_ne_zero L x z hL v hv f)
    have hu : E U.val = u.val := E.apply_symm_apply _
    exact (congrArg (fun c => c • L.carrier.val.map f.op v) hu).trans (hl.symm.trans he)
  have har : (U ^ a).val = r := by
    apply specSectionScalar_smul_injective P (x := z) (P.carrier.val.map f.op b)
      (stackLine_field_ne_zero P x z hP b hb f)
    have hu : E (U ^ a).val = (u ^ a).val := by
      unfold U
      rw [← map_zpow]
      exact E.apply_symm_apply _
    exact (congrArg (fun c => c • P.carrier.val.map f.op b) hu).trans (hp.symm.trans hd)
  have haz : a * (m : ℤ) = 0 := by
    apply ht
    rw [← htU, zpow_mul, zpow_natCast]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, har, hr, Units.val_one]
  exact (mul_eq_zero.mp haz).resolve_right (by exact_mod_cast hm)

end HodgeAtoms.Stack
