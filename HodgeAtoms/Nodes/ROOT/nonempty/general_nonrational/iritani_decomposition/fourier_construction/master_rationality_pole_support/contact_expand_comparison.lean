module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
public import TauCeti.FieldTheory.RatFunc.PowerTower
import StacksFrontier.FieldTheory.RatFuncIntDegree

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_expand_comparison {Q : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule Q)
    {K F : Type} [Field K] [Field F] (i : RatFunc K →+* F)
    (x : Q.toSchPseudofunctor.obj ⟨op (pt K)⟩)
    (y : Q.toSchPseudofunctor.obj ⟨op (pt (RatFunc K))⟩)
    (z : Q.toSchPseudofunctor.obj ⟨op (pt F)⟩)
    (δ : (⟨pt (RatFunc K),y⟩ : Q.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨pt K,x⟩)
    (p q : (⟨pt F,z⟩ : Q.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨pt (RatFunc K),y⟩)
    (hδ : δ.base = Spec.map (CommRingCat.ofHom (RatFunc.C : K →+* RatFunc K)))
    (hp : p.base = Spec.map (CommRingCat.ofHom i))
    (hq : q.base = Spec.map (CommRingCat.ofHom (i.comp (RatFunc.expand K 2).toRingHom)))
    (v : L.carrier.val.obj (op (⟨pt K,x⟩ : Q.toSchPseudofunctor.CoGrothendieck))) :
    let w := specSectionScalar (Q := Q) y RatFunc.X • L.carrier.val.map δ.op v
    L.carrier.val.map p.op w = L.carrier.val.map q.op w →
    ∃ t : Fˣ, (q ≫ δ).base = (p ≫ δ).base ∧ (∀ j : ℤ, t ^ j = 1 → j = 0) ∧
      L.carrier.val.map (p ≫ δ).op v =
        specSectionScalar (Q := Q) z t.val • L.carrier.val.map (q ≫ δ).op v := by
  intro w he
  have hx : i RatFunc.X ≠ 0 := fun h => RatFunc.X_ne_zero (i.injective (h.trans (map_zero i).symm))
  let t := Units.mk0 (i RatFunc.X) hx
  refine ⟨t, ?_, ?_, ?_⟩
  · change q.base ≫ δ.base = p.base ≫ δ.base
    rw [hp, hq, hδ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext c
    change i (RatFunc.expand K 2 (RatFunc.C c)) = i (RatFunc.C c)
    rw [RatFunc.expand_C]
  · have hn (n : ℕ) (h : t ^ n = 1) : n = 0 := by
      have hh : (RatFunc.X : RatFunc K) ^ n = 1 := by
        apply i.injective
        rw [map_pow, map_one]
        exact (Units.val_pow_eq_pow_val t n).symm.trans (congrArg Units.val h)
      have hd := congrArg RatFunc.intDegree hh
      rw [Stacks.ratFunc_intDegree_pow, RatFunc.intDegree_X, mul_one, RatFunc.intDegree_one] at hd
      exact_mod_cast hd
    intro j hj
    have hnat : t ^ j.natAbs = 1 := by
      cases j with
      | ofNat n => simpa using hj
      | negSucc n => simpa using hj
    exact Int.natAbs_eq_zero.mp (hn _ hnat)
  · have h := (specSectionScalar_map L p i hp RatFunc.X (L.carrier.val.map δ.op v)).symm.trans
      (he.trans (specSectionScalar_map L q _ hq RatFunc.X (L.carrier.val.map δ.op v)))
    have hX : (i.comp (RatFunc.expand K 2).toRingHom) RatFunc.X = i RatFunc.X * i RatFunc.X := by
      change i (RatFunc.expand K 2 RatFunc.X) = _
      rw [RatFunc.expand_X]
      change i (RatFunc.X ^ (2 : ℕ)) = _
      rw [pow_two, map_mul]
    rw [hX, map_mul, mul_smul, specSectionScalar_map_comp, specSectionScalar_map_comp] at h
    have cancel (b : L.carrier.val.obj (op (⟨pt F,z⟩ : Q.toSchPseudofunctor.CoGrothendieck))) :
        specSectionScalar (Q := Q) z (i RatFunc.X)⁻¹ •
          specSectionScalar (Q := Q) z (i RatFunc.X) • b = b := by
      rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hx, map_one, one_smul]
    exact ((cancel _).symm.trans (congrArg
      (fun b => specSectionScalar (Q := Q) z (i RatFunc.X)⁻¹ • b) h)).trans (cancel _)

end HodgeAtoms.Stack
