module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.additive_lift.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.unlocalize.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_expansion
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans DirectSum
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Rpol" => EquivariantChowCoefficients.{0} 1
local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "CH" X:max => (equivariantChowTotalModule X : Type _)

/-- Expand all fixed sources simultaneously. The same exponent clears the
localized summands and gives a polynomial identity of ordinary proper images
on the ambient stack, including for an empty family of components. -/
theorem bigJFixed_common_lifts {C : Type*} [Fintype C]
    (X : AffineEquivariantDMStack ℂ 1) (G : C → FppfSliceStack S)
    (hG : ∀ c, IsSeparatedDMFiniteType (Base(G c)))
    (proper : ∀ c, dmFiniteTypeProperStacks.IsProperStack (Base(G c))) :
    let F := fun c => trivialEquivariantDMStack (G c) (hG c) 1
    let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    let z := fun c (j : LocalizedTrivialActionBettiIndex 1 (G c)) =>
      DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup (F c) l) (j.2.1 : ℤ)
        (trivialEquivariantChowLift 1 (G c) (hG c) j.1.2 j.2.1 j.2.2)
    ∀ (i : ∀ c, (F c).action.action ⟶ X.action.action)
      (hi : ∀ c, IsProperMorphismDMStacks (F c).isDM X.isDM
        (coherentActionUnderlyingMap Tgrp (F c).stack (F c).action X.stack X.action (i c)))
      (x : ∀ c, LocalizedEquivariantChow (F c)) (e : ℕ)
      (y : ∀ c, CH (F c)) (v : CH X),
      (∀ c, algebraMap Rpol Lloc (g ^ e) • x c = LocalizedEquivariantChow.tmul (F c) 1 (y c)) →
      (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ e) v =
        ∑ c, equivariantChowTotalMap (F c) X id
          (equivariantChowPushforward (F c) X (i c) (hi c)) (y c) →
      ∃ (r : ℕ) (s : ∀ c, Finset (LocalizedTrivialActionBettiIndex 1 (G c)))
        (b : ∀ c, LocalizedTrivialActionBettiIndex 1 (G c) → Rpol),
        let w := fun c => ∑ j ∈ s c,
          equivariantOpCap (F c) (equivariantChowCoefficientMap (F c) (b c j)) (z c j)
        (∀ c, algebraMap Rpol Lloc (g ^ r) • x c = LocalizedEquivariantChow.tmul (F c) 1 (w c)) ∧
        (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ r) v =
          ∑ c, equivariantChowTotalMap (F c) X id
            (equivariantChowPushforward (F c) X (i c) (hi c)) (w c) := by
  classical
  intro F g z i hi x e y v hy h
  choose m s a ha using fun c => bigJFixed_lift_expansion (G c) (hG c) (proper c) (y c)
  let t := Finset.univ.sup m
  let b := fun c j => g ^ (t - m c) * a c j
  let cap (Z : AffineEquivariantDMStack ℂ 1) := (equivariantOpCap Z).comp (equivariantChowCoefficientMap Z)
  refine ⟨t+e,s,b,?_⟩
  intro w
  have hw (c : C) : cap (F c) (g ^ t) (y c) = w c := by
    have hm : m c ≤ t := Finset.le_sup (Finset.mem_univ c)
    have he : cap (F c) (g ^ m c) (y c) =
        ∑ j ∈ s c, cap (F c) (a c j) (z c j) := by
      rw [map_pow]
      exact ha c
    rw [show g ^ t = g ^ (t - m c) * g ^ m c by rw [← pow_add, Nat.sub_add_cancel hm],
      map_mul, mul_apply_eq_comp, he, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = cap (F c) (g ^ (t - m c) * a c j) (z c j)
    rw [map_mul (cap (F c)) (g ^ (t - m c)) (a c j)]
    rfl
  constructor
  · intro c
    rw [pow_add, map_mul, mul_smul, hy, ← hw]
    exact (LocalizedEquivariantChow.smul_tmul (F c) _ 1 (y c)).trans
      (LocalizedEquivariantChow.tmul_algebraMap (F c) _ 1 (y c))
  · rw [pow_add, mul_apply_eq_comp, h, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hw]
    change (cap X g ^ t) _ = _
    rw [← map_pow]
    change equivariantOpCap X (equivariantChowCoefficientMap X (g ^ t)) _ =
      equivariantChowTotalMap (F c) X id (equivariantChowPushforward (F c) X (i c) (hi c))
        (equivariantOpCap (F c) (equivariantChowCoefficientMap (F c) (g ^ t)) (y c))
    rw [← equivariantChowCoefficientMap_pullback (F c) X (i c) (g ^ t)]
    exact equivariantChowProperCap (F c) X (i c) (hi c) _ (y c)

end HodgeAtoms
