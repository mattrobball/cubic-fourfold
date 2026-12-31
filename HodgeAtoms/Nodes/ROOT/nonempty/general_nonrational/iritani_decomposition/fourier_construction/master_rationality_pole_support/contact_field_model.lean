module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinite_contact_fixed_stabilizer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_field_test

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Limits

theorem contact_field_model {S U : Scheme.{0}} (Y : Over S) {n : ℕ} (i : Fin n)
    (D : Y.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    {K : Type} [Field K] (h : U = pt K) (k : U ⟶ S)
    (ξ : MarkedMapObject Y.hom k n) (hs : PrestableMap.IsStableMap ξ.of.obj)
    (hi : ∀ j : ℕ, 0 < j → ∀ c : U, HasContactOrderGe ξ.of.obj.curve i
      (ξ.of.obj.map ≫ pullback.fst Y.hom k) D j c) :
    ∃ (l : pt K ⟶ S) (ξe : MarkedMapObject Y.hom l n),
      PrestableMap.IsStableMap ξe.of.obj ∧ HEq ξe.of.obj.curve ξ.of.obj.curve ∧
      HEq (ξe.of.obj.map ≫ pullback.fst Y.hom l) (ξ.of.obj.map ≫ pullback.fst Y.hom k) ∧
      ∀ j : ℕ, (D.comap (ξe.of.obj.map ≫ pullback.fst Y.hom l)).stalkIdeal
        (ξe.of.obj.curve.marking i (IsLocalRing.closedPoint K)) ≤ (IsLocalRing.maximalIdeal _) ^ j := by
  subst U
  refine ⟨k,ξ,hs,HEq.rfl,HEq.rfl,?_⟩
  intro j
  by_cases hj : 0 < j
  · exact (HasContactOrderGe_iff_stalkIdeal _ _ _ D hD j).mp (hi j hj _)
  rw [Nat.eq_zero_of_not_pos hj, pow_zero, Ideal.one_eq_top]
  exact le_top

end HodgeAtoms.Stack
