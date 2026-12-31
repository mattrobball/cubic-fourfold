module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_half
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_separating_point

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "SpecC" => Spec (CommRingCat.of ℂ)

/-- At the point of coordinate two, two different characters take values whose
difference is a unit. -/
theorem bigJFixed_two_point_sep
    (z : Over.mk (𝟙 SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (a b : Fin 1 → ℤ) (hab : a ≠ b) :
    IsUnit ((Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC a) -
      (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC b)) := by
  have h0 : a 0 - b 0 ≠ 0 := by
    intro eq
    apply hab
    funext j
    rw [Subsingleton.elim j 0]
    exact sub_eq_zero.mp eq
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hne : (2 : ℂ) ^ a 0 ≠ (2 : ℂ) ^ b 0 := by
    intro eq
    have h1 := bigJFixed_two_zpow_zpow_ne_one (a 0 - b 0) 1 h0 one_ne_zero
    rw [zpow_one, zpow_sub₀ h2, eq] at h1
    exact h1 (div_self (zpow_ne_zero _ h2))
  have h := (IsUnit.mk0 _ (sub_ne_zero.mpr hne)).map
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  rw [map_sub] at h
  rw [hz, hz]
  exact h

/-- At the point of coordinate two, the character retract of the shifted smoothing conormal
is the whole object at the weight of the action and zero at every other weight. -/
theorem bigJFixed_smoothing_point {Q : StackOver SpecC} (hQ : IsDeligneMumford Q.X)
    (z : Over.mk (𝟙 SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    {I : Type*} [DecidableEq I] (c : I → Fin 1 → ℤ) (hc : Function.Injective c)
    {L : DifferentialStackModules Q.X} {Wp : D[Q.X]}
    (e : Wp ≅ ((DerivedCategory.singleFunctor _ 0).obj L)⟦(1 : ℤ)⟧) (κ i : I) :
    ∃ P : Retract (((DerivedCategory.singleFunctor _ 0).obj (if i = κ then L else 0))⟦(1 : ℤ)⟧) Wp,
      P.r ≫ P.i = (if i = κ then 𝟙 Wp else 0) ∧
      bigJFixed_spectral_retract
        (derivedUnitAction (Z := Q.X)
            (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) (c κ)) Wp -
          derivedUnitAction (Z := Q.X)
            (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) (c i)) Wp) P :=
  bigJFixed_smoothing_retract κ e
    (fun j => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) (c j)) Wp) _ rfl
    (fun j hj => bigJFixed_point_scalar Q hQ z (c κ) (c j)
      (bigJFixed_two_point_sep z hz _ _ (fun h => hj (hc h).symm)) Wp) i

end HodgeAtoms.Stack
