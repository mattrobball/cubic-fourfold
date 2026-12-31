module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api

public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Identify a partial fraction witness for the restricted expansion with the
actual first component of the localized restriction. -/
theorem base_pole_restriction_of_expansion (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) (masterBlowup X I) := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X I)) :=
      complexPoint_continuousSMul (masterBlowup X I)
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    ∀ (f : LocalizedBorelLoopCohomology (ComplexPoint (masterBlowup X I)) ℂ)
      (a : ℤ → BorelCohomologyRing (ComplexPoint (masterBlowup X I)) ℂ),
      BorelLoopExpansionAtInfinity _ ℂ f a →
      (∃ v, FixedDivisorBorelPartialFractions (ComplexPoint X)
        (fun j : ℕ+ => localizedLambda (ComplexPoint X) - ((j : ℕ) : ℂ) • localizedZ (ComplexPoint X)) v ∧
        BorelLoopExpansionAtInfinity (ComplexPoint X) ℂ v
          (fun i => (masterBorelRestriction (R := ℂ) X I g (a i)).1)) →
      FixedDivisorBorelPartialFractions (ComplexPoint X)
        (fun k => -masterNormalFactorX X (k.val : ℤ)) (masterBorelRestrictionHom X I g f).1 := by
  let : ModObj (Grp.X T) (masterBlowup X I) := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint (masterBlowup X I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X I)) :=
    complexPoint_continuousSMul (masterBlowup X I)
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  rintro f a hf ⟨v, hv, he⟩
  have hX : ∀ (t : ℂˣ) (x : ComplexPoint X), Point.continuousMap g.infinityComponent (t • x) =
      t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hp := borelLoopExpansionAtInfinity_pullback (ComplexPoint X) (fun _ _ => rfl)
    (Point.continuousMap g.infinityComponent) hX f a hf
  simp only [masterBorelRestriction_apply X I g] at he
  have eq := borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint X) ℂ hp he
  have hd : (fun k : ℕ+ => -masterNormalFactorX X (k.val : ℤ)) =
      (fun j : ℕ+ => localizedLambda (ComplexPoint X) - ((j : ℕ) : ℂ) • localizedZ (ComplexPoint X)) := by
    funext j
    rw [masterNormalFactorX_def, Int.cast_natCast, zero_sub, neg_add, neg_neg, sub_eq_add_neg]
  rw [hd, masterBorelRestrictionHom_apply X I g]
  exact eq.symm ▸ hv

end HodgeAtoms
