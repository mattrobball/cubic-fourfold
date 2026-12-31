module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- A map of mixed spaces that is cartesian over a smooth map of the bases is a map over the ground
field, flat of the relative dimension of the map of bases. -/
theorem exists_mixedRoof_map {m r : ℕ} {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) m v d) (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    {Q Q' : StackOver S}
    (p : StackOver.Hom Q (quotientStackOver (Grp.X GT(m)) (Over.mk (𝟙 S))))
    (q : StackOver.Hom Q' (quotientStackOver (Grp.X GT(r)) (Over.mk (𝟙 S))))
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hb₀ : b₀ ≫ b.pair.quotient.hom = a.pair.quotient.hom)
    {s : ℕ} (hs : SmoothOfRelativeDimension s b₀)
    (f : (a.mixed p).X.toSchPseudofunctor ⟶ (b.mixed q).X.toSchPseudofunctor)
    (t : f ≫ (StackOver.twoFibreProductSnd q b.classifying).left ≅
      (StackOver.twoFibreProductSnd p a.classifying).left ≫ schemeStackMap b₀)
    (ht : IsTwoCartesianWithCell (StackOver.twoFibreProductSnd q b.classifying).left
      (schemeStackMap b₀) f (StackOver.twoFibreProductSnd p a.classifying).left t) :
    ∃ τ : StackOver.Hom (a.mixed p) (b.mixed q), τ.left = f ∧
      IsFlatMorphismDMStacks τ.left ∧ IsPureRelativeDimensionDMStacks τ.left s := by
  have hsm : Smooth b₀ := SmoothOfRelativeDimension.smooth s b₀
  obtain ⟨τ, hτ⟩ : ∃ τ : StackOver.Hom (a.mixed p) (b.mixed q), τ.left = f := by
    refine ⟨StackOver.Hom.mk' f (fun V x => ?_), rfl⟩
    have h := hom_eq (yoneda.obj b.pair.quotient.left) ((t.hom.as.app ⟨op V⟩).toNatTrans.app x)
    refine ((StackOver.twoFibreProductSnd q b.classifying).str_app V
      ((f.app ⟨op V⟩).toFunctor.obj x)).symm.trans (Eq.trans ?_
        ((StackOver.twoFibreProductSnd p a.classifying).str_app V x))
    refine (congrArg (fun y : V ⟶ b.pair.quotient.left => y ≫ b.pair.quotient.hom) h).trans ?_
    change ((show V ⟶ a.pair.quotient.left from x.snd.down.as) ≫ b₀) ≫ b.pair.quotient.hom =
      (show V ⟶ a.pair.quotient.left from x.snd.down.as) ≫ a.pair.quotient.hom
    rw [Category.assoc, hb₀]
  refine ⟨τ, hτ, ?_⟩
  rw [hτ]
  exact isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap (isTwoCartesian_of_withCell ht))
    schemeStackMap_isFlatMorphismDMStacks
    (schemeStackMap_isPureRelativeDimensionDMStacks (φ := b₀) (n := s))

end HodgeAtoms
