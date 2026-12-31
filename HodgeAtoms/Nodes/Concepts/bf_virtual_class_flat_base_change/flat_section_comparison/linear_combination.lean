module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison.scalar.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison.additive.api

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

/-- The section given by a linear combination of sections with function coefficients is the
corresponding linear combination of the sections. -/
theorem flatDualSection_linear_combination (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    (hc : IsFlatSectionComparison F hF hStk site hX c)
    {N : StackFiniteLocallyFreeModule Xₛ} {D : SheafOfModules.{1} (ringCatSheaf Rₑ)} (b :
      et(N) ≅ D)
    {x : (Xₛ).toSchPseudofunctor.CoGrothendieck} (m : N.carrier.val.obj (op x))
    {W : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)} (κ : W ⟶ (bC).obj x)
    (h : (R𝒻).obj.obj (op ((bC).obj x)) = CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))))
    {n : ℕ} (a : Fin n → Scheme.Γ.obj (op x.base))
    (s : Fin n → N.carrier.val.obj (op x)) :
    flatDualSection F hF hStk site hX c b
      (-(∑ i, (show (ringCatSheaf (StackBigFlatSite.structureSheaf (Xₛ).toSchPseudofunctor
        (Xₛ).isGroupoid)).obj.obj (op x) from a i) • s i) - m) κ =
      (∑ i, (-(ringCatSheaf R𝒻).obj.map κ.op (show (ringCatSheaf R𝒻).obj.obj (op ((bC).obj
    x)) from
        (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
          (ULift.up (a i)))) • flatDualSection F hF hStk site hX c b (s i) κ) -
      flatDualSection F hF hStk site hX c b m κ := by
  let r : Fin n → (ringCatSheaf R𝒻).obj.obj (op ((bC).obj x)) := fun i =>
    (show (ringCatSheaf R𝒻).obj.obj (op ((bC).obj x)) from
      (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
        (ULift.up (a i)))
  let t : Fin n → N.carrier.val.obj (op x) := fun i =>
    (show N.carrier.val.obj (op x) from
      (show (ringCatSheaf (StackBigFlatSite.structureSheaf (Xₛ).toSchPseudofunctor
        (Xₛ).isGroupoid)).obj.obj (op x) from a i) • s i)
  have hleft : flatDualSection F hF hStk site hX c b
      (-(∑ i, (show (ringCatSheaf (StackBigFlatSite.structureSheaf (Xₛ).toSchPseudofunctor
        (Xₛ).isGroupoid)).obj.obj (op x) from a i) • s i) - m) κ =
      flatDualSection F hF hStk site hX c b (-(∑ i, t i) - m) κ := rfl
  rw [hleft, flatDualSection_neg_sum_sub F hF hStk site hX c b κ t m]
  refine congrArg (fun z => z - flatDualSection F hF hStk site hX c b m κ) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsm := flatDualSection_smul F hF hStk site hX c hc b (s i) κ h (a i)
  calc - flatDualSection F hF hStk site hX c b (t i) κ
      = - flatDualSection F hF hStk site hX c b
          (show N.carrier.val.obj (op x) from
            (show (ringCatSheaf (StackBigFlatSite.structureSheaf (Xₛ).toSchPseudofunctor
              (Xₛ).isGroupoid)).obj.obj (op x) from a i) • s i) κ := rfl
    _ = - ((ringCatSheaf R𝒻).obj.map κ.op (r i) •
          flatDualSection F hF hStk site hX c b (s i) κ) := congrArg Neg.neg hsm
    _ = (-(ringCatSheaf R𝒻).obj.map κ.op (r i)) •
          flatDualSection F hF hStk site hX c b (s i) κ := (neg_smul _ _).symm

end HodgeAtoms.Stack
