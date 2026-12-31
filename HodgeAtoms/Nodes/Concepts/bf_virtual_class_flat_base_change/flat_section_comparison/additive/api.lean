module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison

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
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "chartPt(" A ")" =>
  Functor.elementsMk (A).object.V.obj (op (A).U) ((A).chart.inv.hom.app (op (A).U) (𝟙 (A).U))
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

/-- The section of the flat pullback of the dual of the term in degree minus one is additive
in the section of `N`. -/
theorem flatDualSection_neg_sum_sub (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    {N : StackFiniteLocallyFreeModule Xₛ} {D : SheafOfModules.{1} (ringCatSheaf Rₑ)} (b : et(N) ≅ D)
    {x : (Xₛ).toSchPseudofunctor.CoGrothendieck} {W : AsSmall.{1} F.CoGrothendieck} (κ : W ⟶ (bC).obj x)
    {n : ℕ} (s : Fin n → N.carrier.val.obj (op x)) (m : N.carrier.val.obj (op x)) :
    flatDualSection F hF hStk site hX c b (-(∑ i, s i) - m) κ =
      (∑ i, -flatDualSection F hF hStk site hX c b (s i) κ) - flatDualSection F hF hStk site hX c b m κ := by
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let P := ((Sheaf.modulePullback Rₑ R𝒻 v).obj D).val
  let Q := ((Sheaf.modulePullback Rₑ R𝒻 v).map b.hom).val
  let g := (c N).hom.app (op x)
  let up : N.carrier.val.obj (op x) →+ ULift.{1} (N.carrier.val.obj (op x)) :=
    { toFun := ULift.up, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let f : N.carrier.val.obj (op x) →+ P.obj (op W) :=
    (P.map κ.op).hom.toAddMonoidHom.comp
      ((Q.app (op ((bC).obj x))).hom.toAddMonoidHom.comp (g.hom.comp up))
  change f (-(∑ i, s i) - m) = (∑ i, -f (s i)) - f m
  rw [map_sub, map_neg, map_sum, Finset.sum_neg_distrib]

end HodgeAtoms.Stack
