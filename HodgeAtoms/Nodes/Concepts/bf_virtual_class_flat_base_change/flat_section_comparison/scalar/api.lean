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

/-- The section given by a section `a • m` is the image of `a` acting on the section given by `m`. -/
theorem flatDualSection_smul (hX : IsDeligneMumford Xₛ)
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
    (a : Scheme.Γ.obj (op x.base)) :
    flatDualSection F hF hStk site hX c b (show N.carrier.val.obj (op x) from
      (show (ringCatSheaf (StackBigFlatSite.structureSheaf (Xₛ).toSchPseudofunctor
        (Xₛ).isGroupoid)).obj.obj (op x) from a) • m) κ =
      (ringCatSheaf R𝒻).obj.map κ.op (show (ringCatSheaf R𝒻).obj.obj (op ((bC).obj x)) from
        (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
          (ULift.up a)) •
        flatDualSection F hF hStk site hX c b m κ := by
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let x' := (bC).obj x
  let M := ((Sheaf.modulePullback Rₑ R𝒻 v).obj D).val
  let B := ((Sheaf.modulePullback Rₑ R𝒻 v).map b.hom).val
  let y : ((Sheaf.modulePullback Rₑ R𝒻 v).obj et(N)).val.obj (op x') :=
    (show ((Sheaf.modulePullback Rₑ R𝒻 v).obj et(N)).val.obj (op x') from
      (c N).hom.app (op x) (ULift.up m))
  let r : (ringCatSheaf R𝒻).obj.obj (op x') :=
    (show (ringCatSheaf R𝒻).obj.obj (op x') from
      (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
        (ULift.up a))
  unfold flatDualSection
  have hsm := hc.2.1 N x h a m
  rw [hsm]
  have hlin : B.app (op x') (r • y) = r • B.app (op x') y :=
    LinearMap.map_smul (B.app (op x')).hom r y
  rw [hlin]
  exact PresheafOfModules.map_smul M κ.op r (B.app (op x') y)

end HodgeAtoms.Stack
