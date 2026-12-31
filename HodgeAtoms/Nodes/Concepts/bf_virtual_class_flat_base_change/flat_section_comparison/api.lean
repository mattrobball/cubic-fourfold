module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_pullback_sections

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

/-- The canonical comparison from the big flat to the small étale site identifies sections
of vector bundles with sections of the pullbacks of their étale modules, including their
values on the tautological points of scheme charts. -/
theorem exists_isFlatSectionComparison {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    ∃ c, IsFlatSectionComparison F hF hStk site hX c := by
  have hs := bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX
  obtain ⟨r, ⟨hΓ, hcomp⟩, _⟩ := hs.choose_spec
  refine exists_flatPullback_sections_pointValue F hF hStk site hX
    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) hs.choose ?_
  intro A
  obtain ⟨h, he⟩ := hΓ A
  refine ⟨h, fun s => ?_⟩
  exact (congrArg (eqToHom h).hom (hcomp _ A _).symm).trans (he s)


open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))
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

set_option backward.isDefEq.respectTransparency false in
/-- Transport a flat section comparison through a slice equivalence and two
dual term isomorphisms. The resulting markings intertwine the differential,
are linear in degree one and evaluate on the counit restriction of each section. -/
theorem exists_dualSections_of_flatComparison (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    (hc : IsFlatSectionComparison F hF hStk site hX c)
    {X : StackInGroupoids.{0}} (e : Bicategory.Equivalence (Xₛ).toSchPseudofunctor X.toSchPseudofunctor)
    {N₀ N₁ : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N₁.carrier)
    {D₀ D₁ : SheafOfModules.{1} (ringCatSheaf Rₑ)} (d : D₀ ⟶ D₁)
    (b₀ : et((stackFiniteLocallyFree_pullback e.hom N₀)) ≅ D₀) (b₁ : et((stackFiniteLocallyFree_pullback e.hom N₁)) ≅ D₁)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap e.hom δ)) ≫ b₁.hom = b₀.hom ≫ d) :
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    ∃ (τ : Pseudofunctor.CoGrothendieck.map e.inv ⋙ Pseudofunctor.CoGrothendieck.map e.hom ≅ 𝟭 X.toSchPseudofunctor.CoGrothendieck)
      (c₀ : N₀.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (Pseudofunctor.CoGrothendieck.map e.inv ⋙ bC).op ⋙
          ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj ((Sheaf.modulePullback Rₑ R𝒻 v).obj D₀)).obj)
      (c₁ : N₁.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (Pseudofunctor.CoGrothendieck.map e.inv ⋙ bC).op ⋙
          ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj ((Sheaf.modulePullback Rₑ R𝒻 v).obj D₁)).obj),
      (∀ x, (τ.hom.app x).base = 𝟙 x.base) ∧
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map δ.val) AddCommGrpCat.uliftFunctor.{1} ≫ c₁.hom =
        c₀.hom ≫ Functor.whiskerLeft (Pseudofunctor.CoGrothendieck.map e.inv ⋙ bC).op
          ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).map ((Sheaf.modulePullback Rₑ R𝒻 v).map d)).hom ∧
      (∀ x : X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (R𝒻).obj.obj (op ((Pseudofunctor.CoGrothendieck.map e.inv ⋙ bC).obj x)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))),
          ∀ (a : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x))
            (m : N₁.carrier.val.obj (op x)),
            c₁.hom.app (op x) (ULift.up (a • m)) =
              (show (ringCatSheaf R𝒻).obj.obj (op ((Pseudofunctor.CoGrothendieck.map e.inv ⋙ bC).obj x)) from
                (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _) (ULift.up a)) •
                (show ((Sheaf.modulePullback Rₑ R𝒻 v).obj D₁).val.obj
                    (op ((Pseudofunctor.CoGrothendieck.map e.inv ⋙ bC).obj x)) from
                  c₁.hom.app (op x) (ULift.up m))) ∧
      ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (m : N₁.carrier.val.obj (op x)),
        c₁.hom.app (op x) (ULift.up m) = ((Sheaf.modulePullback Rₑ R𝒻 v).map b₁.hom).val.app _
          ((c _).hom.app (op ((Pseudofunctor.CoGrothendieck.map e.inv).obj x))
            (ULift.up (N₁.carrier.val.map (τ.hom.app x).op m))) := by
  obtain ⟨τ, c₀, c₁, hτ, hv, h1, h2⟩ := exists_dualSections_value F hF hStk site
    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) c hc.1 hc.2.1 e δ d b₀ b₁ hb
  exact ⟨τ, c₀, c₁, hτ, h1, h2, hv⟩

/-- Evaluate the marked flat section by restricting the image of the lifted section. -/
theorem flatDualSection_apply (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    {N : StackFiniteLocallyFreeModule Xₛ} {D : SheafOfModules.{1} (ringCatSheaf Rₑ)} (b : et(N) ≅ D)
    {x : (Xₛ).toSchPseudofunctor.CoGrothendieck} (m : N.carrier.val.obj (op x))
    {W : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)} (κ : W ⟶ (bC).obj x) :
    flatDualSection F hF hStk site hX c b m κ =
    ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj D).val.map κ.op
    (((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).map b.hom).val.app (op ((bC).obj x))
      ((c N).hom.app (op x) (ULift.up m))) := by rfl

end HodgeAtoms.Stack
