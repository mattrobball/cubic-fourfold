module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.local_lift.slice

public section

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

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
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

/-- A dual section on the flat site has local preimages precisely when its
corresponding section on the stack does, tested on the base of the point. -/
theorem flatDualSection_local_lift_iff (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    (hc : IsFlatSectionComparison F hF hStk site hX c)
    {N₀ N₁ : StackFiniteLocallyFreeModule Xₛ} (δ : N₀.carrier ⟶ N₁.carrier)
    {D₀ D₁ : SheafOfModules.{1} (ringCatSheaf Rₑ)} (d : D₀ ⟶ D₁)
    (b₀ : et(N₀) ≅ D₀) (b₁ : et(N₁) ≅ D₁)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map
      (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom = b₀.hom ≫ d)
    {x : (Xₛ).toSchPseudofunctor.CoGrothendieck} {W : AsSmall.{1} F.CoGrothendieck}
    (κ : W ≅ (bC).obj x) (m : N₁.carrier.val.obj (op x)) :
    let L := Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
    (∃ R ∈ J𝒻 W, ∀ ⦃Z : AsSmall.{1} F.CoGrothendieck⦄ (r : Z ⟶ W), R r →
      ∃ a : (L.obj D₀).val.obj (op Z), (L.map d).val.app (op Z) a =
        (L.obj D₁).val.map r.op (flatDualSection F hF hStk site hX c b₁ m κ.hom)) ↔
      ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
        ∃ a : N₀.carrier.val.obj (op (restrictPoint x f)),
          δ.val.app (op (restrictPoint x f)) a = N₁.carrier.val.map (restrictPointMap x f).op m := by
  intro L
  let U := L ⋙ SheafOfModules.toSheaf (ringCatSheaf R𝒻) ⋙ sheafToPresheaf J𝒻 AddCommGrpCat.{1}
  let e₀ := c N₀ ≪≫ Functor.isoWhiskerLeft (bC).op (U.mapIso b₀)
  let e₁ := c N₁ ≪≫ Functor.isoWhiskerLeft (bC).op (U.mapIso b₁)
  let a := (PresheafOfModules.toPresheaf _).map δ.val
  let g := (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map
    (stackFiniteLocallyFree_toEtaleMap δ)
  have hn : Functor.whiskerRight a AddCommGrpCat.uliftFunctor.{1} ≫ (c N₁).hom =
      (c N₀).hom ≫ Functor.whiskerLeft (bC).op (U.map g) := hc.1 δ
  have he : Functor.whiskerRight a AddCommGrpCat.uliftFunctor.{1} ≫ e₁.hom =
      e₀.hom ≫ Functor.whiskerLeft (bC).op (U.map d) := by
    change _ ≫ (c N₁).hom ≫ Functor.whiskerLeft (bC).op (U.map b₁.hom) =
      ((c N₀).hom ≫ Functor.whiskerLeft (bC).op (U.map b₀.hom)) ≫ _
    have hh : g ≫ b₁.hom = b₀.hom ≫ d := hb
    erw [← Category.assoc, hn, Category.assoc, Category.assoc, ← Functor.whiskerLeft_comp,
      ← Functor.whiskerLeft_comp, ← U.map_comp, ← U.map_comp, hh]
  exact slice_local_lift_iff F hF hStk site a (U.map d) e₀ e₁ he κ m

end HodgeAtoms.Stack
