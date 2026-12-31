module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_ring.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_transport
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# Module equivalence along the big flat site comparison

The ring sheaf on the points of a stack `X` identifies with the restriction of the ring sheaf
of the small model of the big flat site of `F`. Pushforward of module sheaves along this dense
site equivalence is therefore an equivalence of module categories.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- For a groupoid-valued pseudofunctor `F` over a scheme `S` and an equivalence `g` from a
stack `X` to the extension of `F`, pushforward of module sheaves between the small model of
the big flat site of `F` and the big flat site of `X` is an equivalence. -/
theorem pointsToBigFlat_module_isEquivalence {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    {X : StackInGroupoids.{0}} (g : X.toSchPseudofunctor ⟶ sliceExtension F)
    (hg : (Pseudofunctor.CoGrothendieck.map g).IsEquivalence) :
    let b := Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison F ⋙
      (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
    letI : b.IsDenseSubsite
        ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
          Scheme.fppfTopology)
        ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology) :=
      pointsToBigFlat_isDenseSubsite F hF site g hg
    let R := TauCeti.SheafOfModules.ringCatSheaf site.structureSheafAsSmall.{0, 1, 1}
    let S := TauCeti.SheafOfModules.ringCatSheaf
      (commRingSheafUniverseLift.{1, 0, 0, 1}
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))
    ∃ h : S.obj = b.op ⋙ R.obj,
      (SheafOfModules.pushforward.{1} (F := b) (R := R) (S := S)
        ⟨eqToHom h⟩).IsEquivalence := by
  dsimp only
  let b : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor ⥤
      AsSmall.{1} F.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison F ⋙
      (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
  let J := (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
  letI : b.IsDenseSubsite J K := pointsToBigFlat_isDenseSubsite F hF site g hg
  letI : b.IsEquivalence := pointsToBigFlat_isEquivalence F g hg
  let R := TauCeti.SheafOfModules.ringCatSheaf site.structureSheafAsSmall.{0, 1, 1}
  let S := TauCeti.SheafOfModules.ringCatSheaf
    (commRingSheafUniverseLift.{1, 0, 0, 1}
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))
  have hS : S.obj =
      (commRingSheafUniverseLift.{1, 0, 0, 1}
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.comp
        (forget₂ CommRingCat RingCat.{1}) := by
    dsimp only [S, TauCeti.SheafOfModules.ringCatSheaf]
    rw [CategoryTheory.sheafCompose_obj_obj]
  have hR : R.obj =
      site.structureSheafAsSmall.{0, 1, 1}.obj.comp
        (forget₂ CommRingCat RingCat.{1}) := by
    dsimp only [R, TauCeti.SheafOfModules.ringCatSheaf]
    rw [CategoryTheory.sheafCompose_obj_obj]
  have hring := pointsToBigFlat_ring_eq F hF site g
  have h : S.obj = b.op ⋙ R.obj := by
    calc
      S.obj = (commRingSheafUniverseLift.{1, 0, 0, 1}
          (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.comp
          (forget₂ CommRingCat RingCat.{1}) := hS
      _ = (b.op ⋙ site.structureSheafAsSmall.{0, 1, 1}.obj).comp
          (forget₂ CommRingCat RingCat.{1}) := by rw [hring.symm]
      _ = b.op ⋙ (site.structureSheafAsSmall.{0, 1, 1}.obj.comp
          (forget₂ CommRingCat RingCat.{1})) :=
            CategoryTheory.Functor.assoc b.op _ _
      _ = b.op ⋙ R.obj := by rw [hR]
  refine ⟨h, ?_⟩
  exact modulePushforward_isEquivalence_of_ring_eq (J := J) (K := K) b S R (eqToIso h)

end HodgeAtoms.Stack
