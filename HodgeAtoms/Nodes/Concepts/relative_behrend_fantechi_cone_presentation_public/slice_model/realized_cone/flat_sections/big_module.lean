module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.ring_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.lift_module_sections

/-!
# A module on the big flat site of a stack over a base as a module on the small one

Let `F` be a stack over schemes over `S` and let `N` be a sheaf of modules on the big flat site of
its extension to all schemes. This file defines the sheaf of modules on the small big flat site of
`F` with the same sections in the next universe, and computes its sections at the points of `F`
which come from points of the extension.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

/-- The module on the small big flat site of `F` with the lifted sections of `N`. -/
def bigFlatModule (N : SheafOfModules.{0} (ringCatSheaf (StackBigFlatSite.structureSheaf
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      (StackOver.ofSlice F hF hStk).X.isGroupoid))) :
    SheafOfModules.{1} (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})) :=
  haveI := bigFlatToTotal_isContinuous F hF hStk site
  liftModule.{0, 0, 1, 0, 1, 1, 1, 1} (bigFlatToTotal F) (bigFlatRingMap F hF hStk site)
    (fun g a => bigFlatRingMap_natural F hF hStk site g a) N

/-- The map of modules on the small big flat site of `F` given by a map of modules. -/
def bigFlatModuleMap {N N' : SheafOfModules.{0} (ringCatSheaf (StackBigFlatSite.structureSheaf
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      (StackOver.ofSlice F hF hStk).X.isGroupoid))} (f : N ⟶ N') :
    bigFlatModule F hF hStk site N ⟶ bigFlatModule F hF hStk site N' :=
  haveI := bigFlatToTotal_isContinuous F hF hStk site
  liftModuleMap.{0, 0, 1, 0, 1, 1, 1, 1} (bigFlatToTotal F) (bigFlatRingMap F hF hStk site)
    (fun g a => bigFlatRingMap_natural F hF hStk site g a) f

/-- The sections of a module at a point `x` of the extension are the sections of its lift at the
point of `F` defined by `x`, compatibly with restriction, maps of modules and scalars. Sections which
restrict to a basis over every point above `x` give sections with the same property. -/
theorem exists_bigFlatModule_sections :
    ∃ e : ∀ (N : SheafOfModules.{0} (ringCatSheaf (StackBigFlatSite.structureSheaf
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
          (StackOver.ofSlice F hF hStk).X.isGroupoid))) (x : (sliceExtension F).CoGrothendieck),
        N.val.obj (op x) ≃+ (bigFlatModule F hF hStk site N).val.obj
          (op ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)),
      (∀ (N : _) {x x' : (sliceExtension F).CoGrothendieck} (g : x' ⟶ x) (m : N.val.obj (op x)),
        (bigFlatModule F hF hStk site N).val.map
            ((sliceExtensionTotalComparison F ⋙ AsSmall.up).map g).op (e N x m) =
          e N x' (N.val.map g.op m)) ∧
      (∀ {N N' : _} (f : N ⟶ N') (x : (sliceExtension F).CoGrothendieck) (m : N.val.obj (op x)),
        (bigFlatModuleMap F hF hStk site f).val.app _ (e N x m) = e N' x (f.val.app (op x) m)) ∧
      (∀ (N : _) (x : (sliceExtension F).CoGrothendieck)
        (h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
            (op ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))))
        (a : Scheme.Γ.obj (op x.base)) (m : N.val.obj (op x)),
        e N x ((show (ringCatSheaf (StackBigFlatSite.structureSheaf
            (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
            (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.obj (op x) from a) • m) =
          (show (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
              (op ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)) from
            (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
              (ULift.up a)) • e N x m) ∧
      ∀ (N : _) (x : (sliceExtension F).CoGrothendieck) (n : ℕ) (s : Fin n → N.val.obj (op x))
        (_ : ∀ (y : (sliceExtension F).CoGrothendieck) (φ : y ⟶ x),
          ∃ b : Module.Basis (Fin n) ((ringCatSheaf (StackBigFlatSite.structureSheaf
              (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
              (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.obj (op y)) (N.val.obj (op y)),
            ∀ k, b k = N.val.map φ.op (s k))
        (Z : AsSmall.{1} F.CoGrothendieck)
        (g : Z ⟶ (sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x),
        ∃ b : Module.Basis (Fin n) ((ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
            (op Z)) ((bigFlatModule F hF hStk site N).val.obj (op Z)),
          ∀ k, b k = (bigFlatModule F hF hStk site N).val.map g.op (e N x (s k)) := by
  haveI := bigFlatToTotal_isContinuous F hF hStk site
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_liftModule_sections.{0, 0, 1, 0, 1, 1, 1, 1} (bigFlatToTotal F)
    (bigFlatRingMap F hF hStk site) (fun g a => bigFlatRingMap_natural F hF hStk site g a)
    (sliceExtensionTotalComparison F ⋙ AsSmall.up) (bigFlatToTotalUnit F)
  exact ⟨e, h1, h2, fun N x h a m => h3 N x a _ (bigFlatRingMap_up F hF hStk site x h a) m,
    h4 (bigFlatRingMap_bijective F hF hStk site)⟩

end HodgeAtoms.Stack
