module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The small étale module of a bundle on a stack. -/
local notation "et[" X ", " E "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
    (stackFiniteLocallyFree_toEtale E)
/-- The map of small étale modules given by a map of bundles. -/
local notation "etMap[" X ", " A ", " B ", " f "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
    (stackFiniteLocallyFree_toEtaleMap (M₀ := A) (M₁ := B) f)
/-- The pullback of a bundle along a map of stacks. -/
local notation "pb[" A ", " B ", " g ", " E "]" =>
  stackFiniteLocallyFree_pullback (Z := A) (Y := B) g E
/-- The comparison of the étale pullback of a bundle with the étale module of its pullback. -/
local notation "cmp[" Y ", " X ", " g ", " hX ", " hY ", " E "]" =>
  (show (dmModulePullback g hX hY).obj et[X, E] ⟶ et[Y, pb[Y, X, g, E]] from by
    unfold dmModulePullback
    exact stackFiniteLocallyFree_etalePullbackComparison g hX hY E)

/-- The carrier map of a composite of two invertible cells is the composite of the two
carrier maps, taken in reverse order. -/
theorem stackModuleCellMap_comp {W Z F H X : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom W Z) (g : StackInGroupoids.Hom Z X)
    (p : StackInGroupoids.Hom W F) (f : StackInGroupoids.Hom F X)
    (b : StackInGroupoids.Hom W H) (i : StackInGroupoids.Hom H X)
    (cell : @Iso (W.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a.vcomp g) (p.vcomp f))
    (cell2 : @Iso (W.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (p.vcomp f) (b.vcomp i))
    (D : StackFiniteLocallyFreeModule X) :
    stackModuleCellMap p f b i cell2 D ≫ stackModuleCellMap a g p f cell D =
      stackModuleCellMap a g b i (cell ≪≫ cell2) D := by
  apply SheafOfModules.hom_ext
  rw [SheafOfModules.comp_val]
  apply PresheafOfModules.hom_ext
  intro y
  rw [PresheafOfModules.comp_app, stackModuleCellMap_val_app, stackModuleCellMap_val_app,
    stackModuleCellMap_val_app]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hmid : (totalModificationComponent (cell ≪≫ cell2) y.unop).hom =
      (totalModificationComponent cell y.unop).hom ≫
        (totalModificationComponent cell2 y.unop).hom := by
    simp only [totalModificationComponent, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom.toNatTrans_comp,
      NatTrans.comp_app, Functor.map_comp]
  have ht : squareCellComponent a g p f cell y.unop ≫
        squareCellComponent p f b i cell2 y.unop =
      squareCellComponent a g b i (cell ≪≫ cell2) y.unop := by
    calc squareCellComponent a g p f cell y.unop ≫ squareCellComponent p f b i cell2 y.unop
        = (mapCompIso a g).inv.app y.unop ≫ (totalModificationComponent cell y.unop).hom ≫
          ((mapCompIso p f).hom.app y.unop ≫ (mapCompIso p f).inv.app y.unop) ≫
          (totalModificationComponent cell2 y.unop).hom ≫ (mapCompIso b i).hom.app y.unop := by
          simp only [squareCellComponent, Category.assoc]
      _ = (mapCompIso a g).inv.app y.unop ≫ (totalModificationComponent cell y.unop).hom ≫
          (totalModificationComponent cell2 y.unop).hom ≫ (mapCompIso b i).hom.app y.unop := by
          simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
      _ = squareCellComponent a g b i (cell ≪≫ cell2) y.unop := by
          simp only [squareCellComponent, hmid, Category.assoc]
  have h := congrArg (fun m => (D.carrier.val.presheaf.map m.op) x) ht
  simp only [op_comp, Functor.map_comp] at h
  exact h

/-- The étale bundle square comparison of a composite of two squares is the composite of
the two comparisons. -/
theorem etaleBundleSquare_comp {P Z F H Q : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom P Z) (q : StackInGroupoids.Hom Z Q)
    (p : StackInGroupoids.Hom P F) (t : StackInGroupoids.Hom F Q)
    (e : @Iso (P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.vcomp q) (p.vcomp t))
    (hZ : IsDeligneMumford Z) (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D : StackFiniteLocallyFreeModule Q)
    (b : StackInGroupoids.Hom P H) (i : StackInGroupoids.Hom H Q)
    (e' : @Iso (P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (p.vcomp t) (b.vcomp i))
    (hH : IsDeligneMumford H) :
    etaleBundleSquare c q p t e hZ hF hP D ≪≫ etaleBundleSquare p t b i e' hF hH hP D =
      etaleBundleSquare c q b i (e ≪≫ e') hZ hH hP D := by
  have key : (etaleBundleSquare c q p t e hZ hF hP D ≪≫
        etaleBundleSquare p t b i e' hF hH hP D).inv ≫
        cmp[P, Z, c, hZ, hP, pb[Z, Q, q, D]] =
      (etaleBundleSquare c q b i (e ≪≫ e') hZ hH hP D).inv ≫
        cmp[P, Z, c, hZ, hP, pb[Z, Q, q, D]] := by
    rw [Iso.trans_inv, Category.assoc, etaleBundleSquare_inv_comp c q p t e hZ hF hP D,
      ← Category.assoc, etaleBundleSquare_inv_comp p t b i e' hF hH hP D, Category.assoc,
      ← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp,
      stackModuleCellMap_comp c q p t b i e e' D]
    exact (etaleBundleSquare_inv_comp c q b i (e ≪≫ e') hZ hH hP D).symm
  have hinv : (etaleBundleSquare c q p t e hZ hF hP D ≪≫
        etaleBundleSquare p t b i e' hF hH hP D).inv =
      (etaleBundleSquare c q b i (e ≪≫ e') hZ hH hP D).inv := by
    have := isIso_dmBundleComparison c hZ hP (stackFiniteLocallyFree_pullback q D)
    exact (cancel_mono cmp[P, Z, c, hZ, hP, pb[Z, Q, q, D]]).mp key
  have hsymm : (etaleBundleSquare c q p t e hZ hF hP D ≪≫
        etaleBundleSquare p t b i e' hF hH hP D).symm =
      (etaleBundleSquare c q b i (e ≪≫ e') hZ hH hP D).symm :=
    Iso.ext hinv
  simpa using congrArg Iso.symm hsymm

end HodgeAtoms
