module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_square
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_cell_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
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

variable {P Z F Q : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom P Z) (q : StackInGroupoids.Hom Z Q)
    (p : StackInGroupoids.Hom P F) (t : StackInGroupoids.Hom F Q)
    (e : @Iso (P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.vcomp q) (p.vcomp t))
    (hZ : IsDeligneMumford Z) (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D : StackFiniteLocallyFreeModule Q)

unseal dmModulePullback in
/-- Whiskering a modification by the bundle projection gives the pullback
two-isomorphism on the étale realization of the restricted bundle. -/
theorem etaleBundleSquare_whiskerRight {R : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom R Z) (b : StackInGroupoids.Hom R Z)
    (v : @Iso (R.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory a b)
    (hR : IsDeligneMumford R) :
    (etalePullbackTwoIso hZ hR v).app et[Z, pb[Z, Q, q, D]] =
      etaleBundleSquare a q b q
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) v q) hZ hZ hR D := by
  let w := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) v q
  have hc : dmBundleCellMap v (stackFiniteLocallyFree_pullback q D) =
      stackModuleCellMap a q b q w D := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro y
    rw [dmBundleCellMap_val_app, stackModuleCellMap_val_app]
    have he : squareCellComponent a q b q w y.unop =
        (Pseudofunctor.CoGrothendieck.map q).map (totalModificationComponent v y.unop).hom := by
      refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
      rw [totalModificationComponent_hom, totalModificationComponent_hom,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
      rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact congrArg (fun m => D.carrier.val.presheaf.map m.op x) he.symm
  have h := dmBundleComparison_twoIso hZ hR v (stackFiniteLocallyFree_pullback q D)
  rw [hc, ← etaleBundleSquare_inv_comp a q b q w hZ hZ hR D] at h
  have := isIso_dmBundleComparison a hZ hR (stackFiniteLocallyFree_pullback q D)
  apply Iso.ext
  apply (cancel_mono ((etaleBundleSquare a q b q w hZ hZ hR D).inv ≫
    cmp[R, Z, a, hZ, hR, pb[Z, Q, q, D]])).mp
  rw [Iso.hom_inv_id_assoc]
  exact h
end HodgeAtoms
