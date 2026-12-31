module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.labelled_descent_unique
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

unseal dmModulePullback in
/-- The quotient cell comparison intertwines the specified linearization. -/
theorem etaleBundleSquare_intertwines {F Q P : StackInGroupoids.{0}}
    (t : StackInGroupoids.Hom F Q) (p a : StackInGroupoids.Hom P F)
    (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D : StackFiniteLocallyFreeModule Q) (M : DifferentialStackModules F)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D)) ≅ M)
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M)
    (h : IsQuotientModuleLinearization t p a hF hP D M ε cell lin) :
    (dmModulePullback p hF hP).map ε.hom ≫ lin.hom =
      (etaleBundleSquare p t a t cell hF hF hP D).hom ≫ (dmModulePullback a hF hP).map ε.hom := by
  obtain ⟨c, _, hc, eq⟩ := (isQuotientModuleLinearization_iff ..).mp h
  have hc' := isStackModuleCellMap_unique p t a t cell D hc
    (isStackModuleCellMap_stackModuleCellMap p t a t cell D)
  subst c
  have aux {A B C E W : DifferentialStackModules P} (i : A ⟶ C) (j : B ≅ E)
      (s : A ≅ B) (l : C ⟶ E) {x : A ⟶ W} {y : B ⟶ W} (hx : IsIso x)
      (hy : s.inv ≫ x = y) (he : i ≫ l ≫ j.inv ≫ y = x) : i ≫ l = s.hom ≫ j.hom := by
    subst y
    apply (cancel_mono j.inv).mp
    apply (cancel_mono s.inv).mp
    apply (cancel_mono x).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using he
  exact aux _ ((dmModulePullback a hF hP).mapIso ε) _ _
    (isIso_dmBundleComparison p hF hP (stackFiniteLocallyFree_pullback t D))
    (etaleBundleSquare_inv_comp p t a t cell hF hF hP D) eq

end HodgeAtoms
