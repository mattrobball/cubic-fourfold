module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.comparison_comp
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.dual_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso.api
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

/-- The isomorphism between the two étale pullbacks of a bundle along a square with
a possibly non-Deligne-Mumford vertex. -/
@[blueprint "HodgeAtoms.etaleBundleSquare"]
noncomputable def etaleBundleSquare :
    (dmModulePullback c hZ hP).obj et[Z, pb[Z, Q, q, D]] ≅
    (dmModulePullback p hF hP).obj et[F, pb[F, Q, t, D]] := by
  have := stackModuleCellMap_isIso c q p t e D
  have := isIso_dmBundleComparison c hZ hP (stackFiniteLocallyFree_pullback q D)
  have := isIso_dmBundleComparison p hF hP (stackFiniteLocallyFree_pullback t D)
  exact asIso cmp[P, Z, c, hZ, hP, pb[Z, Q, q, D]] ≪≫
    ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).mapIso
      (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
        (asIso (stackModuleCellMap c q p t e D)))).symm ≪≫
    (asIso cmp[P, F, p, hF, hP, pb[F, Q, t, D]]).symm

/-- The inverse comparison of étale modules induces the original carrier map. -/
theorem etaleBundleSquare_inv_comp :
    (etaleBundleSquare c q p t e hZ hF hP D).inv ≫ cmp[P, Z, c, hZ, hP, pb[Z, Q, q, D]] =
      cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
        etMap[P, pb[P, F, p, pb[F, Q, t, D]], pb[P, Z, c, pb[Z, Q, q, D]],
          stackModuleCellMap c q p t e D] := by
  unfold etaleBundleSquare
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom,
    stackFiniteLocallyFree_toEtaleIso_of_carrierIso_hom, asIso_hom, Category.assoc,
    asIso_inv, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms
