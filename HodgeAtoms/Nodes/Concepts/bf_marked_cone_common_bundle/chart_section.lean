module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import TauCeti.AlgebraicGeometry.Modules.Sections

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Applying a carrier morphism to the section of a chart point is postcomposition
by the total-space map of the corresponding scheme morphism. -/
theorem carrierMap_bundleChartSection {X : StackInGroupoids.{u}}
    {E F : StackFiniteLocallyFreeModule X} (p : E.carrier ⟶ F.carrier)
    {x y : X.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ y)
    (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ y.base).obj
      ((totalSpaceScheme y.base).obj (E.pullback y))) :
    p.val.app (op x) (bundleChartSection E a φ) =
      bundleChartSection F a (φ ≫ (MorphismProperty.Over.forget _ _ y.base).map
        ((totalSpaceScheme y.base).map (stackFiniteLocallyFree_pullbackHom p y))) := by
  let s := Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback a.base).obj
    (E.pullback y).obj) (totalSpaceHomEquiv (E.pullback y) (Over.mk a.base) φ)
  have hs : bundleChartSection E a φ = ((E.pullbackIso y).inv.app (op (Over.mk a))).hom s := by
    apply (bundleChartSection_eq_iff E a φ _).2
    refine (Equiv.symm_apply_eq _).2 ((Equiv.symm_apply_eq _).2 ?_)
    exact congrArg (fun k => (k.app (op (Over.mk a))).hom s) (E.pullbackIso y).inv_hom_id
  rw [hs]
  symm
  apply (bundleChartSection_eq_iff F a _ _).2
  refine (Equiv.symm_apply_eq _).2 ((Equiv.symm_apply_eq _).2 ?_)
  rw [totalSpaceHomEquiv_comp_map]
  exact (stackFiniteLocallyFree_pullbackHom_arrowApp p a s).symm.trans
    (Scheme.Modules.unitHomEquivTop_comp _ (totalSpaceHomEquiv (E.pullback y) (Over.mk a.base) φ)
      ((Scheme.Modules.pullback a.base).map (stackFiniteLocallyFree_pullbackHom p y).hom)).symm

end HodgeAtoms.Stack
