module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.etale_map_zero
import StacksFrontier.AlgebraicGeometry.Spaces.SpacesEtaleGlobalSectionsFork

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- If a map on compatible étale sections vanishes, then its component at an initial
scheme point of an étale object vanishes. -/
theorem stackFiniteLocallyFree_toEtalePresheafMap_zero_at_initial
    {Y : StackInGroupoids.{u}} {M N : StackFiniteLocallyFreeModule Y}
    (δ : M.carrier ⟶ N.carrier)
    (h : stackFiniteLocallyFree_toEtalePresheafMap δ = 0)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : V.V.obj.Elements) (hj : IsInitial j) :
    δ.val.app (op (etaleElemToCoGroth V j)) = 0 := by
  apply ModuleCat.hom_ext
  ext t
  let A := etaleSectionsFunctor M.carrier V
  let e := Stacks.CategoryTheory.Functor.sectionsEquivObjOfIsInitial
    (A ⋙ CategoryTheory.forget _) hj
  obtain ⟨s, hs⟩ := e.surjective t
  let s' : ModuleCat.sectionsSubmodule A := ⟨s.1, s.2⟩
  have hz := (stackFiniteLocallyFree_toEtalePresheafMap_eq_zero_iff δ).mp h (op V) s' j
  change s.1 j = t at hs
  change (δ.val.app (op (etaleElemToCoGroth V j))).hom (s.1 j) = 0 at hz
  rw [← hs]
  exact hz

end HodgeAtoms.Stack
