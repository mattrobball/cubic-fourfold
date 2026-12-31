module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For each open of a scheme, the identity source chart sends the open immersion to the
Zariski-restriction chart of that open, by the identity on the underlying algebraic space. -/
@[blueprint "ordinary_scheme_etale_identity_chart_open_iso"]
theorem ordinarySchemeEtaleIdentityChartOpenIso (X : Scheme.{u}) (V : X.Opens) :
    let src := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
    let Y := (schemeStack X).toSchPseudofunctor
    let G := zariskiRestrictionSiteFunctor Y X src.object.v src.object.isEtale
    let T := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk V.ι)
    ∃ e : (relativeChartSiteFunctor src.object).obj T ≅ G.obj V,
      e.hom.φ = 𝟙 (G.obj V).V := by
  intro src Y G T
  refine ⟨Iso.refl _, ?_⟩
  rw [Iso.refl_hom]
  have hφ := schemeEtaleComparisonFunctor_map_φ X (𝟙 (Scheme.Etale.mk V.ι))
  have hspace :=
    (CategoryTheory.MorphismProperty.Comma.id_left (Scheme.Etale.mk V.ι)).symm ▸
      AlgSpace.ofScheme.map_id (Scheme.Etale.mk V.ι).left
  have hφ' := hφ.trans hspace
  rw [CategoryTheory.Functor.map_id (schemeEtaleComparisonFunctor X),
    CategoryTheory.Functor.map_id] at hφ'
  have hchart := congrArg EtaleSiteHom.φ
    ((relativeChartSiteFunctor src.object).map_id T).symm
  have hlink :
      EtaleSiteHom.φ ((relativeChartSiteFunctor src.object).map (𝟙 T)) =
        EtaleSiteHom.φ
          (𝟙 ((inducedFunctor (fun A : SchemeChartEtaleObjectData
            (schemeStack X).toSchPseudofunctor => A.object)).obj T)) :=
    rfl
  exact (hchart.trans hlink).trans hφ'

end HodgeAtoms.Stack
