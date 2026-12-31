module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_chart_slice_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData

public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w


/-- A ringed-topos morphism together with an isomorphism from the inverse image of the sheafified
representable of `U` to the sheafified representable of `V` induces a ringed morphism of slices,
compatible with the canonical slice projections and the tautological sections. -/
@[blueprint "chart_slice_data_nonempty"]
theorem chartSliceData_nonempty
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T) (U : C) (V : D)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    [IsIso chartMap] :
    Nonempty (ChartSliceData R T v U V chartMap) := by
  obtain ⟨rEt, rFl, eEt, eFl, vA, square, tEt, tFl, h1Et, h1Fl, h3Et, h3Fl,
    h5, h6Et, h7Fl⟩ := ringedTopos_chartSliceComparison R T v U V chartMap
  exact ⟨⟨rEt, rFl, eEt, eFl, vA, square, tEt, tFl, h1Et, h1Fl, h3Et, h3Fl, h5, h6Et.some, h7Fl.some⟩⟩

end HodgeAtoms.Stack
