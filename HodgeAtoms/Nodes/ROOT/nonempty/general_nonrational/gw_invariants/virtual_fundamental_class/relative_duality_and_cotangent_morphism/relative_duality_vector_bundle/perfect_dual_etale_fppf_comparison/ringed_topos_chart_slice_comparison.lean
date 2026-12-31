module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_morphism

@[expose] public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- A ringed-topos morphism together with an isomorphism from the inverse image of the sheafified
representable of `U` to the sheafified representable of `V` induces a ringed morphism of slices,
compatible with the canonical slice projections and the tautological sections. -/
@[blueprint "ringed_topos_chart_slice_comparison"]
theorem ringedTopos_chartSliceComparison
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
    let Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
    let Vhat := (presheafToSheaf K (Type w)).obj (yoneda.obj V)
    let ηEt := (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)
    let ηFl := (sheafificationAdjunction K (Type w)).unit.app (yoneda.obj V)
    ∃ (rEt : Sheaf.RingedToposMorphism R (R.over U))
      (rFl : Sheaf.RingedToposMorphism T (T.over V))
      (eEt : rEt.geometric.L ≅ J.overPullback (Type w) U)
      (eFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
      (vA : Sheaf.RingedToposMorphism (R.over U) (T.over V))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vA)
        (Sheaf.RingedToposMorphism.comp v rFl))
      (tEt : ⊤_ (Sheaf (J.over U) (Type w)) ⟶ rEt.geometric.L.obj Uhat)
      (tFl : ⊤_ (Sheaf (K.over V) (Type w)) ⟶ rFl.geometric.L.obj Vhat),
      (underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
          (sheafCompose (J.over U) (forget CommRingCat.{w})).map rEt.structureMap =
        eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ∧
      (underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
          (sheafCompose (K.over V) (forget CommRingCat.{w})).map rFl.structureMap =
        eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T) ∧
      (∀ (B : Over U) x, ((tEt ≫ eEt.hom.app Uhat).hom.app (op B)) x =
        ηEt.app (op B.left) B.hom) ∧
      (∀ (B : Over V) x, ((tFl ≫ eFl.hom.app Vhat).hom.app (op B)) x =
        ηFl.app (op B.left) B.hom) ∧
      vA.geometric.L.map tEt ≫ square.toGeometricIso.alpha.hom.app Uhat ≫
          rFl.geometric.L.map chartMap =
        terminal.from _ ≫ tFl ∧
      Nonempty (Sheaf.modulePullback R (R.over U) rEt ≅
        SheafOfModules.overFunctor (ringCatSheaf R) U) ∧
      Nonempty (Sheaf.modulePullback T (T.over V) rFl ≅
        SheafOfModules.overFunctor (ringCatSheaf T) V) := by
  obtain ⟨rEt, eEt, tEt, h1Et, h3Et, h6Et⟩ := sliceProjectionRingedMorphism R U
  obtain ⟨rFl, eFl, tFl, h1Fl, h3Fl, h7Fl⟩ := sliceProjectionRingedMorphism T V
  obtain ⟨vA, square, h5⟩ :=
    chartSliceMorphism R T v U V chartMap rEt rFl eEt eFl tEt tFl h1Et h1Fl h3Et h3Fl
  exact ⟨rEt, rFl, eEt, eFl, vA, square, tEt, tFl, h1Et, h1Fl, h3Et, h3Fl, h5, h6Et, h7Fl⟩

end HodgeAtoms.Stack
