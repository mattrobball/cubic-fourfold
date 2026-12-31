module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_unitor_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedToposFactorizationIso

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- The base map of the canonical factorization is the identity. -/
theorem chartFactor_baseEquality
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (p : RingedToposMorphism R S) (A₀ : Sheaf J CommRingCat.{w}) :
    let B := (ringedInverseImage p.geometric).obj R
    let f : RingedToposMorphism R B := ⟨p.geometric, 𝟙 B⟩
    let g := ringedToposMorphismOfRingMap p.structureMap
    let e := ringedToposFactorizationIso p
    𝟙 ((ringedInverseImage p.geometric).obj A₀) =
      (RingedToposMorphism.inverseImageTwoMorphismComparison
        (ringedToposIsoSymm e).toGeometricIso).hom.app A₀ ≫
      (RingedToposMorphism.inverseImageCompositionComparison f.geometric g.geometric).hom.app A₀ ≫
      (ringedInverseImage g.geometric).map (𝟙 ((ringedInverseImage p.geometric).obj A₀)) ≫
        (RingedToposMorphism.inverseImageIdentityComparison K).hom.app
          ((ringedInverseImage p.geometric).obj A₀) := by
  intro B f g e
  have hαe : e.toGeometricIso.alpha = Functor.rightUnitor p.geometric.L := rfl
  have hα : (ringedToposIsoSymm e).toGeometricIso.alpha =
      (Functor.rightUnitor p.geometric.L).symm := by
    rw [ringedToposIsoSymm_alpha, hαe]
  have h2 := (RingedToposMorphism.ringedUnitorCompatibility
    (⟨p.geometric, 𝟙 ((ringedInverseImage p.geometric).obj A₀)⟩ :
      RingedToposMorphism A₀ ((ringedInverseImage p.geometric).obj A₀))).2
  simp only [RingedToposMorphism.comp, RingedToposMorphism.id, Category.comp_id] at h2
  have hfun := RingedToposMorphism.twoMorphismComparisonFunctoriality.2
    p.geometric (GeometricMorphism.comp p.geometric (GeometricMorphism.id K)) p.geometric
    (ringedToposIsoSymm e).toGeometricIso
    (RingedToposMorphism.geometricIsoFromInverseImage
      (f := GeometricMorphism.comp p.geometric (GeometricMorphism.id K))
      (g := p.geometric) (Functor.rightUnitor p.geometric.L))
  have hαcomp : (ringedToposIsoSymm e).toGeometricIso.alpha ≪≫
        (RingedToposMorphism.geometricIsoFromInverseImage
          (f := GeometricMorphism.comp p.geometric (GeometricMorphism.id K))
          (g := p.geometric) (Functor.rightUnitor p.geometric.L)).alpha =
      Iso.refl p.geometric.L := by
    show (ringedToposIsoSymm e).toGeometricIso.alpha ≪≫
        Functor.rightUnitor p.geometric.L = Iso.refl p.geometric.L
    rw [hα]
    exact Iso.symm_self_id _
  rw [hαcomp, RingedToposMorphism.twoMorphismComparisonFunctoriality.1] at hfun
  have hcancel := congrArg (fun i => i.hom.app A₀) hfun
  simp only [Iso.refl_hom, Iso.trans_hom, NatTrans.id_app, NatTrans.comp_app] at hcancel
  rw [h2] at hcancel
  simp only [f, g, ringedToposMorphismOfRingMap]
  conv_lhs => rw [hcancel]

end HodgeAtoms.Stack
