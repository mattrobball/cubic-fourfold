module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.counit_mate_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_square_underlying

public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

section

variable {C₀ C₁ D₀ D₁ : Type w} [SmallCategory C₀] [SmallCategory C₁] [SmallCategory D₀]
  [SmallCategory D₁]
  {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
  {K₀ : GrothendieckTopology D₀} {K₁ : GrothendieckTopology D₁}
  [J₀.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K₀.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K₀ AddCommGrpCat.{w}] [K₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K₁ AddCommGrpCat.{w}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R₀ : Sheaf J₀ CommRingCat.{w}} {R₁ : Sheaf J₁ CommRingCat.{w}}
  {S₀ : Sheaf K₀ CommRingCat.{w}} {S₁ : Sheaf K₁ CommRingCat.{w}}

/-- A base change map of module direct images around a square of ringed topoi, whose map on
underlying sheaves of sets is the transpose of the comparison of inverse images, is the mate of
the comparison of module pullbacks. -/
theorem ringedSquare_counit_mate
    (g : RingedToposMorphism R₀ R₁) (v' : RingedToposMorphism R₁ S₁)
    (v : RingedToposMorphism R₀ S₀) (g' : RingedToposMorphism S₀ S₁)
    (e : RingedToposMorphism.Iso (RingedToposMorphism.comp g v') (RingedToposMorphism.comp v g'))
    {sE : SheafOfModules.{w} (ringCatSheaf R₀) ⥤ SheafOfModules.{w} (ringCatSheaf R₁)}
    {sF : SheafOfModules.{w} (ringCatSheaf S₀) ⥤ SheafOfModules.{w} (ringCatSheaf S₁)}
    (bE : modulePullback R₀ R₁ g ≅ sE) (bF : modulePullback S₀ S₁ g' ≅ sF)
    (hlE : sE ⋙ (SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙ sheafCompose J₁ (forget AddCommGrpCat.{w})) =
      (SheafOfModules.toSheaf (ringCatSheaf R₀) ⋙ sheafCompose J₀ (forget AddCommGrpCat.{w})) ⋙ g.geometric.L)
    (hlF : sF ⋙ (SheafOfModules.toSheaf (ringCatSheaf S₁) ⋙ sheafCompose K₁ (forget AddCommGrpCat.{w})) =
      (SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{w})) ⋙ g'.geometric.L)
    (mE : ∀ X, (SheafOfModules.toSheaf (ringCatSheaf R₀) ⋙ sheafCompose J₀ (forget AddCommGrpCat.{w})).map
        ((modulePullbackDirectImageAdjunction R₀ R₁ g).homEquiv _ _ (bE.hom.app X)) ≫
        (eqToIso (moduleDirectImage_comp_underlying g)).hom.app (sE.obj X) ≫
        g.geometric.R.map ((eqToIso hlE).hom.app X) =
      g.geometric.adj.unit.app ((SheafOfModules.toSheaf (ringCatSheaf R₀) ⋙ sheafCompose J₀ (forget AddCommGrpCat.{w})).obj X))
    (mF : ∀ X, (SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{w})).map
        ((modulePullbackDirectImageAdjunction S₀ S₁ g').homEquiv _ _ (bF.hom.app X)) ≫
        (eqToIso (moduleDirectImage_comp_underlying g')).hom.app (sF.obj X) ≫
        g'.geometric.R.map ((eqToIso hlF).hom.app X) =
      g'.geometric.adj.unit.app ((SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{w})).obj X))
    (M : SheafOfModules.{w} (ringCatSheaf S₀))
    (h : sE.obj ((moduleDirectImage v).obj M) ⟶ (moduleDirectImage v').obj (sF.obj M))
    (hh : (SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙ sheafCompose J₁ (forget AddCommGrpCat.{w})).map h ≫
        (eqToIso (moduleDirectImage_comp_underlying v')).hom.app (sF.obj M) ≫
        v'.geometric.R.map ((eqToIso hlF).hom.app M) =
      (eqToIso hlE).hom.app ((moduleDirectImage v).obj M) ≫
        g.geometric.L.map ((eqToIso (moduleDirectImage_comp_underlying v)).hom.app M) ≫
        v'.geometric.adj.homEquiv _ _
          (e.toGeometricIso.alpha.hom.app (v.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{w})).obj M)) ≫
            g'.geometric.L.map (v.geometric.adj.counit.app ((SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{w})).obj M)))) :
    (modulePullback R₁ S₁ v').map h ≫
        (modulePullbackDirectImageAdjunction R₁ S₁ v').counit.app (sF.obj M) =
      (modulePullback R₁ S₁ v').map (bE.inv.app ((moduleDirectImage v).obj M)) ≫
        ((modulePullbackCompIso g v').inv.app ((moduleDirectImage v).obj M) ≫
          (modulePullbackTwoIso e).hom.app ((moduleDirectImage v).obj M) ≫
          (modulePullbackCompIso v g').hom.app ((moduleDirectImage v).obj M)) ≫
        bF.hom.app ((modulePullback R₀ S₀ v).obj ((moduleDirectImage v).obj M)) ≫
        sF.map ((modulePullbackDirectImageAdjunction R₀ S₀ v).counit.app M) := by
  refine counit_mate_of_underlying
    (modulePullbackDirectImageAdjunction R₀ R₁ g) (modulePullbackDirectImageAdjunction S₀ S₁ g')
    (modulePullbackDirectImageAdjunction R₀ S₀ v) (modulePullbackDirectImageAdjunction R₁ S₁ v')
    bE bF
    (SheafOfModules.toSheaf (ringCatSheaf R₀) ⋙ sheafCompose J₀ (forget AddCommGrpCat.{w}))
    (SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙ sheafCompose J₁ (forget AddCommGrpCat.{w}))
    (SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{w}))
    (SheafOfModules.toSheaf (ringCatSheaf S₁) ⋙ sheafCompose K₁ (forget AddCommGrpCat.{w}))
    g.geometric.adj g'.geometric.adj v.geometric.adj v'.geometric.adj
    ((modulePullbackCompIso g v').inv ≫ (modulePullbackTwoIso e).hom ≫
      (modulePullbackCompIso v g').hom)
    e.toGeometricIso.alpha.hom
    (eqToIso (moduleDirectImage_comp_underlying g))
    (eqToIso (moduleDirectImage_comp_underlying g'))
    (eqToIso (moduleDirectImage_comp_underlying v))
    (eqToIso (moduleDirectImage_comp_underlying v'))
    (eqToIso hlE) (eqToIso hlF) mE mF ?_ M h hh
  intro X N k
  have q := modulePullback_square_transpose_underlying g v' v g' e X N k
  have hc : e.toGeometricIso.beta.inv = conjugateEquiv
      (RingedToposMorphism.comp v g').geometric.adj (RingedToposMorphism.comp g v').geometric.adj
      e.toGeometricIso.alpha.hom :=
    congrArg CategoryTheory.Iso.inv (geometricIso_beta_eq_conjugate e.toGeometricIso)
  refine q.trans ?_
  refine congrArg (fun m => _ ≫ _ ≫ _ ≫ m) ?_
  exact congrArg (fun τ => τ.app ((SheafOfModules.toSheaf (ringCatSheaf S₁) ⋙ sheafCompose K₁ (forget AddCommGrpCat.{w})).obj N)) hc

end

end HodgeAtoms.Stack
