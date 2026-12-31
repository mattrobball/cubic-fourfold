module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj_public.modulePullbackDirectImageComparisonObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ and a sheaf of S-modules N, the component at N of the counit of the adjunction between modulePullback R S φ and moduleDirectImage φ, obtained by applying modulePullback to the inverse object identification and composing with the composite geometric/scalar-extension adjunction counit. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit_app"]
noncomputable def modulePullbackDirectImageCounitApp
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf S)) :
    (modulePullback R S φ).obj ((moduleDirectImage φ).obj N) ⟶ N :=
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) (modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) (modulePullbackRingMap φ).hom)
  letI : (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) (modulePullbackRingMap φ)).isRightAdjoint
  (modulePullback R S φ).map (eqToHom (modulePullbackDirectImageComparisonObj φ N).symm) ≫
    ((moduleInverseImageDirectImageAdjunction φ).comp
      (SheafOfModules.pullbackPushforwardAdjunction.{w} (modulePullbackRingMap φ))).counit.app N

end CategoryTheory.Sheaf
