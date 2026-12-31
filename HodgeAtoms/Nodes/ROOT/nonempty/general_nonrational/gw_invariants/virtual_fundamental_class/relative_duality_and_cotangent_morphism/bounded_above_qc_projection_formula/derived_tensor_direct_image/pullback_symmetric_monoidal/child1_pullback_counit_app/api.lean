module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit_app
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit_app

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Assuming forgetting commutativity takes sheaves to sheaves on `J` and on `K`, abelian
presheaves on `K` admit sheafification, and a morphism of abelian presheaves on `K` becomes
an isomorphism after sheafification if and only if it is locally bijective, the counit
component modulePullbackDirectImageCounitApp R S φ N is modulePullback applied to the
inverse comparison object identification, followed by the counit at `N` of the composite
geometric/scalar-extension adjunction. -/
@[blueprint "CategoryTheory.Sheaf.modulePullbackDirectImageCounitApp_def"]
theorem modulePullbackDirectImageCounitApp_def
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf S)) :
    modulePullbackDirectImageCounitApp R S φ N =
      letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) (modulePullbackRingMap φ).hom).IsRightAdjoint :=
        Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
          (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) (modulePullbackRingMap φ).hom)
      letI : (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).IsRightAdjoint :=
        (SheafOfModules.PullbackConstruction.adjunction.{w}
          (F := 𝟭 D) (J := K) (K := K) (modulePullbackRingMap φ)).isRightAdjoint
      (modulePullback R S φ).map (eqToHom (modulePullbackDirectImageComparisonObj φ N).symm) ≫
        ((moduleInverseImageDirectImageAdjunction φ).comp
          (SheafOfModules.pullbackPushforwardAdjunction.{w} (modulePullbackRingMap φ))).counit.app N := by
  rfl

end CategoryTheory.Sheaf
