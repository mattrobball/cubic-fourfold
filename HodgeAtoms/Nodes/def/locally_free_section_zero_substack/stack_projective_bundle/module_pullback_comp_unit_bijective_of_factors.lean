module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

instance (priority := 100) modulePullbackPushforward_isRightAdjoint
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D)
      (modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top _)
  exact (SheafOfModules.PullbackConstruction.adjunction.{w}
    (modulePullbackRingMap φ)).isRightAdjoint

/-- Bijectivity on sections of the composite adjunction unit of a ringed-topos
morphism from bijectivity of its geometric and scalar-extension factors: the
composite unit is the geometric unit followed by the direct image of the
scalar-extension unit. -/
@[blueprint "module_pullback_comp_unit_bijective_of_factors"]
theorem modulePullbackCompUnitBijectiveOfFactors
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) (M : SheafOfModules.{w} (ringCatSheaf R))
    {X : C}
    (hgeo : Function.Bijective
      (((moduleInverseImageDirectImageAdjunction φ).unit.app M).val.app
        (Opposite.op X)))
    (hscal : Function.Bijective
      (((moduleDirectImage
          { geometric := φ.geometric, structureMap := 𝟙 _ }).map
        ((SheafOfModules.pullbackPushforwardAdjunction
          (modulePullbackRingMap φ)).unit.app
          (((moduleInverseImage φ.geometric R).obj M)))).val.app
        (Opposite.op X))) :
    Function.Bijective
      (((modulePullbackCompAdjunction R S φ).unit.app M).val.app
        (Opposite.op X)) :=
  hscal.comp hgeo

end CategoryTheory.Sheaf
