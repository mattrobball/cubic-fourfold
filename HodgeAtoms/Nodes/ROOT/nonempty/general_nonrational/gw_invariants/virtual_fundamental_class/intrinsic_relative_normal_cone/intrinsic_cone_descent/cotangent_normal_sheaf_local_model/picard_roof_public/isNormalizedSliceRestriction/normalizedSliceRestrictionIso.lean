module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized

/-!
# The chosen canonical identification of the module pullback to a slice with restriction
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Let `r` be a morphism of ringed topoi from the slice at `U`, and let `e` identify its inverse image
on sheaves of sets with restriction to `U`, compatibly with the structure sheaves. This is the
identification of the module pullback along `r` with the restriction of modules which is normalized for
`e`. -/
def normalizedSliceRestrictionIso (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (h : (RingedToposMorphism.underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U :=
  (IntegralSubstack.exists_isNormalizedSliceRestriction R U r e h).choose

/-- The chosen identification of the module pullback with the restriction of modules is normalized. -/
theorem normalizedSliceRestrictionIso_isNormalized (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (h : (RingedToposMorphism.underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    isNormalizedSliceRestriction R U r e (normalizedSliceRestrictionIso R U r e h) :=
  (IntegralSubstack.exists_isNormalizedSliceRestriction R U r e h).choose_spec

end HodgeAtoms.Stack
