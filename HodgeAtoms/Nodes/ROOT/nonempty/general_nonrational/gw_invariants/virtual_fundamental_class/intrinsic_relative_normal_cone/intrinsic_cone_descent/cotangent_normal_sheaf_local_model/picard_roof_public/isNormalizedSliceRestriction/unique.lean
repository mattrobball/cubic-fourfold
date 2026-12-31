module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.api

/-!
# The canonical identification of the module pullback to a slice is unique
-/

public section

open CategoryTheory
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Two isomorphisms of the module pullback along `r` with the restriction of modules to `U` which are
normalized for the same `e` are equal. -/
theorem isNormalizedSliceRestriction_unique (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (ρ ρ' : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (h : isNormalizedSliceRestriction R U r e ρ) (h' : isNormalizedSliceRestriction R U r e ρ') :
    ρ = ρ' := by
  refine Iso.ext (NatTrans.ext (funext fun M => ?_))
  have hM := ((isNormalizedSliceRestriction_iff R U r e ρ).1 h M).trans
    ((isNormalizedSliceRestriction_iff R U r e ρ').1 h' M).symm
  have : IsIso ((eqToIso (moduleDirectImage_comp_underlying r)).hom.app
      ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M)) :=
    NatIso.hom_app_isIso (eqToIso (moduleDirectImage_comp_underlying r)) _
  have hS := (cancel_mono ((eqToIso (moduleDirectImage_comp_underlying r)).hom.app
      ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M))).1 hM
  exact ((modulePullbackDirectImageAdjunction R (R.over U) r).homEquiv M _).injective
    ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).map_injective hS)

end HodgeAtoms.Stack
