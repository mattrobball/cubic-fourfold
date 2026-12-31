module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction

/-!
# The canonical identification of the module pullback to a slice: the defining equations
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

/-- An isomorphism of the module pullback along `r` with the restriction to `U` is normalized for `e`
exactly when, for every module `M`, the map of sheaves of sets which is adjoint to it is the one adjoint
to `e`. -/
theorem isNormalizedSliceRestriction_iff (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (ρ : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U) :
    isNormalizedSliceRestriction R U r e ρ ↔
      let S := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
      ∀ M : SheafOfModules.{w} (ringCatSheaf R),
        S.map ((modulePullbackDirectImageAdjunction R (R.over U) r).homEquiv M
              ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M) (ρ.hom.app M)) ≫
            (eqToIso (moduleDirectImage_comp_underlying r)).hom.app
              ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M) =
          r.geometric.adj.homEquiv (S.obj M) _ (e.hom.app (S.obj M)) :=
  Iff.rfl

end HodgeAtoms.Stack
