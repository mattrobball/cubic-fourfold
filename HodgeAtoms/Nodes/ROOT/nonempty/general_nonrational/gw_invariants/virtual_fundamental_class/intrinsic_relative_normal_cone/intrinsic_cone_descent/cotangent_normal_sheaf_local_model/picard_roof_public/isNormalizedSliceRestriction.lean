module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.CategoryTheory.Sites.Over

/-!
# The canonical identification of the module pullback to a slice with restriction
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

/-- Let `r` be a morphism of ringed topoi from the slice at `U`, and let `e` identify its inverse image
on sheaves of sets with restriction to `U`. An isomorphism `ρ` of the module pullback along `r` with the
restriction of modules to `U` is normalized for `e` when, for every module `M`, the map from `M` to the
direct image of `M` restricted to `U` which is adjoint to `ρ` is the map of sheaves of sets adjoint to
`e`. -/
def isNormalizedSliceRestriction (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (ρ : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U) : Prop :=
  let S := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  ∀ M : SheafOfModules.{w} (ringCatSheaf R),
    S.map ((modulePullbackDirectImageAdjunction R (R.over U) r).homEquiv M
          ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M) (ρ.hom.app M)) ≫
        (eqToIso (moduleDirectImage_comp_underlying r)).hom.app
          ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M) =
      r.geometric.adj.homEquiv (S.obj M) _ (e.hom.app (S.obj M))

end HodgeAtoms.Stack
