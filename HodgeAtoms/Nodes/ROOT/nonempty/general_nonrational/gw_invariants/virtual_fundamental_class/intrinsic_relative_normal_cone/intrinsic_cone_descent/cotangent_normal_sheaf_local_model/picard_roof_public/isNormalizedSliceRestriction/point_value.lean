module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

/-!
# The canonical identification of the module pullback to a slice, on sections
-/

public section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

/-- The map of sheaves which corresponds to a section `x` over `V` sends the section of the represented
sheaf given by `g : W ⟶ V` to the restriction of `x` along `g`. -/
private theorem sheafify_yoneda_symm_app (F : Sheaf J (Type (u + 1))) {V W : C} (g : W ⟶ V)
    (x : F.obj.obj (op V)) :
    (((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V) F).symm
        (yonedaEquiv.symm x)).hom.app (op W) ((toSheafify J (yoneda.obj V)).app (op W) g) =
      F.obj.map g.op x := by
  have h := ((sheafificationAdjunction J (Type (u + 1))).homEquiv_unit (yoneda.obj V) F
    (((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V) F).symm
      (yonedaEquiv.symm x))).symm.trans (Equiv.apply_symm_apply _ _)
  rw [sheafificationAdjunction_unit_app] at h
  exact ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app h (op W)) g

/-- Let `ρ` be the identification of the module pullback along `r` with the restriction to `U` which is
normalized for `e`, and let `p` be a point of the inverse image of `V` over `W` which corresponds under `e`
to a map `g` from `W` to `V`. Then `ρ` sends the value at `p` of the pullback of a section `m` over `V` to
the restriction of `m` along `g`. -/
theorem isNormalizedSliceRestriction_pointValue (R : Sheaf J CommRingCat.{u + 1}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (ρ : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (h : isNormalizedSliceRestriction R U r e ρ) (M : SheafOfModules.{u + 1} (ringCatSheaf R))
    {V : C} {W : Over U}
    (p : (r.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
    (g : W.left ⟶ V)
    (hp : (e.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op W) p =
      (toSheafify J (yoneda.obj V)).app (op W.left) g)
    (m : M.val.obj (op V)) :
    (ρ.hom.app M).val.app (op W) (modulePullbackPointValue r M p m) = M.val.map g.op m := by
  let S := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
  let c := ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V) (S.obj M)).symm
    (yonedaEquiv.symm m)
  refine (evaluateDirectImageSection_homEquiv r M _ (ρ.hom.app M) p m).symm.trans ?_
  have h1 := (isNormalizedSliceRestriction_iff R U r e ρ).1 h M
  have h2 := (directImage_underlying_app r M _ ((modulePullbackDirectImageAdjunction R (R.over U) r).homEquiv
    M ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M) (ρ.hom.app M)) m).symm.trans
    (ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h1) (op V)) m)
  refine (congrArg (evaluateDirectImageSection
    (F := (J.overPullback (Type (u + 1)) U).obj (S.obj M)) r.geometric p) h2).trans ?_
  refine (evaluateDirectImageSection_transpose r.geometric (X := S.obj M) (e.hom.app (S.obj M)) p m).trans ?_
  have h3 := ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (e.hom.naturality c)) (op W)) p
  refine h3.trans ?_
  refine (congrArg (((J.overPullback (Type (u + 1)) U).map c).hom.app (op W)) hp).trans ?_
  exact sheafify_yoneda_symm_app (S.obj M) g m

end HodgeAtoms.Stack
