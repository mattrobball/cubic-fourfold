module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

public section

set_option autoImplicit false

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- Let `φ` be a morphism of ringed topoi, `k` a map from the pullback of a module `M` to a module
`N`, and `p` a point of the inverse image of an object `V` over an object `U`. If evaluation at `p`
of sections over `V` of the direct image of `N` is bijective, and `k` applied to pulled back
sections at `p` is bijective, then the map from `M` to the direct image of `N` adjoint to `k` is
bijective on sections over `V`. -/
theorem modulePullback_homEquiv_bijective_of_point
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{u + 1} (ringCatSheaf R)) (N : SheafOfModules.{u + 1} (ringCatSheaf S))
    (k : (modulePullback R S φ).obj M ⟶ N) {V : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (he : Function.Bijective (evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N) φ.geometric p))
    (hk : Function.Bijective (fun m : M.val.obj (op V) =>
      (k.val.app (op U)).hom (modulePullbackPointValue φ M p m))) :
    Function.Bijective
      (((modulePullbackDirectImageAdjunction R S φ).homEquiv M N k).val.app (op V)) := by
  have ha := funext (evaluateDirectImageSection_homEquiv φ M N k p)
  refine (he.of_comp_iff' _).mp ?_
  have hk' := hk
  rw [← ha] at hk'
  exact hk'

end HodgeAtoms.Stack
