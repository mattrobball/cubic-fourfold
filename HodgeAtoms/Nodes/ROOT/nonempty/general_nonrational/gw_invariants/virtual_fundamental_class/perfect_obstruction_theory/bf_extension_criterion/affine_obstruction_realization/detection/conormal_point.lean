module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.conormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.adjoint_bijective

public section

set_option autoImplicit false

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- For a morphism of ringed topoi `φ`, if invertibility of the adjoint of `k : φ* M ⟶ N` is
detected by bijectivity on sections over `V`, and both direct-image evaluation at a point `p` over
`U` and `k` on pulled-back sections at `p` are bijective, then degree-one maps from a nonpositive
complex `L` to `M[-1]` are detected by derived pullback followed by the degree-`-1` comparison and
`k`. -/
theorem ringedTopos_conormal_evaluation_injective_of_point
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (φ : RingedToposMorphism R S)
    [(moduleDirectImage φ).Additive]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R))) [L.IsLE 0]
    (M : SheafOfModules.{u + 1} (ringCatSheaf R)) (N : SheafOfModules.{u + 1} (ringCatSheaf S))
    (k : (modulePullback R S φ).obj M ⟶ N) {V : C} {U : D}
    (hiso : Function.Bijective
        (((modulePullbackDirectImageAdjunction R S φ).homEquiv M N k).val.app (op V)) →
      IsIso ((modulePullbackDirectImageAdjunction R S φ).homEquiv M N k))
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (he : Function.Bijective (evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N) φ.geometric p))
    (hk : Function.Bijective (fun m : M.val.obj (op V) =>
      (k.val.app (op U)).hom (modulePullbackPointValue φ M p m))) :
    Function.Injective (fun ξ : L ⟶ (DerivedCategory.singleFunctor _ (-1)).obj M =>
      (ringedToposTotalLeftPullback R S φ).map ξ ≫ ringedToposSinglePullbackComparison φ (-1) M ≫
        (DerivedCategory.singleFunctor _ (-1)).map k) :=
  ringedTopos_conormal_evaluation_injective φ L M N k
    (hiso (modulePullback_homEquiv_bijective_of_point φ M N k p he hk))

end HodgeAtoms.Stack
