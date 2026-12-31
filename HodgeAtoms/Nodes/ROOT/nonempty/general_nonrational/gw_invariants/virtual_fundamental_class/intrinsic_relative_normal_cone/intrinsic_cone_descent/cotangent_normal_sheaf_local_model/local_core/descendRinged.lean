module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.adjunction_endpoint_transport

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.doubleTransition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.descendConormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.cochain_double_choose_eq
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans Bicategory

attribute [local instance] _root_.Child1

universe w

set_option backward.isDefEq.respectTransparency false

variable {C C' D D' E E' : Type w}
  [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
  [SmallCategory E] [SmallCategory E']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
  {R : Sheaf J CommRingCat.{w}} {R' : Sheaf J' CommRingCat.{w}}
  {B : Sheaf K CommRingCat.{w}} {B' : Sheaf K' CommRingCat.{w}}
  {T : Sheaf M CommRingCat.{w}} {T' : Sheaf M' CommRingCat.{w}}
  (ε : RingedToposMorphism R B) (ε' : RingedToposMorphism R' B')
  (η : RingedToposMorphism R R')
  (p : RingedToposMorphism B B') (q : RingedToposMorphism T T')
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B')
  (e : RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
  (d : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]

/-- Descent of the comparison square for two-term conormal maps along two
augmentations. The compatibility on total sites is tested before descent. -/
theorem descendRingedConormalSquare
    [(modulePullback R B ε).Additive] [(modulePullback R' B' ε').Additive]
    [(modulePullback R R' η).Additive] [(modulePullback B B' p).Additive]
    {a : Arrow (SheafOfModules.{w} (ringCatSheaf R))}
    {b : Arrow (SheafOfModules.{w} (ringCatSheaf R'))}
    (c : (modulePullback R R' η).mapArrow.obj a ⟶ b)
    (z : (modulePullback B B' p).mapArrow.obj ((modulePullback R B ε).mapArrow.obj a) ⟶
      (modulePullback R' B' ε').mapArrow.obj b)
    (hl : ((modulePullbackCompIso ε p).inv.app a.left ≫ (modulePullbackTwoIso e).hom.app a.left ≫
        (modulePullbackCompIso η ε').hom.app a.left) ≫ (modulePullback R' B' ε').map c.left = z.left)
    (hr : ((modulePullbackCompIso ε p).inv.app a.right ≫ (modulePullbackTwoIso e).hom.app a.right ≫
        (modulePullbackCompIso η ε').hom.app a.right) ≫ (modulePullback R' B' ε').map c.right = z.right) :
    let X := (cochainDoubleFunctor _ (-1)).obj a
    let Y := (cochainDoubleFunctor _ (-1)).obj b
    let a' := (modulePullback R B ε).mapArrow.obj a
    let b' := (modulePullback R' B' ε').mapArrow.obj b
    let A := (derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj
    let A' := (derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj
    let K := ringedToposCotangentComplex.{w} F
    let K' := ringedToposCotangentComplex.{w} F'
    let r := (ringedToposPullbackCochainComparison R B ε).app X ≫
      DerivedCategory.Q.map ((cochainDoubleFunctor_mapComplex (modulePullback R B ε) (-1)).choose.inv.app a)
    let r' := (ringedToposPullbackCochainComparison R' B' ε').app Y ≫
      DerivedCategory.Q.map ((cochainDoubleFunctor_mapComplex (modulePullback R' B' ε') (-1)).choose.inv.app b)
    ∀ (χ : (unboundedTotalDirectImage ε).obj K ⟶ DerivedCategory.Q.obj X)
      (χ' : (unboundedTotalDirectImage ε').obj K' ⟶ DerivedCategory.Q.obj Y)
      (x : K ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj a'))
      (y : K' ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj b')),
    A.counit.app K ≫ x = (ringedToposTotalLeftPullback R B ε).map χ ≫ r →
    A'.counit.app K' ≫ y = (ringedToposTotalLeftPullback R' B' ε').map χ' ≫ r' →
    IsIso (A'.unit.app (DerivedCategory.Q.obj Y)) → IsIso r' →
    (ringedToposTotalLeftPullback B B' p).map x ≫
        (ringedToposPullbackCochainComparison B B' p).app ((cochainDoubleFunctor _ (-1)).obj a') ≫
        DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback B B' p) (-1)).inv.app a' ≫
          (cochainDoubleFunctor _ (-1)).map z) =
      ringedToposCotangentBaseChange.{w} F F' q p d ≫ y →
    (ringedToposTotalLeftPullback R R' η).map χ ≫
        (ringedToposPullbackCochainComparison R R' η).app X ≫
        DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R R' η) (-1)).inv.app a ≫
          (cochainDoubleFunctor _ (-1)).map c) =
      ringedToposCotangentDescendedMap ε ε' η p q F F' e d ≫ χ' := by
  intro X Y a' b' A A' K K' r r' χ χ' x y hx hy hu hi hz
  rw [ringedToposCotangentDescendedMap_apply]
  refine descendConormalSquare A A' (ringedToposTotalLeftPullback R R' η)
    (ringedToposTotalLeftPullback B B' p) (ringedToposDerivedPullbackSquareIso ε ε' η p e)
    χ χ' r r' x y (ringedToposCotangentBaseChange.{w} F F' q p d) _ _ hx hy hz ?_ hu hi
  have ha : (cochainDoubleFunctor_mapComplex (modulePullback R B ε) (-1)).choose =
      cochainDoubleFunctorMapComplexIso (modulePullback R B ε) (-1) :=
    Iso.ext (NatTrans.ext (funext (cochainDoubleFunctor_mapComplex_choose_eq _ _)))
  have hb : (cochainDoubleFunctor_mapComplex (modulePullback R' B' ε') (-1)).choose =
      cochainDoubleFunctorMapComplexIso (modulePullback R' B' ε') (-1) :=
    Iso.ext (NatTrans.ext (funext (cochainDoubleFunctor_mapComplex_choose_eq _ _)))
  unfold r r'
  rw [ha, hb]
  exact ringedSquare_double_transition ε ε' η p e (-1) c z hl hr

end HodgeAtoms.Stack.CotangentLocal
