module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.AlgebraicGeometry.Geometrically.Integral

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open scoped Pseudofunctor.StrongTrans Bicategory

universe w u

section RingedSquare

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]


end RingedSquare

section DerivedMate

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
  (η : RingedToposMorphism R R') (p : RingedToposMorphism B B')
  (q : RingedToposMorphism T T')
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B')
  (e : RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
  (d : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]



set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
include e d q in
/-- Test the descended comparison on the primed total site. If the augmentation
counits at the two cotangent objects are invertible and the primed pullback
reflects isomorphisms, invertibility is equivalent to invertibility of the
cotangent map on the total sites. -/
theorem ringedToposCotangentDescendedMap_isIso_iff
    [Functor.ReflectsIsomorphisms (ringedToposTotalLeftPullback R' B' ε')]
    (hε : IsIso ((derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj.counit.app
      (ringedToposCotangentComplex.{w} F)))
    (hε' : IsIso ((derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj.counit.app
      (ringedToposCotangentComplex.{w} F'))) :
    IsIso (ringedToposCotangentDescendedMap ε ε' η p q F F' e d) ↔
      IsIso (ringedToposCotangentBaseChange.{w} F F' q p d) := by
  let A := (derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj
  let A' := (derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj
  let K := ringedToposCotangentComplex.{w} F
  let K' := ringedToposCotangentComplex.{w} F'
  let L := (unboundedTotalDirectImage ε).obj K
  let P := ringedToposTotalLeftPullback B B' p
  let P' := ringedToposTotalLeftPullback R' B' ε'
  let θ := ringedToposDerivedPullbackSquareIso.{w} ε ε' η p e
  let γ := ringedToposCotangentBaseChange.{w} F F' q p d
  let r := ringedToposCotangentDescendedMap ε ε' η p q F F' e d
  have mate : P'.map r ≫ A'.counit.app K' =
      θ.hom.app L ≫ P.map (A.counit.app K) ≫ γ := by
    let m := θ.hom.app L ≫ P.map (A.counit.app K) ≫ γ
    change P'.map ((A'.homEquiv _ K') m) ≫ A'.counit.app K' = m
    exact (A'.homEquiv_counit _ _ ((A'.homEquiv _ K') m)).symm.trans
      ((A'.homEquiv _ K').symm_apply_apply m)
  have : IsIso (A.counit.app K) := hε
  have : IsIso (A'.counit.app K') := hε'
  constructor
  · intro hr
    have : IsIso r := hr
    have : IsIso (θ.hom.app L ≫ P.map (A.counit.app K) ≫ γ) := by
      rw [← mate]
      infer_instance
    have : IsIso (P.map (A.counit.app K) ≫ γ) :=
      (isIso_comp_left_iff (θ.hom.app L) _).mp inferInstance
    exact (isIso_comp_left_iff (P.map (A.counit.app K)) γ).mp inferInstance
  · intro hγ
    have : IsIso γ := hγ
    have : IsIso (P'.map r ≫ A'.counit.app K') := by
      rw [mate]
      infer_instance
    have : IsIso (P'.map r) := (isIso_comp_right_iff _ (A'.counit.app K')).mp inferInstance
    exact isIso_of_reflects_iso r P'

end DerivedMate

section StackSquare



end StackSquare

end HodgeAtoms.Stack
