module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1

universe u

section DescentPullbackGen

variable {C D D' E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory D']
  [SmallCategory E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {M : GrothendieckTopology E}
  {R : Sheaf J CommRingCat.{u + 1}} {B : Sheaf K CommRingCat.{u + 1}}
  {B' : Sheaf K' CommRingCat.{u + 1}} {R' : Sheaf M CommRingCat.{u + 1}}
  (ε : Sheaf.RingedToposMorphism R B) (ε' : Sheaf.RingedToposMorphism R' B')
  (η : Sheaf.RingedToposMorphism R R') (p : Sheaf.RingedToposMorphism B B')
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R'))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]

/-- Descent commutes with derived pullback over a commutative square of
ringed topoi: the comparison is the adjoint mate of the square comparison
followed by the counit on the source total site. -/
noncomputable def descentPullbackHomGen
    (e : Sheaf.RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    (Y : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B))) :
    (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R R' η).obj
        ((unboundedTotalDirectImage ε).obj Y) ⟶
      (unboundedTotalDirectImage ε').obj
        ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).obj Y) :=
  let adj' := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
    R' B' ε').derivedAdj
  let adj := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
    R B ε).derivedAdj
  let θ := ringedToposDerivedPullbackSquareIso ε ε' η p e
  adj'.homEquiv _ _
    (θ.hom.app ((unboundedTotalDirectImage ε).obj Y) ≫
      (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map (adj.counit.app Y))

/-- The descent-pullback comparison is natural in the total-site object. -/
theorem descentPullbackHomGen_naturality
    (e : Sheaf.RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    (Y Y' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B)))
    (f : Y ⟶ Y') :
    (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R R' η).map
        ((unboundedTotalDirectImage ε).map f) ≫
        descentPullbackHomGen ε ε' η p e Y' =
      descentPullbackHomGen ε ε' η p e Y ≫
        (unboundedTotalDirectImage ε').map
          ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map f) := by
  let adj' := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
    R' B' ε').derivedAdj
  let adj := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
    R B ε).derivedAdj
  let θ := ringedToposDerivedPullbackSquareIso ε ε' η p e
  have hθ := θ.hom.naturality ((unboundedTotalDirectImage ε).map f)
  have hcoun := adj.counit.naturality f
  simp only [Functor.comp_obj, Functor.comp_map] at hθ
  simp only [Functor.comp_map, Functor.id_map] at hcoun
  have hform : ∀ Z : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B)),
      descentPullbackHomGen ε ε' η p e Z = adj'.homEquiv _ _
        (θ.hom.app ((unboundedTotalDirectImage ε).obj Z) ≫
          (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map
            (adj.counit.app Z)) := fun Z => rfl
  rw [hform Y', hform Y, ← adj'.homEquiv_naturality_left,
    ← adj'.homEquiv_naturality_right]
  congr 1
  rw [← Category.assoc, hθ, Category.assoc, ← Functor.map_comp, hcoun, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- When the source counit is invertible and the primed counit at the pulled
back object is invertible, descent commutes with pullback: the comparison
becomes invertible after pullback along the primed augmentation, which
reflects isomorphisms. -/
theorem descentPullbackHomGen_isIso_of_reflects
    [CategoryTheory.Functor.ReflectsIsomorphisms
      (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R' B' ε')]
    (e : Sheaf.RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    (Y : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B)))
    (hc : IsIso (((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
      R B ε).derivedAdj).counit.app Y))
    (hc' : IsIso (((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
      R' B' ε').derivedAdj).counit.app
        ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).obj Y))) :
    IsIso (descentPullbackHomGen ε ε' η p e Y) := by
  let adj' := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
    R' B' ε').derivedAdj
  let adj := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
    R B ε).derivedAdj
  let θ := ringedToposDerivedPullbackSquareIso ε ε' η p e
  have hform : descentPullbackHomGen ε ε' η p e Y = adj'.homEquiv _ _
      (θ.hom.app ((unboundedTotalDirectImage ε).obj Y) ≫
        (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map
          (adj.counit.app Y)) := rfl
  have hcomp : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R' B' ε').map
        (descentPullbackHomGen ε ε' η p e Y) ≫
        adj'.counit.app ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback
          B B' p).obj Y) =
      θ.hom.app ((unboundedTotalDirectImage ε).obj Y) ≫
        (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map
          (adj.counit.app Y) := by
    calc (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R' B' ε').map
          (descentPullbackHomGen ε ε' η p e Y) ≫
          adj'.counit.app ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback
            B B' p).obj Y)
        = (adj'.homEquiv _ _).symm (descentPullbackHomGen ε ε' η p e Y) := by
          rw [hform]
          exact (adj'.homEquiv_counit _ _
            (adj'.homEquiv _ _
              (θ.hom.app ((unboundedTotalDirectImage ε).obj Y) ≫
                (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map
                  (adj.counit.app Y)))).symm
      _ = θ.hom.app ((unboundedTotalDirectImage ε).obj Y) ≫
            (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map
              (adj.counit.app Y) := by
          rw [hform]
          exact Equiv.symm_apply_apply _ _
  haveI : IsIso (adj.counit.app Y) := hc
  haveI : IsIso (adj'.counit.app
      ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).obj Y)) := hc'
  haveI : IsIso ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback R' B' ε').map
        (descentPullbackHomGen ε ε' η p e Y) ≫
        adj'.counit.app ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback
          B B' p).obj Y)) := by
    rw [hcomp]
    infer_instance
  haveI : IsIso ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback
        R' B' ε').map (descentPullbackHomGen ε ε' η p e Y)) :=
    IsIso.of_isIso_comp_right
      ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback R' B' ε').map
        (descentPullbackHomGen ε ε' η p e Y))
      (adj'.counit.app ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback
        B B' p).obj Y))
  exact CategoryTheory.Functor.ReflectsIsomorphisms.reflects
    (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R' B' ε')
    (descentPullbackHomGen ε ε' η p e Y)

end DescentPullbackGen

/-- Descent-pullback comparison is invertible given counit invertibility at
the source object and at its pullback, and reflection along the primed
augmentation. -/
theorem comp_descent_isIso_gen
    {C D D' E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory D']
    [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    {M : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{u + 1}} {B : Sheaf K CommRingCat.{u + 1}}
    {B' : Sheaf K' CommRingCat.{u + 1}} {R' : Sheaf M CommRingCat.{u + 1}}
    (ε : Sheaf.RingedToposMorphism R B) (ε' : Sheaf.RingedToposMorphism R' B')
    (η : Sheaf.RingedToposMorphism R R') (p : Sheaf.RingedToposMorphism B B')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (e_sq : Sheaf.RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    (Y : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B)))
    [CategoryTheory.Functor.ReflectsIsomorphisms
      (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R' B' ε')]
    (hc : IsIso (((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
      R B ε).derivedAdj).counit.app Y))
    (hc' : IsIso (((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
      R' B' ε').derivedAdj).counit.app
        ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).obj Y))) :
    IsIso (descentPullbackHomGen ε ε' η p e_sq Y) :=
  descentPullbackHomGen_isIso_of_reflects ε ε' η p e_sq Y hc hc'

/-- The final compatibility of the descent-pullback comparison with the
pasted base-change maps, from naturality in the source object. -/
theorem comp_final_eq
    {C D D' E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory D']
    [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    {M : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{u + 1}} {B : Sheaf K CommRingCat.{u + 1}}
    {B' : Sheaf K' CommRingCat.{u + 1}} {R' : Sheaf M CommRingCat.{u + 1}}
    (ε : Sheaf.RingedToposMorphism R B) (ε' : Sheaf.RingedToposMorphism R' B')
    (η : Sheaf.RingedToposMorphism R R') (p : Sheaf.RingedToposMorphism B B')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (e_sq : Sheaf.RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    (Y LA' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B)))
    (Z W : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B')))
    (κP : Y ⟶ LA')
    (κP' : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).obj LA' ⟶ W)
    (κc : Z ⟶ W)
    (c : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).obj Y ≅ Z)
    (hκc : c.hom ≫ κc =
      (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map κP ≫ κP') :
    (descentPullbackHomGen ε ε' η p e_sq Y ≫
        (unboundedTotalDirectImage ε').map c.hom) ≫
      (unboundedTotalDirectImage ε').map κc =
    (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R R' η).map
        ((unboundedTotalDirectImage ε).map κP) ≫
      descentPullbackHomGen ε ε' η p e_sq LA' ≫
        (unboundedTotalDirectImage ε').map κP' := by
  calc (descentPullbackHomGen ε ε' η p e_sq Y ≫
          (unboundedTotalDirectImage ε').map c.hom) ≫
        (unboundedTotalDirectImage ε').map κc
      = descentPullbackHomGen ε ε' η p e_sq Y ≫
          (unboundedTotalDirectImage ε').map (c.hom ≫ κc) := by
        rw [Category.assoc, ← Functor.map_comp]
    _ = descentPullbackHomGen ε ε' η p e_sq Y ≫
          (unboundedTotalDirectImage ε').map
            ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map κP ≫ κP') := by
        rw [hκc]
    _ = (descentPullbackHomGen ε ε' η p e_sq Y ≫
          (unboundedTotalDirectImage ε').map
            ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map κP)) ≫
          (unboundedTotalDirectImage ε').map κP' := by
        rw [Functor.map_comp, ← Category.assoc]
    _ = ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback R R' η).map
          ((unboundedTotalDirectImage ε).map κP) ≫
          descentPullbackHomGen ε ε' η p e_sq LA') ≫
          (unboundedTotalDirectImage ε').map κP' := by
        rw [← descentPullbackHomGen_naturality ε ε' η p e_sq Y LA' κP]
    _ = (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R R' η).map
          ((unboundedTotalDirectImage ε).map κP) ≫
          descentPullbackHomGen ε ε' η p e_sq LA' ≫
            (unboundedTotalDirectImage ε').map κP' := by
        rw [Category.assoc]

/-- The invertible descent-pullback comparison assembles with the isomorphism
between the two pulled-back source objects to give the final compatible
isomorphism. -/
theorem comp_final_iso
    {C D D' E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory D']
    [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    {M : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{u + 1}} {B : Sheaf K CommRingCat.{u + 1}}
    {B' : Sheaf K' CommRingCat.{u + 1}} {R' : Sheaf M CommRingCat.{u + 1}}
    (ε : Sheaf.RingedToposMorphism R B) (ε' : Sheaf.RingedToposMorphism R' B')
    (η : Sheaf.RingedToposMorphism R R') (p : Sheaf.RingedToposMorphism B B')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (e_sq : Sheaf.RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    (Y LA' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B)))
    (Z W : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B')))
    (κP : Y ⟶ LA')
    (κP' : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).obj LA' ⟶ W)
    (κc : Z ⟶ W)
    (c : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).obj Y ≅ Z)
    [CategoryTheory.Functor.ReflectsIsomorphisms
      (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R' B' ε')]
    (hc : IsIso (((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
      R B ε).derivedAdj).counit.app Y))
    (hc' : IsIso (((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
      R' B' ε').derivedAdj).counit.app
        ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).obj Y)))
    (hκc : c.hom ≫ κc =
      (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map κP ≫ κP') :
    ∃ i : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R R' η).obj
        ((unboundedTotalDirectImage ε).obj Y) ≅ (unboundedTotalDirectImage ε').obj Z,
      i.hom ≫ (unboundedTotalDirectImage ε').map κc =
        (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R R' η).map
          ((unboundedTotalDirectImage ε).map κP) ≫
        descentPullbackHomGen ε ε' η p e_sq LA' ≫
          (unboundedTotalDirectImage ε').map κP' := by
  haveI : IsIso (descentPullbackHomGen ε ε' η p e_sq Y) :=
    comp_descent_isIso_gen ε ε' η p e_sq Y hc hc'
  refine ⟨(asIso (descentPullbackHomGen ε ε' η p e_sq Y)).trans
    ((unboundedTotalDirectImage ε').mapIso c), ?_⟩
  exact comp_final_eq ε ε' η p e_sq Y LA' Z W κP κP' κc c hκc

/-- Unfolding equation for the descent-pullback comparison. -/
theorem descentPullbackHomGen_apply
    {C D D' E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory D']
    [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    {M : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{u + 1}} {B : Sheaf K CommRingCat.{u + 1}}
    {B' : Sheaf K' CommRingCat.{u + 1}} {R' : Sheaf M CommRingCat.{u + 1}}
    (ε : Sheaf.RingedToposMorphism R B) (ε' : Sheaf.RingedToposMorphism R' B')
    (η : Sheaf.RingedToposMorphism R R') (p : Sheaf.RingedToposMorphism B B')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (e : Sheaf.RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    (Y : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B))) :
    descentPullbackHomGen ε ε' η p e Y =
      ((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
        R' B' ε').derivedAdj).homEquiv _ _
        ((ringedToposDerivedPullbackSquareIso ε ε' η p e).hom.app
            ((unboundedTotalDirectImage ε).obj Y) ≫
          (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map
            (((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
              R B ε).derivedAdj).counit.app Y)) := by
  rfl

end HodgeAtoms.Stack
