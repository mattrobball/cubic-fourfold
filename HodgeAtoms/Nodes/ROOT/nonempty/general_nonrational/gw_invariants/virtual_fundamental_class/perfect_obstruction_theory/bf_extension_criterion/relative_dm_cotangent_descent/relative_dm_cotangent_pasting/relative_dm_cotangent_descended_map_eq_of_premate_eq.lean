module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open scoped Pseudofunctor.StrongTrans Bicategory

universe w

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
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B')
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]

/-- Two descended cotangent comparisons over the same augmentations, the same source
square morphism and the same chart morphisms are equal as soon as their pre-mate
composites on the total sites are equal: the descended comparison is the adjoint mate
of the pre-mate composite, and mating is injective. This is the step that passes from
an equality of polynomial-resolution comparisons to an equality after descent. -/
@[blueprint "relative_dm_cotangent_descended_map_eq_of_premate_eq"]
theorem ringedToposCotangentDescendedMap_eq_of_preMateEq
    (p₁ : RingedToposMorphism B B') (p₂ : RingedToposMorphism B B')
    (q₁ : RingedToposMorphism T T') (q₂ : RingedToposMorphism T T')
    (e₁ : RingedToposMorphism.Iso (ε.comp p₁) (η.comp ε'))
    (e₂ : RingedToposMorphism.Iso (ε.comp p₂) (η.comp ε'))
    (d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp F'))
    (d₂ : RingedToposMorphism.Iso (F.comp p₂) (q₂.comp F'))
    (hPre :
      let A := (derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj
      let L := (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)
      let K := ringedToposCotangentComplex.{w} F
      (ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₁ e₁).hom.app L ≫
          (ringedToposTotalLeftPullback B B' p₁).map (A.counit.app K) ≫
            ringedToposCotangentBaseChange.{w} F F' q₁ p₁ d₁ =
        (ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₂ e₂).hom.app L ≫
          (ringedToposTotalLeftPullback B B' p₂).map (A.counit.app K) ≫
            ringedToposCotangentBaseChange.{w} F F' q₂ p₂ d₂) :
    ringedToposCotangentDescendedMap ε ε' η p₁ q₁ F F' e₁ d₁ =
      ringedToposCotangentDescendedMap ε ε' η p₂ q₂ F F' e₂ d₂ := by
  unfold ringedToposCotangentDescendedMap
  dsimp only
  exact congrArg _ hPre

end HodgeAtoms.Stack
