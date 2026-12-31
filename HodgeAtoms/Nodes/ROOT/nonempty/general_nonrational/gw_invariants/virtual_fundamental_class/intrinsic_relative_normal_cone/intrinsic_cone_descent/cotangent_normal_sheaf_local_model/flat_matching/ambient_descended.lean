module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans Bicategory

attribute [local instance] _root_.Child1

universe w

section DescendedMapApply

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
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]


theorem ringedToposCotangentDescendedMap_changeLocalization
    (l₁ l₂ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))) :
    let src := fun (l : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))) =>
      letI := l
      (ringedToposTotalLeftPullback R R' η).obj
        ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F))
    let f := fun (l : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))) =>
      letI := l
      ringedToposCotangentDescendedMap ε ε' η p q F F' e d
    (∀ l : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)),
      letI := l
      IsIso ((derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj.unit.app (src l)) ∧
      IsIso ((derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj.counit.app
        (ringedToposCotangentComplex.{w} F))) →
    ∃ i : src l₁ ≅ src l₂, i.hom ≫ f l₂ = f l₁ := by
  intro src f h
  have aux (l : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))) :
      ∃ i : src l ≅ (unboundedTotalDirectImage ε').obj
        ((ringedToposTotalLeftPullback B B' p).obj (ringedToposCotangentComplex.{w} F)),
      i.hom ≫ (unboundedTotalDirectImage ε').map
        (ringedToposCotangentBaseChange.{w} F F' q p d) = f l := by
    exact ringedToposCotangentDescendedMap_sourceIso ε ε' η p q F F' e d (h l).1 (h l).2
  obtain ⟨i,hi⟩ := aux l₁
  obtain ⟨j,hj⟩ := aux l₂
  refine ⟨i ≪≫ j.symm, ?_⟩
  change (i.hom ≫ j.inv) ≫ f l₂ = f l₁
  rw [Category.assoc, ← hj, Iso.inv_hom_id_assoc, hi]

end DescendedMapApply
end HodgeAtoms.Stack
