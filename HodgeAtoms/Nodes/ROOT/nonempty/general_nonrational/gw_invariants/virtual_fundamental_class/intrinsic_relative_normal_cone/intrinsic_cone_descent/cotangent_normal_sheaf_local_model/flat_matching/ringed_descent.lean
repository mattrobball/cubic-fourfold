module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.total_descent

public section
open CategoryTheory.Pretriangulated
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
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]

/-- With the two cotangent comparisons on the total site and the closed
comparison after direct image, the descended triangle starts with the
canonical map of the square. Its boundary uses the same comparisons. -/
theorem ringedToposCotangentTriangle_of_total
    [(unboundedTotalDirectImage ε').CommShift ℤ]
    [(unboundedTotalDirectImage ε').IsTriangulated]
    (hu : IsIso ((derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj.unit.app
      ((ringedToposTotalLeftPullback R R' η).obj
        ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)))))
    (hc : IsIso ((derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj.counit.app
      (ringedToposCotangentComplex.{w} F)))
    {X Y Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf B'))}
    {I : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R'))}
    {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk f g δ ∈ distTriang _)
    (ζ : (ringedToposTotalLeftPullback B B' p).obj (ringedToposCotangentComplex.{w} F) ≅ X)
    (j : Y ≅ ringedToposCotangentComplex.{w} F')
    (k : I ≅ (unboundedTotalDirectImage ε').obj Z)
    (b : (unboundedTotalDirectImage ε').obj (ringedToposCotangentComplex.{w} F') ⟶ I)
    (ha : ζ.hom ≫ f ≫ j.hom = ringedToposCotangentBaseChange.{w} F F' q p d)
    (hb : b ≫ k.hom = (unboundedTotalDirectImage ε').map (j.inv ≫ g)) :
    let A := (derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj
    let A' := (derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj
    let K := ringedToposCotangentComplex.{w} F
    let L := (unboundedTotalDirectImage ε).obj K
    let W := unboundedTotalDirectImage ε'
    let θ := ringedToposDerivedPullbackSquareIso.{w} ε ε' η p e
    let i := θ.app L ≪≫ (ringedToposTotalLeftPullback B B' p).mapIso (asIso (A.counit.app K)) ≪≫ ζ
    let u := asIso (A'.unit.app ((ringedToposTotalLeftPullback R R' η).obj L)) ≪≫ W.mapIso i
    Triangle.mk (ringedToposCotangentDescendedMap ε ε' η p q F F' e d) b
      (k.hom ≫ W.map δ ≫ (W.commShiftIso 1).hom.app X ≫ u.inv⟦(1 : ℤ)⟧') ∈ distTriang _ := by
  intro A A' K L W θ i u
  rw [ringedToposCotangentDescendedMap_apply]
  refine chartTriangle_of_totalSite A' i j k ht _ b ?_ hb
  dsimp only [i, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, asIso_hom]
  rw [Category.assoc, Category.assoc, ha]

end DescendedMapApply
end HodgeAtoms.Stack
