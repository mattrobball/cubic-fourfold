module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

section

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
  (a : (ringedInverseImage g.geometric).obj A ⟶ A')
  (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]

include a comm in
/-- For sites in universe `w`, the cotangent map of a commutative square of ringed
topoi. It is obtained by transposing the simplicial comparison on universal
differentials across module pullback and direct image, applying the alternating
face complex, extending to nonpositive cohomological degrees, and passing to the
total left derived module pullback. -/
@[blueprint "ringed_topos_cotangent_base_change"]
def ringedToposCotangentMap :
    (ringedToposTotalLeftPullback B B' g).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ)) ⟶
      DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ') := by
  let F := modulePullback B B' g
  let adj : F ⊣ moduleDirectImage g :=
    CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction B B' g
  let H := modulePullback_preserves_kflat_and_quasi_iso B B' g
  letI : F.Additive := H.choose
  let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
  let s := cotangentSimplicialModuleOfSheafMap.{w} φ
  let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
  let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
  let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map m
  let G := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B))
    (ComplexShape.up ℤ)
  letI : G.HasLeftDerivedFunctor W := H.choose_spec.2
  let K := cotangentCochainComplexOfSheafMap.{w} φ
  let K₀ := (HomotopyCategory.quotient _ _).obj K
  let K₁ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  exact (ringedToposTotalLeftPullback B B' g).map
      ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
    (G.totalLeftDerivedCounit DerivedCategory.Qh W).app K₀ ≫
    (DerivedCategory.quotientCompQhIso _).hom.app K₁ ≫ DerivedCategory.Q.map n

end

section ToposSquare

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

/-- The base-change map for a 2-commutative square of ringed topoi, using the
composition and invertible 2-morphisms of ringed-topos morphisms. Its map of base
rings is the composite supplied by the square's invertible comparison. -/
def ringedToposCotangentBaseChange :
    (ringedToposTotalLeftPullback S S' g).obj (ringedToposCotangentComplex.{w} f) ⟶
      ringedToposCotangentComplex.{w} f' :=
  let base := RingedToposMorphism.squareBaseRingMap f f' h g e
  ringedToposCotangentMap f.structureMap f'.structureMap g base.1 base.2

end ToposSquare

end HodgeAtoms.Stack
