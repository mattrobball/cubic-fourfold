module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transitivity_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NaiveCotangentConeMapInvertible

public section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Triangulated Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe w u

/-- Invertible structure maps induce invertible base ring comparisons. -/
theorem affineObstruction_atlas_base_iso {C D C' D' : Type w}
    [Category.{w} C] [Category.{w} D] [Category.{w} C'] [Category.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S)
    (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R')
    (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f')) [IsIso h.structureMap] :
    IsIso (RingedToposMorphism.squareBaseRingMap f f' h g e).val := by
  rw [RingedToposMorphism.squareBaseRingMap_val]
  let i := ((RingedToposMorphism.inverseImageCompositionComparison f.geometric g.geometric).app R).symm ≪≫
    (RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).app R ≪≫
    (RingedToposMorphism.inverseImageCompositionComparison h.geometric f'.geometric).app R ≪≫
    (ringedInverseImage f'.geometric).mapIso (asIso h.structureMap)
  exact i.isIso_hom

/-- The structure map of a ringed morphism isomorphic to the identity is invertible. -/
theorem affineObstruction_identity_structure
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{w}} (f : RingedToposMorphism R R)
    (e : RingedToposMorphism.Iso f (RingedToposMorphism.id R)) :
    IsIso f.structureMap := by
  rw [← e.structureMap_compat]
  change IsIso (_ ≫ (RingedToposMorphism.inverseImageIdentityComparison J).hom.app R)
  exact ((RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).app R ≪≫
    (RingedToposMorphism.inverseImageIdentityComparison J).app R).isIso_hom

local notation "EtaleRing" X:arg => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

set_option backward.isDefEq.respectTransparency false in
/-- Transitivity over a fixed DM base for the descended arrow of arbitrary presentations. -/
theorem affineObstruction_dm_triangle
    {X Y S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsDeligneMumford S)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ 𝟙 S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing Y))] :
    let d := (RelativeDmCotangentDescent hX hY hS.isAlgebraicStack hS.isAlgebraicStack
      f f' g (𝟙 S.toSchPseudofunctor) e A B).val
    let K := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (EtaleRing Y))).obj
      (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} _
        (inducedEtaleRingedToposMorphism g hX hY).structureMap)
    ∃ (b : B.cotangentObject hY hS.isAlgebraicStack ⟶ K)
      (c : K ⟶ ((dmStackDerivedPullback g hX hY).obj
        (A.cotangentObject hX hS.isAlgebraicStack))⟦(1 : ℤ)⟧),
      Triangle.mk d b c ∈ distTriang _ := by
  intro d K
  let α := Iso.refl g
  let h := 𝟙 S.toSchPseudofunctor
  let F := inducedEtaleRingedToposMorphism f hS hX
  let F' := inducedEtaleRingedToposMorphism f' hS hY
  let G := inducedEtaleRingedToposMorphism g hX hY
  let H := inducedEtaleRingedToposMorphism h hS hS
  let E := Bicategory.whiskerRightIso α.symm f ≪≫ e
  let δ : RingedToposMorphism.Iso (F.comp G) (H.comp F') :=
    (ringedToposIsoSymm (etaleRingedToposCompositionIso f g hS hX hY)).trans
      ((etaleRingedToposTwoCellIso hS hY E).trans
        (etaleRingedToposCompositionIso h f' hS hS hY))
  have hH : IsIso H.structureMap :=
    affineObstruction_identity_structure H (etaleRingedToposIdentityIso S hS)
  let a := RingedToposMorphism.squareBaseRingMap F F' H G δ
  have ha : IsIso a.val := affineObstruction_atlas_base_iso F F' H G δ
  obtain ⟨y, z, hy⟩ := affineObstruction_transitivity_unit F.structureMap F'.structureMap G a.1 a.2
  let L := A.cotangentObject hX hS.isAlgebraicStack
  let i := (dmStackDerivedPullback g hX hY).mapIso (dmCotangentPresentationIso hX hS f A) ≪≫
    ((dmEtaleDerivedTwoMorphism hX hY α).app L).symm
  let j := dmCotangentPresentationIso hY hS f' B
  have hn : i.hom ≫ d ≫ j.inv = ringedToposCotangentBaseChange F F' H G δ := by
    rw [show i.hom = _ from Iso.trans_hom _ _, Category.assoc]
    exact dmCotangentPresentationIso_naturality hX hS hY hS α e A B
  rw [ringedToposCotangentBaseChange_def] at hn
  have ht := Stacks.NaiveCotangentConeInvertible.distTriang_mk_of_iso _ hy i.symm j.symm
    (Iso.refl K)
  change Triangle.mk (i.inv ≫ ringedToposCotangentMap F.structureMap F'.structureMap G a.1 a.2 ≫
    j.hom) _ _ ∈ distTriang _ at ht
  rw [← hn] at ht
  have hx : i.inv ≫ (i.hom ≫ d ≫ j.inv) ≫ j.hom = d := by
    rw [Category.assoc i.hom, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hx] at ht
  exact ⟨_, _, ht⟩

end HodgeAtoms.Stack
