module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.descended_change
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adjoint_projection
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.composition_iso
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.ringed_projection
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_base.api
public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans Bicategory

attribute [local instance] _root_.Child1

universe w
open CochainComplex DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false in
/-- Compute the cone of a descended cotangent comparison using the composition map on the total site. -/
theorem coneSpecialization_siteProjection
  {C C' D D' E E' : Type w}
  [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
  [SmallCategory E] [SmallCategory E']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
  {R : Sheaf J CommRingCat.{w}} {R' : Sheaf J' CommRingCat.{w}}
  {B : Sheaf K CommRingCat.{w}} {B' : Sheaf K' CommRingCat.{w}}
  {T : Sheaf M CommRingCat.{w}} {T' : Sheaf M' CommRingCat.{w}}
  (augU : RingedToposMorphism R B) (augT : RingedToposMorphism R' B')
  (η : RingedToposMorphism R R')
  (d : RingedToposMorphism B B') (q : RingedToposMorphism T T')
  (t : RingedToposMorphism T B) (s : RingedToposMorphism T' B')
  (cmp : RingedToposMorphism.Iso (augU.comp d) (η.comp augT))
  (e : RingedToposMorphism.Iso (t.comp d) (q.comp s))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
  (z : (ringedInverseImage s.geometric).obj T' ⟶ (ringedInverseImage d.geometric).obj B)
  (hz : z ≫ d.structureMap = s.structureMap)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage d.geometric).obj B)))] :
    let K := ringedToposCotangentComplex.{w} t
    let LP := (unboundedTotalDirectImage augU).obj K
    let A := (ringedToposTotalLeftPullback R R' η).obj LP
    let adj := (derivedPullbackDirectImageAdjunction.{w} _ _ augT).derivedAdj
    let adjP := (derivedPullbackDirectImageAdjunction.{w} _ _ augU).derivedAdj
    let N := ringedToposCotangentComplex.{w} s
    let Z := ringedToposCotangentComplex.{w} d
    let H := unboundedTotalDirectImage augT
    let G := ringedToposTotalLeftPullback _ _ augT
    let F := modulePullback _ _ augT
    letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ augT).choose
    let P := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let α := (ringedInverseImage d.geometric).map t.structureMap
    let β := d.structureMap
    let f := ringedCotangentCompositionChainMap α β
    let m := RingedToposMorphism.squareBaseRingMap t s q d e
    ∀ (_hp : IsIso (adjP.counit.app K)) (_hn : IsIso (adj.counit.app N))
      (_hz' : IsIso (adj.counit.app Z)) (_hm' : IsIso m.val)
      (ι : Q ⋙ G ≅ P ⋙ Q)
      (X Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf R')) ℤ)
      (l : X ⟶ Y) (x : Q.obj X ≅ A) (y : Q.obj Y ≅ H.obj N),
      Q.map l ≫ y.hom = x.hom ≫ ringedToposCotangentDescendedMap augU augT η d
        q t s cmp e →
      let j := cotangentTowerBaseChangeIso (α ≫ β) s.structureMap
        (asIso m.val) m.property.symm
      let θ := ringedToposDerivedPullbackSquareIso augU augT η d cmp
      let i₀ := θ.app LP ≪≫ (ringedToposTotalLeftPullback _ _ d).mapIso
        (asIso (adjP.counit.app K))
      ∀ (i : (ringedToposTotalLeftPullback _ _ d).obj K ≅ Q.obj ((Arrow.mk f).left))
        (p : Q.obj (mappingCone f) ⟶ Z),
        i.hom ≫ Q.map f ≫ j.hom =
          ringedToposCotangentBaseChange.{w} t s q d e →
        Epi ((homologyFunctor _ (-1)).map p) →
        Q.map (mappingCone.inr f) ≫ p = j.hom ≫
          cotangentIdentityChange s.structureMap β z hz →
        let E := ι.app (mappingCone l) ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso l F)
        let a := (ι.app X).symm ≪≫ G.mapIso x ≪≫ i₀ ≪≫ i
        let b := (ι.app Y).symm ≪≫ G.mapIso y ≪≫ asIso (adj.counit.app N) ≪≫ j.symm
        ∃ (π : Q.obj (mappingCone l) ⟶ H.obj Z)
          (c : Q.obj (mappingCone (P.map l)) ≅ Q.obj (mappingCone f)),
          CoherentConeMap (P.map l) f a.hom b.hom c.hom ∧
          G.map π ≫ adj.counit.app Z = E.hom ≫ c.hom ≫ p ∧
          Epi ((homologyFunctor _ (-1)).map (G.map π)) ∧
          Q.map (mappingCone.inr l) ≫ π = y.hom ≫ H.map
            (cotangentIdentityChange s.structureMap β z hz) := by
  intro K LP A adj adjP N Z H G F
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ augT).choose
  intro P α β f m hp hn hz' hm' ι X Y l x y hl j θ i₀ i p hi he hr E a b
  refine coneSpecialization_adjointProjection F adj ι l f hn hz' x y (i₀ ≪≫ i) j ?_
    (cotangentIdentityChange s.structureMap β z hz) p he hr
  rw [hl, ringedToposCotangentDescendedMap_apply, Iso.trans_hom, Category.assoc i₀.hom, hi]
  dsimp only [i₀,Iso.trans_hom,Functor.mapIso_hom,asIso_hom]
  rw [Category.assoc]
  rfl
end HodgeAtoms.Stack
