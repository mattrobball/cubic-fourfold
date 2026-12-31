module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cubeTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f.geometric).obj R)))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f'.geometric).obj R')))]
set_option backward.isDefEq.respectTransparency false in
/-- Compatible maps for the geometric and change of rings factors induce
compatible maps for the original square of ringed topoi. -/
theorem ringedToposFactorization_compare :
    let B := (ringedInverseImage f.geometric).obj R
    let B' := (ringedInverseImage f'.geometric).obj R'
    let a : RingedToposMorphism R B := ⟨f.geometric, 𝟙 B⟩
    let a' : RingedToposMorphism R' B' := ⟨f'.geometric, 𝟙 B'⟩
    let i := ringedToposMorphismOfRingMap f.structureMap
    let i' := ringedToposMorphismOfRingMap f'.structureMap
    let b := (RingedToposMorphism.squareBaseRingMap f f' h g e).1
    let v : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    ∀ (s : RingedToposMorphism.Iso (a.comp v) (h.comp a'))
      (t : RingedToposMorphism.Iso (i.comp g) (v.comp i')),
      RingedToposChartCellPastes (ringedToposIsoSymm e) (ringedToposIsoSymm s)
        (ringedToposIsoSymm t) (ringedToposIsoSymm (ringedToposFactorizationIso f'))
          (ringedToposIsoSymm (ringedToposFactorizationIso f)) →
    let P := ringedToposTotalLeftPullback R B a
    let P' := ringedToposTotalLeftPullback R' B' a'
    let U := ringedToposTotalLeftPullback B S i
    let U' := ringedToposTotalLeftPullback B' S' i'
    let H := ringedToposTotalLeftPullback R R' h
    let G := ringedToposTotalLeftPullback S S' g
    let V := ringedToposTotalLeftPullback B B' v
    let m := ringedToposPastedPullbackComp a i f (ringedToposIsoSymm (ringedToposFactorizationIso f))
    let m' := ringedToposPastedPullbackComp a' i' f' (ringedToposIsoSymm (ringedToposFactorizationIso f'))
    ∀ {X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
      {X' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R'))}
      {Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf B))}
      {Y' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf B'))}
      {Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
      {Z' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S'))}
      (r : P.obj X ⟶ Y) (r' : P'.obj X' ⟶ Y') (u : U.obj Y ⟶ Z) (u' : U'.obj Y' ⟶ Z')
      (x : H.obj X ⟶ X') (y : V.obj Y ⟶ Y') (z : G.obj Z ⟶ Z'),
    V.map r ≫ y = (ringedToposDerivedPullbackSquareIso a a' h v s).inv.app X ≫ P'.map x ≫ r' →
    G.map u ≫ z = (ringedToposDerivedPullbackSquareIso i i' v g t).inv.app Y ≫ U'.map y ≫ u' →
    G.map (m.inv.app X ≫ U.map r ≫ u) ≫ z =
      (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app X ≫
        (ringedToposTotalLeftPullback R' S' f').map x ≫ m'.inv.app X' ≫ U'.map r' ≫ u' := by
  intro B B' a a' i i' b v s t hp P P' U U' H G V m m' X X' Y Y' Z Z' r r' u u' x y z hr hu
  have h₁ := derivedPullbackSquarePaste_app hp X
  have he0 : ringedToposDerivedPullbackSquareIso h g f f' (ringedToposIsoSymm e) =
      (ringedToposDerivedPullbackSquareIso f f' h g e).symm := by
    apply CategoryTheory.Iso.ext_inv
    exact ringedToposDerivedPullbackSquareIso_swap f f' h g e
  have he1 : ringedToposDerivedPullbackSquareIso h v a a' (ringedToposIsoSymm s) =
      (ringedToposDerivedPullbackSquareIso a a' h v s).symm := by
    apply CategoryTheory.Iso.ext_inv
    exact ringedToposDerivedPullbackSquareIso_swap a a' h v s
  have he2 : ringedToposDerivedPullbackSquareIso v g i i' (ringedToposIsoSymm t) =
      (ringedToposDerivedPullbackSquareIso i i' v g t).symm := by
    apply CategoryTheory.Iso.ext_inv
    exact ringedToposDerivedPullbackSquareIso_swap i i' v g t
  rw [he0, he1, he2] at h₁
  simp only [Iso.symm_hom] at h₁
  have hn := (ringedToposDerivedPullbackSquareIso i i' v g t).inv.naturality r
  have hm := m'.inv.naturality x
  simp only [Functor.comp_map] at hn hm
  rw [G.map_comp, G.map_comp]
  simp only [Category.assoc]
  erw [hu, reassoc_of% hn, ← U'.map_comp_assoc _ y, hr, U'.map_comp _ (_ ≫ r'),
    U'.map_comp _ r', reassoc_of% hm, reassoc_of% h₁]
  simp only [Category.assoc]
  rfl
end HodgeAtoms.Stack.CotangentLocal
