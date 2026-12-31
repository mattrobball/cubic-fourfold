module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_composite.api
public section
open CategoryTheory CategoryTheory.Sheaf Limits DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

attribute [local irreducible] modulePullback ringedToposTotalLeftPullback
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "QF[" F "]" => Functor.mapDerivedCategoryFactors F
local notation "C[" F "]" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {C D B : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
  (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
  (l k : RingedToposMorphism R T)
  (a : RingedToposMorphism.Iso k l) (b : RingedToposMorphism.Iso k (f.comp g))
  {C' D' : Type w} [SmallCategory C'] [SmallCategory D']
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]
  (p : RingedToposMorphism R R') (q : RingedToposMorphism S S')
  (h : RingedToposMorphism R' S')
  (i : RingedToposMorphism.Iso (f.comp q) (p.comp h))
  (F : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf R'))
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (P : SheafOfModules.{w} (ringCatSheaf R') ⥤ SheafOfModules.{w} (ringCatSheaf S'))
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (G : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (L : SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf S'))
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (M : SheafOfModules.{w} (ringCatSheaf R') ⥤ SheafOfModules.{w} (ringCatSheaf T))
  [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  (N : SheafOfModules.{w} (ringCatSheaf S') ⥤ SheafOfModules.{w} (ringCatSheaf T))
  [N.Additive] [PreservesFiniteLimits N] [PreservesFiniteColimits N]
  (ρ : (modulePullback.{w} R R' p) ≅ F) (β : (modulePullback.{w} R' S' h) ≅ P) (γ : (modulePullback.{w} R S f) ≅ G) (ρ' : (modulePullback.{w} S S' q) ≅ L)
  (E : (ringedToposTotalLeftPullback.{w} R R' p) ≅ D[F]) (δ : (ringedToposTotalLeftPullback.{w} R' S' h) ≅ D[P]) (Δ : (ringedToposTotalLeftPullback.{w} R S f) ≅ D[G]) (E' : (ringedToposTotalLeftPullback.{w} S S' q) ≅ D[L])

  [((modulePullback.{w} R S f)).Additive]
  [((modulePullback.{w} S T g)).Additive]
  [((modulePullback.{w} R T l)).Additive]
  [((modulePullback.{w} R R' p)).Additive]
  [((modulePullback.{w} S S' q)).Additive]
  [((modulePullback.{w} R' S' h)).Additive]

/-- A chart change commuting with the ordinary comparison and restriction square
also commutes with the derived two-cell and composition comparisons. -/
theorem markedChartRingedTransport
    (z : modulePullback R T l ⟶ G ⋙ modulePullback S T g)
    (y : ringedToposTotalLeftPullback R T l ≅
      ringedToposTotalLeftPullback R S f ⋙ ringedToposTotalLeftPullback S T g) :
    (∀ X, E.hom.app (Q.obj X) = ((ringedToposPullbackCochainComparison.{w} R R' p)).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex ρ.hom (.up ℤ)).app X) ≫ (QF[F]).inv.app X) →
    (∀ X, δ.hom.app (Q.obj X) = ((ringedToposPullbackCochainComparison.{w} R' S' h)).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex β.hom (.up ℤ)).app X) ≫ (QF[P]).inv.app X) →
    (∀ X, Δ.hom.app (Q.obj X) = ((ringedToposPullbackCochainComparison.{w} R S f)).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex γ.hom (.up ℤ)).app X) ≫ (QF[G]).inv.app X) →
    (∀ X, E'.hom.app (Q.obj X) = ((ringedToposPullbackCochainComparison.{w} S S' q)).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex ρ'.hom (.up ℤ)).app X) ≫ (QF[L]).inv.app X) →
    ∀ (j : F ⋙ P ≅ G ⋙ L),
    (∀ X, ((modulePullbackCompIso p h).inv ≫ (modulePullbackTwoIso i).inv ≫
      (modulePullbackCompIso f q).hom).app X ≫ ρ'.hom.app (((modulePullback.{w} R S f)).obj X) ≫ L.map (γ.hom.app X) =
      β.hom.app (((modulePullback.{w} R R' p)).obj X) ≫ P.map (ρ.hom.app X) ≫ j.hom.app X) →
    ∀ (d : M ≅ P ⋙ N) (b₀ : (modulePullback.{w} R T l) ≅ F ⋙ M) (b₁ : (modulePullback.{w} S T g) ≅ L ⋙ N)
      (c : (ringedToposTotalLeftPullback.{w} R T l) ≅ D[F] ⋙ D[M]) (c' : (ringedToposTotalLeftPullback.{w} S T g) ≅ D[L] ⋙ D[N]),
    (∀ X, c.hom.app (Q.obj X) ≫ (D[M]).map ((QF[F]).hom.app X) ≫
      (QF[M]).hom.app ((C[F]).obj X) =
      ((ringedToposPullbackCochainComparison.{w} R T l)).app X ≫ Q.map ((NatTrans.mapHomologicalComplex b₀.hom (.up ℤ)).app X)) →
    (∀ X, c'.hom.app (Q.obj X) ≫ (D[N]).map ((QF[L]).hom.app X) ≫
      (QF[N]).hom.app ((C[L]).obj X) =
      ((ringedToposPullbackCochainComparison.{w} S T g)).app X ≫ Q.map ((NatTrans.mapHomologicalComplex b₁.hom (.up ℤ)).app X)) →
    (∀ X, b₀.hom.app X ≫ d.hom.app (F.obj X) ≫ N.map (j.hom.app X) =
      z.app X ≫ b₁.hom.app (G.obj X)) →
    (∀ X, y.hom.app (Q.obj X) ≫ (ringedToposTotalLeftPullback S T g).map (Δ.hom.app (Q.obj X)) ≫
      (ringedToposTotalLeftPullback S T g).map ((QF[G]).hom.app X) ≫
      (ringedToposPullbackCochainComparison S T g).app ((C[G]).obj X) =
      (ringedToposPullbackCochainComparison R T l).app X ≫
        Q.map ((NatTrans.mapHomologicalComplex z (.up ℤ)).app X)) →
    ∃ t : D[M] ≅ D[P] ⋙ D[N],
      (∀ X, t.hom.app (Q.obj X) ≫ (D[N]).map ((QF[P]).hom.app X) ≫
        (QF[N]).hom.app ((C[P]).obj X) =
        (QF[M]).hom.app X ≫ Q.map ((Functor.mapHomologicalComplexCompIso d.symm
          (ComplexShape.up ℤ)).inv.app X)) ∧
      ∀ X, c.hom.app X ≫ t.hom.app ((D[F]).obj X) ≫
        (D[N]).map (δ.inv.app _ ≫ ((ringedToposTotalLeftPullback.{w} R' S' h)).map (E.inv.app X) ≫
          (ringedToposDerivedPullbackSquareIso f h p q i).hom.app X ≫
          E'.hom.app (((ringedToposTotalLeftPullback.{w} R S f)).obj X)) =
        y.hom.app X ≫ c'.hom.app ((ringedToposTotalLeftPullback R S f).obj X) := by
  intro hE hδ hΔ hE' j hj d b₀ b₁ c c' hc hc' hz hy
  obtain ⟨t,ht⟩ := markedChartDerivedIso P M N d
  obtain ⟨J,hJ,hQ⟩ := markedExactRingedCochainComparison f h p q i F P G L ρ β γ ρ'
    E δ Δ E' hE hδ hΔ hE' j hj
  refine ⟨t,ht,?_⟩
  intro X
  exact markedChartTransportCancel F P G L M N j d b₀ b₁ z hz
    (ringedToposPullbackCochainComparison R T l) (ringedToposPullbackCochainComparison S T g)
    J t c c' hQ ht hc hc' Δ y hy X (by
      have hn := δ.inv.naturality (E.inv.app X)
      rw [← reassoc_of% hn, reassoc_of% hJ, Iso.inv_hom_id_app, Category.comp_id])

end HodgeAtoms.Stack
