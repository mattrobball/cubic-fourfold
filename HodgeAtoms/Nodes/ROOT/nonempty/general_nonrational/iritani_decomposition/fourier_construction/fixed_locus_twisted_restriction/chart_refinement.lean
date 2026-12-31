module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_projection

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
local notation "Map" k:arg => ofPresheafHom (yoneda.map k)
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The composite comparison is a refinement of the original presentation,
with the same source lift and an identity lift on the base. -/
theorem bigJFixed_chart_refinement {X B S : StackInGroupoids.{u}}
    {g : St X ⟶ St B} {h : St B ⟶ St S}
    (G : RelativeDmCotangentPresentation g) (F : RelativeDmCotangentPresentation (g ≫ h))
    (Q : RelativeDmCotangentPresentationMap F G (𝟙 (St X)) h (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ h)))
    (d : Map (G.chartMap ≫ Q.baseMap) ≅ Map G.chartMap ≫ Map Q.baseMap)
    (u₀ : Map (𝟙 F.base.U) ≅ 𝟙 (St (schemeStack F.base.U))) :
  let c := (Bicategory.associator (B := SchPseudofunctor.{u}) G.source.map g h).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) G.chartComm.symm h ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) (Map G.chartMap) G.base.map h) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (Map G.chartMap) Q.baseComm.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) (Map G.chartMap) (Map Q.baseMap) F.base.map).symm
  let v := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d F.base.map ≪≫ c.symm
  let idc := (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ h)) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ h)).symm
  let u := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) u₀ F.base.map ≪≫
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) F.base.map) ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) F.base.map).symm
  ∀ (ht : _),
    let T := RelativeDmCotangentPresentation.mk (f := g ≫ h) F.base G.source
      (G.chartMap ≫ Q.baseMap) v ht
    ∃ J : RelativeDmCotangentPresentationMap F T (𝟙 _) (𝟙 _) idc,
      J.sourceMap = Q.sourceMap ∧ HEq J.sourceComm Q.sourceComm ∧
      J.baseMap = 𝟙 _ ∧ HEq J.baseComm u := by
  intro c v idc u ht T
  let k := G.chartMap ≫ Q.baseMap
  have cell : yoneda.map G.chartMap ≫ yoneda.map Q.baseMap =
      yoneda.map Q.sourceMap ≫ yoneda.map F.chartMap := by
    simp only [← CategoryTheory.Functor.map_comp, Q.chartsComm]
  let D : Map G.chartMap ≫ Map Q.baseMap ≅ Map Q.sourceMap ≫ Map F.chartMap :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map G.chartMap) (yoneda.map Q.baseMap)).symm ≪≫
      eqToIso (congrArg (fun s => ofPresheafHom s) cell) ≪≫
      Pseudofunctor.ofPresheafMapComp (yoneda.map Q.sourceMap) (yoneda.map F.chartMap)
  exact bigJFixed_tower_projection (𝟙 (St X)) (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ h)) F G.source
    k v ht Q.sourceMap Q.sourceComm Q.chartsComm (d ≪≫ D) u₀ (by
      apply Iso.ext
      have hw := congrArg Iso.hom Q.coherent
      simp only [v,c,D,Iso.trans_hom,Iso.symm_hom,Iso.symm_inv,Iso.trans_inv,
        Bicategory.whiskerRightIso_hom,Bicategory.whiskerRightIso_inv,
        Bicategory.whiskerLeftIso_hom,Bicategory.whiskerLeftIso_inv,
        ← Bicategory.comp_whiskerRight,Category.assoc,Iso.inv_hom_id_assoc] at hw ⊢
      exact hw)

end HodgeAtoms
