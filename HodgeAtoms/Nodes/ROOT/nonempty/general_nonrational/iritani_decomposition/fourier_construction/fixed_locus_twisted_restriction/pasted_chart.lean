module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.composite_cover.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
local notation "Map" k:arg => ofPresheafHom (yoneda.map k)

set_option backward.isDefEq.respectTransparency false in
/-- The pasted atlas with the specified comparison of chart maps gives
a relative presentation of the composite. -/
theorem bigJFixed_pasted_chart {X B S : StackInGroupoids.{u}}
    {g : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {h : B.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (G : RelativeDmCotangentPresentation g) (b : SmoothAtlas S.toSchPseudofunctor)
    (l : G.base.U ⟶ b.U) (v : Map l ≫ b.map ≅ G.base.map ≫ h)
    (hv : _) (d : Map (G.chartMap ≫ l) ≅ Map G.chartMap ≫ Map l) :
    let _R := RelativeDmCotangentPresentation.mk (f := h) b G.base l v hv
    let c : G.source.map ≫ (g ≫ h) ≅ (Map G.chartMap ≫ Map l) ≫ b.map := (Bicategory.associator (B := SchPseudofunctor.{u}) G.source.map g h).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) G.chartComm.symm h ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) (Map G.chartMap) G.base.map h) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (Map G.chartMap) v.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) (Map G.chartMap) (Map l) b.map).symm
    ∃ (F : RelativeDmCotangentPresentation (g ≫ h)) (hf : _),
      F = RelativeDmCotangentPresentation.mk (f := (g ≫ h)) b G.source (G.chartMap ≫ l)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d b.map ≪≫ c.symm) hf := by
  intro R c
  obtain ⟨m,e,f,w,he,hs⟩ := bigJFixed_composite_cover
    (X := X) (B := B) (S := S) (U := schemeStack G.source.U) (V := schemeStack G.base.U)
    (W := schemeStack b.U) g h G.source.map G.base.map b.map (Map G.chartMap) (Map l)
    G.chartComm.symm v.symm (bigJFixed_chart_cover G) (bigJFixed_chart_cover R)
  refine ⟨_,?_,rfl⟩
  refine ⟨m,e,f ≪≫ d.symm,?_,he,hs⟩
  apply Iso.ext
  have hw := congrArg Iso.hom w
  change (Bicategory.whiskerRightIso e (g ≫ h) ≪≫ c).hom = _ at hw
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv, Bicategory.comp_whiskerRight, ← Category.assoc] at hw ⊢
  exact congrArg (fun r => r ≫ (d.inv ▷ b.map)) hw

end HodgeAtoms
