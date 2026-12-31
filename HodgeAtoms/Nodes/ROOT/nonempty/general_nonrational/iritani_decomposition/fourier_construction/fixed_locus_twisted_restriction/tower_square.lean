module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pasted_chart

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_refinement

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
local notation "Map" k:arg => ofPresheafHom (yoneda.map k)
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The two maps to the pasted chart use precisely the lifted source
maps of the transitivity diagram and a common identity on the base. -/
theorem bigJFixed_tower_square {X B S : StackInGroupoids.{u}}
    {g : St X ⟶ St B} {h : St B ⟶ St S}
    (G : RelativeDmCotangentPresentation g) (F : RelativeDmCotangentPresentation (g ≫ h))
    (Q : RelativeDmCotangentPresentationMap F G (𝟙 (St X)) h (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ h)))
    (hv : _) :
    let R := RelativeDmCotangentPresentation.mk (f := h) F.base G.base Q.baseMap Q.baseComm hv
    let e := Iso.refl (g ≫ h) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ h)).symm
    let idc := (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ h)) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ h)).symm
    ∃ (v : Map (G.chartMap ≫ Q.baseMap) ≫ F.base.map ≅ G.source.map ≫ (g ≫ h)) (ht : _),
      let T := RelativeDmCotangentPresentation.mk (f := g ≫ h) F.base G.source
        (G.chartMap ≫ Q.baseMap) v ht
      ∃ (I : RelativeDmCotangentPresentationMap R T g (𝟙 _) e)
        (J : RelativeDmCotangentPresentationMap F T (𝟙 _) (𝟙 _) idc),
        I.sourceMap = G.chartMap ∧ HEq I.sourceComm G.chartComm ∧
        J.sourceMap = Q.sourceMap ∧ HEq J.sourceComm Q.sourceComm ∧
        I.baseMap = 𝟙 _ ∧ J.baseMap = 𝟙 _ ∧ HEq I.baseComm J.baseComm := by
  intro R e idc
  let k := G.chartMap ≫ Q.baseMap
  let d : Map k ≅ Map G.chartMap ≫ Map Q.baseMap := by
    dsimp only [k]
    rw [yoneda.map_comp]
    exact Pseudofunctor.ofPresheafMapComp _ _
  let u₀ : Map (𝟙 F.base.U) ≅ 𝟙 (St (schemeStack F.base.U)) := by
    rw [yoneda.map_id]
    exact Pseudofunctor.ofPresheafMapId _
  let c := (Bicategory.associator (B := SchPseudofunctor.{u}) G.source.map g h).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) G.chartComm.symm h ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) (Map G.chartMap) G.base.map h) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (Map G.chartMap) Q.baseComm.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) (Map G.chartMap) (Map Q.baseMap) F.base.map).symm
  let v := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d F.base.map ≪≫ c.symm
  obtain ⟨_,ht,rfl⟩ := bigJFixed_pasted_chart G F.base Q.baseMap Q.baseComm hv d
  refine ⟨v,ht,?_⟩
  intro T
  obtain ⟨I,ik,is,ib,iu⟩ := bigJFixed_tower_projection g (Iso.refl _) R G.source k v ht
    G.chartMap G.chartComm rfl d u₀ (by
        apply Iso.ext
        ext W y
        simp [v,c,R])
  obtain ⟨J,jk,js,jb,ju⟩ := bigJFixed_chart_refinement G F Q d u₀ ht
  exact ⟨I,J,ik,is,jk,js,ib,jb,iu.trans ju.symm⟩

end HodgeAtoms
