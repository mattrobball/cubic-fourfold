module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
local notation "Map" k:arg => ofPresheafHom (yoneda.map k)
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- For two charts with the same base atlas, a square over the identity
is determined by the source comparison and its compatibility over the base. -/
theorem bigJFixed_tower_projection {X Y S : StackInGroupoids.{u}}
    {p : St X ⟶ St S} {q : St Y ⟶ St S} (g : St Y ⟶ St X) (e : g ≫ p ≅ q)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas (St Y))
    (l : a.U ⟶ A.base.U) (v : Map l ≫ A.base.map ≅ a.map ≫ q)
    (hv : _) (k : a.U ⟶ A.source.U) (s : Map k ≫ A.source.map ≅ a.map ≫ g)
    (hk : k ≫ A.chartMap = l) (d : Map l ≅ Map k ≫ Map A.chartMap)
    (u₀ : Map (𝟙 A.base.U) ≅ 𝟙 (St (schemeStack A.base.U)))
    (hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p ≪≫ (Bicategory.associator (B := SchPseudofunctor.{u}) a.map g p) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a.map e ≪≫
      v.symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d A.base.map =
      (Bicategory.associator (B := SchPseudofunctor.{u}) (Map k) A.source.map p) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (Map k) A.chartComm.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) (Map k) (Map A.chartMap) A.base.map).symm) :
    let B := RelativeDmCotangentPresentation.mk (f := q) A.base a l v hv
    let u := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) u₀ A.base.map ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) A.base.map) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) A.base.map).symm
    ∃ I : RelativeDmCotangentPresentationMap A B g (𝟙 _) (e ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q).symm),
      I.sourceMap = k ∧ HEq I.sourceComm s ∧ I.baseMap = 𝟙 _ ∧ HEq I.baseComm u := by
  intro B u
  refine ⟨⟨k,𝟙 _,s,u,hk.trans (Category.comp_id l).symm,?_⟩,rfl,HEq.rfl,rfl,HEq.rfl⟩
  intro K L P Q cell D
  have hd : D = Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (Map l) u₀ ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (Map l)) ≪≫ d := by
    apply Iso.ext
    exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _
  dsimp only
  rw [hd]
  refine Eq.trans ?_ (Eq.trans hc ?_)
  case refine_2 =>
    apply Iso.ext
    simp only [K,P,Iso.trans_hom,Iso.symm_hom,Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerLeftIso_inv,Category.assoc]
  apply Iso.ext
  simp only [u,B,K,L,Q,Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv]
  ext T y
  simp
  erw [(A.base.map.app T).toFunctor.map_id _, Category.id_comp]

end HodgeAtoms
