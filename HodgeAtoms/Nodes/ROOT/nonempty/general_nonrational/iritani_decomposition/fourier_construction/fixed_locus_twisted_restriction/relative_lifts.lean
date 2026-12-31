module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCommonBase
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Simultaneous lifts of the identity and an endomorphism to a
single presentation on the prescribed base atlas. -/
theorem bigJFixed_relative_lifts {X B : StackInGroupoids.{0}}
    {g : StackInGroupoids.Hom X B} (G : RelativeDmCotangentPresentation g)
    (k : StackInGroupoids.Hom X X)
    (c : (k ≫ g : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ g ≫ 𝟙 B.toSchPseudofunctor) :
    let a := G.base
    let u₀ : ofPresheafHom (yoneda.map (𝟙 a.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => ofPresheafHom s) (yoneda.map_id a.U)) ≪≫
        Pseudofunctor.ofPresheafMapId (yoneda.obj a.U)
    let ep := Bicategory.whiskerRightIso u₀ a.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack a.U).toSchPseudofunctor)
        (b := B.toSchPseudofunctor) a.map) ≪≫
      (Bicategory.rightUnitor (a := (schemeStack a.U).toSchPseudofunctor)
        (b := B.toSchPseudofunctor) a.map).symm
    ∃ (F : RelativeDmCotangentPresentation g)
      (P₀ : RelativeDmCotangentPresentationMap G F (𝟙 _) (𝟙 _)
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g) ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm))
      (P₁ : RelativeDmCotangentPresentationMap G F k (𝟙 _) c)
      (ha : F.base = G.base),
      P₀.baseMap = eqToHom (congrArg SmoothAtlas.U ha) ∧ HEq P₀.baseComm ep ∧
      P₁.baseMap = eqToHom (congrArg SmoothAtlas.U ha) ∧ HEq P₁.baseComm ep := by
  intro a u₀ ep
  let t := Bicategory.whiskerRightIso u₀ a.map ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) a.map
  obtain ⟨F,P₁,P₀,ha,h₁,h₀,e₁,e₀,_⟩ :=
    relativeDmCotangentCommonRefinement_twoMaps G G k (𝟙 _) c a (𝟙 _) (𝟙 _) ep t (by infer_instance)
  refine ⟨F,P₀,P₁,ha,h₀.trans (Category.comp_id _),?_,h₁.trans (Category.comp_id _),e₁⟩
  unfold t at e₀
  erw [CategoryTheory.Iso.trans_assoc] at e₀
  exact e₀
end HodgeAtoms.Stack
