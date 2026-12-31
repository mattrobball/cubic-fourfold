module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.NormalSheafChartChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCommonBase
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false in
/-- Lift an ambient chart change and the identity to one refinement over the given base. -/
theorem chartCommonAmbient_exists {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (mc : ∀ {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y),
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from schemeStackMap (f ≫ g)) ≅ schemeStackMap f ≫ schemeStackMap g)
    (u v : RelativeConeEmbeddingChart p) (k : NormalSheafChartChange p mc v u)
    (A : RelativeDmCotangentPresentation u.toTarget)
    (C : RelativeDmCotangentPresentation v.toTarget)
    (hc : C.base = A.base) :
    let b := 𝟙 S.toSchPseudofunctor
    let m {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
        (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := schemeStackMap f
    let a := k.ambient
    let eg := a.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.P).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) v.toTarget).symm
    ∃ C' : RelativeDmCotangentPresentation v.toTarget, C'.base = A.base ∧
      Nonempty (RelativeDmCotangentPresentationMap A C' (m a.ambientMap) b eg) ∧
      Nonempty (RelativeDmCotangentPresentationMap C C'
        (𝟙 (schemeStack v.P).toSchPseudofunctor) b
        ((Bicategory.leftUnitor (a := (schemeStack v.P).toSchPseudofunctor)
          (b := S.toSchPseudofunctor) v.toTarget) ≪≫
         (Bicategory.rightUnitor (a := (schemeStack v.P).toSchPseudofunctor)
          (b := S.toSchPseudofunctor) v.toTarget).symm)) := by
  intro b m a eg
  cases C with
  | mk c src t cell cov =>
    change c = A.base at hc
    subst c
    let C₀ : RelativeDmCotangentPresentation v.toTarget := ⟨A.base, src, t, cell, cov⟩
    let s : (ofPresheafHom (yoneda.map (𝟙 A.base.U)) :
        (schemeStack A.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun f => ofPresheafHom f) (yoneda.map_id A.base.U)) ≪≫
        Pseudofunctor.ofPresheafMapId (yoneda.obj A.base.U)
    let eq := whiskerRightIso s A.base.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack A.base.U).toSchPseudofunctor)
        (b := S.toSchPseudofunctor) A.base.map)
    let ep := eq ≪≫ (Bicategory.rightUnitor (a := (schemeStack A.base.U).toSchPseudofunctor)
        (b := S.toSchPseudofunctor) A.base.map).symm
    obtain ⟨C',G,H,hC',-⟩ := relativeDmCotangentCommonRefinement_exactBase A C₀
      (m a.ambientMap) b eg A.base (𝟙 _) (𝟙 A.base.U) ep eq (by infer_instance)
    exact ⟨C',hC',⟨G⟩,⟨H⟩⟩
end HodgeAtoms.Stack.CotangentLocal
