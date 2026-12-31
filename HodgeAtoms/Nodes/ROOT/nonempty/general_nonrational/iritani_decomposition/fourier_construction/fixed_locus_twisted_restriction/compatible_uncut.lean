module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_transitivity

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.same_base

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_pullback
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false

/-- Choose the uncut comparison over a fixed prestable atlas and keep
the ground presentation through the étale refinement of the source. -/
theorem bigJFixed_compatible_uncut
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B} {f : StackInGroupoids.Hom Y B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨B,h⟩)
    (τ : StackInGroupoids.Hom Y X)
    {G : RelativeDmCotangentPresentation g}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    (hj : J.base = schemeStackSmoothAtlas S)
    (c : (τ ≫ g : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ 𝟙 B.toSchPseudofunctor) :
    ∃ (F : RelativeDmCotangentPresentation f) (K : RelativeDmCotangentPresentation (f.vcomp h))
      (V : StackCotangentTransitivityForComposite f h hY hB hS F K),
      F.base = G.base ∧ K.base = schemeStackSmoothAtlas S ∧
      ∃ i : (dmStackDerivedPullback τ hX hY).obj (U.pullback⟦(1 : ℤ)⟧) ≅ V.pullback⟦(1 : ℤ)⟧,
      (dmStackDerivedPullback τ hX hY).map U.transitivity ≫ i.hom =
        (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c G F).val ≫ V.transitivity := by
  have h₀ : ∃ (F₀ : RelativeDmCotangentPresentation f)
      (K : RelativeDmCotangentPresentation (f.vcomp h)),
      F₀.base = G.base ∧ K.base = schemeStackSmoothAtlas S ∧
      Nonempty (StackCotangentTransitivityForComposite f h hY hB hS F₀ K) := by
    obtain ⟨K,hK,hV⟩ := bigJFixed_evaluation_transitivity hY hB hS f h G.base
    exact ⟨_,K,RelativeDmCotangentPresentation.ofSmoothAtlas_base hY hB G.base,hK,hV⟩
  obtain ⟨⟨b,t,k,e,o⟩,K,hb,hK,⟨V₀⟩⟩ := h₀
  change b = G.base at hb
  subst b
  let F₀ : RelativeDmCotangentPresentation f := ⟨G.base,t,k,e,o⟩
  let a := G.base
  let u₀ : ofPresheafHom (yoneda.map (𝟙 a.U)) ≅ 𝟙 _ :=
    eqToIso (congrArg (fun s => ofPresheafHom s) (yoneda.map_id a.U)) ≪≫
      Pseudofunctor.ofPresheafMapId (yoneda.obj a.U)
  let ep := Bicategory.whiskerRightIso u₀ a.map ≪≫
    (Bicategory.leftUnitor (a := (schemeStack a.U).toSchPseudofunctor)
      (b := B.toSchPseudofunctor) a.map) ≪≫
    (Bicategory.rightUnitor (a := (schemeStack a.U).toSchPseudofunctor)
      (b := B.toSchPseudofunctor) a.map).symm
  obtain ⟨F,P,ha,hp,he,v,_,_,⟨hv⟩⟩ := relativeDmCotangentCommonRefinement_fixedBaseSource
    G F₀ τ (𝟙 B.toSchPseudofunctor) c (𝟙 a.U) ep
  let l := V₀.chartComparison.sourceMap
  have z : ofPresheafHom (yoneda.map (v ≫ l)) ≫ K.source.map ≅ F.source.map := by
    rw [Functor.map_comp]
    let d : ofPresheafHom (yoneda.map v ≫ yoneda.map l) ≅
        ofPresheafHom (yoneda.map v) ≫ ofPresheafHom (yoneda.map l) :=
      Pseudofunctor.ofPresheafMapComp (yoneda.map v) (yoneda.map l)
    exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d K.source.map ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _
        (V₀.chartComparison.sourceComm ≪≫ Bicategory.rightUnitor _) ≪≫ hv
  obtain ⟨R⟩ := exists_presentationMap_to_scheme f h F K hK (v ≫ l) z
  obtain ⟨V⟩ := stackCotangentTransitivity_of_lift hY hB hS F K R
    (isSmoothAtlasLift_schemeStack h K.base F.base hK R.baseMap R.baseComm)
  exact ⟨F,K,V,ha,hK,bigJFixed_uncut_transitivity h hX hY hB hS hs τ U V hj hK P ha
    (hp.trans (Category.comp_id _)) he⟩

end HodgeAtoms.Stack
