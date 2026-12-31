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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prescribed_transitivity.api
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false

/-- Choose relative and absolute presentations over the prescribed atlases
so the two composites of comparison maps agree, including their cells. -/
theorem bigJFixed_uncut_geometry
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B} {f : StackInGroupoids.Hom Y B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S))
    (τ : StackInGroupoids.Hom Y X)
    {G : RelativeDmCotangentPresentation g}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    (hj : J.base = schemeStackSmoothAtlas S)
    (c : (τ ≫ g : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ 𝟙 B.toSchPseudofunctor)
    (w : (τ ≫ (g.vcomp h) : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      (f.vcomp h) ≫ 𝟙 (schemeStack S).toSchPseudofunctor) :
    let a := G.base
    let u₀ : ofPresheafHom (yoneda.map (𝟙 a.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => ofPresheafHom s) (yoneda.map_id a.U)) ≪≫
        Pseudofunctor.ofPresheafMapId (yoneda.obj a.U)
    let ep := Bicategory.whiskerRightIso u₀ a.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack a.U).toSchPseudofunctor)
        (b := B.toSchPseudofunctor) a.map) ≪≫
      (Bicategory.rightUnitor (a := (schemeStack a.U).toSchPseudofunctor)
        (b := B.toSchPseudofunctor) a.map).symm
    ∃ (F : RelativeDmCotangentPresentation f) (K : RelativeDmCotangentPresentation (f.vcomp h))
      (V : StackCotangentTransitivityForComposite f h hY hB hS F K)
      (hk : K.base = schemeStackSmoothAtlas S)
      (P : RelativeDmCotangentPresentationMap G F τ (𝟙 B.toSchPseudofunctor) c)
      (ha : F.base = G.base),
      P.baseMap = eqToHom (congrArg SmoothAtlas.U ha) ∧ HEq P.baseComm ep ∧
      ∃ A : RelativeDmCotangentPresentationMap J K τ (𝟙 _) w,
        A.baseMap = eqToHom (congrArg SmoothAtlas.U (hk.trans hj.symm)) ∧
        HEq (P.comp U.chartComparison) (V.chartComparison.comp A) := by
  intro a u₀ ep
  obtain ⟨K,hk,A,hA,ht⟩ := bigJFixed_ground_cover hX hY τ J hj w
  obtain ⟨F,P,ha,hp,he⟩ := relativeDmCotangentSameBaseLift G
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hY hB G.base)
    (RelativeDmCotangentPresentation.ofSmoothAtlas_base hY hB G.base) τ c
  obtain ⟨F',P',R,hb,hp',he',hc⟩ := bigJFixed_ground_compare hj hk U.chartComparison P A ht
  obtain ⟨V,hv⟩ := bigJFixed_prescribed_transitivity hY hB hS F' K R
    (isSmoothAtlasLift_schemeStack h K.base F'.base hk R.baseMap R.baseComm)
  refine ⟨F',K,V,hk,P',hb.trans ha,?_,he'.trans he,A,hA,?_⟩
  · have hx := hp'.trans (heq_of_eq hp)
    exact eq_of_heq (hx.trans (by
      generalize F'.base = b at hb ⊢
      subst b
      exact HEq.rfl))
  · rw [hv]
    exact hc
end HodgeAtoms.Stack
