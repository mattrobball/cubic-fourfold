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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_parallel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_alignment
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false

local notation "sm(" f ")" => ofPresheafHom (yoneda.map f)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- One refined transitivity tower carries both the identity comparison
and the chosen endomorphism, with both squares commuting. -/
theorem bigJFixed_parallel_geometry {X B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S))
    (τ : StackInGroupoids.Hom X X)
    {G : RelativeDmCotangentPresentation g}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    (hj : J.base = schemeStackSmoothAtlas S)
    (c : (τ ≫ g : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ g ≫ 𝟙 B.toSchPseudofunctor)
    (w₀ : (𝟙 St[X] ≫ (g.vcomp h) : St[X] ⟶ St[schemeStack S]) ≅ (g.vcomp h) ≫ 𝟙 St[schemeStack S])
    (w₁ : (τ ≫ (g.vcomp h) : St[X] ⟶ St[schemeStack S]) ≅ (g.vcomp h) ≫ 𝟙 St[schemeStack S]) :
    let a := G.base
    let u₀ : ofPresheafHom (yoneda.map (𝟙 a.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => ofPresheafHom s) (yoneda.map_id a.U)) ≪≫
        Pseudofunctor.ofPresheafMapId (yoneda.obj a.U)
    let ep := Bicategory.whiskerRightIso u₀ a.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack a.U).toSchPseudofunctor)
        (b := B.toSchPseudofunctor) a.map) ≪≫
      (Bicategory.rightUnitor (a := (schemeStack a.U).toSchPseudofunctor)
        (b := B.toSchPseudofunctor) a.map).symm
    ∃ (F : RelativeDmCotangentPresentation g) (K : RelativeDmCotangentPresentation (g.vcomp h))
      (V : StackCotangentTransitivityForComposite g h hX hB hS F K)
      (hk : K.base = schemeStackSmoothAtlas S)
      (P₀ : RelativeDmCotangentPresentationMap G F (𝟙 _) (𝟙 _)
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g) ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm))
      (P₁ : RelativeDmCotangentPresentationMap G F τ (𝟙 _) c)
      (ha : F.base = G.base),
      P₀.baseMap = eqToHom (congrArg SmoothAtlas.U ha) ∧ HEq P₀.baseComm ep ∧
      P₁.baseMap = eqToHom (congrArg SmoothAtlas.U ha) ∧ HEq P₁.baseComm ep ∧
      ∃ (A₀ : RelativeDmCotangentPresentationMap J K (𝟙 St[X]) (𝟙 _) w₀)
        (A₁ : RelativeDmCotangentPresentationMap J K τ (𝟙 _) w₁),
        A₀.baseMap = eqToHom (congrArg SmoothAtlas.U (hk.trans hj.symm)) ∧
        A₁.baseMap = eqToHom (congrArg SmoothAtlas.U (hk.trans hj.symm)) ∧
        HEq (P₀.comp U.chartComparison) (V.chartComparison.comp A₀) ∧
        HEq (P₁.comp U.chartComparison) (V.chartComparison.comp A₁) := by
  intro a u₀ ep
  obtain ⟨F,P₀,P₁,ha,hp₀,he₀,hp₁,he₁⟩ := bigJFixed_relative_lifts G τ c
  let L₀ := U.chartComparison
  let E₀ := (Bicategory.associator (B := SchPseudofunctor.{0}) (sm(P₀.sourceMap)) (sm(L₀.sourceMap)) J.source.map) ≪≫
    (sm(P₀.sourceMap) ◁ᵢ (L₀.sourceComm ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) G.source.map))) ≪≫ P₀.sourceComm
  let E₁ := (Bicategory.associator (B := SchPseudofunctor.{0}) (sm(P₁.sourceMap)) (sm(L₀.sourceMap)) J.source.map) ≪≫
    (sm(P₁.sourceMap) ◁ᵢ (L₀.sourceComm ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) G.source.map))) ≪≫ P₁.sourceComm
  obtain ⟨K,hk,A₀,A₁,hA₀,hA₁,V,v,k,hv,hs,x,y₀,y₁,H₀,H₁⟩ :=
    bigJFixed_ground_parallel hX τ J hj w₀ w₁ F.source.map
      (sm(P₀.sourceMap) ≫ sm(L₀.sourceMap)) (sm(P₁.sourceMap) ≫ sm(L₀.sourceMap)) E₀ E₁
  obtain ⟨⟨B',⟨W,m,ms,mu⟩,q,i,o⟩,Q₀,Q₁,hb,hw,hm,_,hp₀',hc₀,hr₀,hd₀,hp₁',hc₁,hr₁,hd₁⟩ :=
    bigJFixed_pair_precomp P₀ P₁ v hv hs
  change W = V at hw
  subst W
  have hm' : m = sm(v) ≫ F.source.map := eq_of_heq hm
  subst m
  let F' : RelativeDmCotangentPresentation g := ⟨B',⟨V,sm(v) ≫ F.source.map,ms,mu⟩,q,i,o⟩
  obtain ⟨L⟩ := exists_presentationMap_to_scheme g h F' K hk k x
  obtain ⟨R,_,hr',hd'⟩ := bigJFixed_ground_map (A := K) (I := F') (τ := 𝟙 St[X]) (h := h)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)) hk k
    (x ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) F'.source.map).symm) L.baseMap L.baseComm
  obtain ⟨D,hD⟩ := bigJFixed_prescribed_transitivity hX hB hS F' K R
    (isSmoothAtlasLift_schemeStack h K.base F'.base hk R.baseMap R.baseComm)
  refine ⟨F',K,D,hk,Q₀,Q₁,hb.trans ha,?_,hc₀.trans he₀,?_,hc₁.trans he₁,A₀,A₁,hA₀,hA₁,?_⟩
  · have hx := hp₀'.trans (heq_of_eq hp₀)
    exact eq_of_heq (hx.trans (by
      generalize F'.base = b at hb ⊢
      subst b
      exact HEq.rfl))
  · have hx := hp₁'.trans (heq_of_eq hp₁)
    exact eq_of_heq (hx.trans (by
      generalize F'.base = b at hb ⊢
      subst b
      exact HEq.rfl))
  · rw [hD]
    exact ⟨bigJFixed_ground_alignment hj L₀ P₀ A₀ v k x y₀ H₀ Q₀ R rfl HEq.rfl hr₀ hd₀ (heq_of_eq hr') hd',
      bigJFixed_ground_alignment hj L₀ P₁ A₁ v k x y₁ H₁ Q₁ R rfl HEq.rfl hr₁ hd₁ (heq_of_eq hr') hd'⟩
end HodgeAtoms.Stack
