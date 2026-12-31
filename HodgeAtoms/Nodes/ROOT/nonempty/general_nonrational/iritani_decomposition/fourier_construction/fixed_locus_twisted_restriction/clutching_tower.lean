module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prescribed_transitivity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.same_base

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_comparison

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Extend a given uncut presentation without changing its domain term. -/
theorem bigJFixed_clutching_extend
    {B : Scheme.{0}} {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (hB : IsAlgebraicStack (schemeStack B))
    (q : St X ⟶ St D) (γ : St D ⟶ St C)
    (s : St C ⟶ St (schemeStack B)) (t : St D ⟶ St (schemeStack B))
    (E : (q ≫ γ) ≫ s = q ≫ t) (P : RelativeDmCotangentPresentation γ)
    (F : RelativeDmCotangentPresentation ((q ≫ γ) ≫ s))
    (G : RelativeDmCotangentPresentation (q ≫ γ))
    (U : StackCotangentTransitivityForComposite (q ≫ γ) s hX hC hB G F)
    (ha : G.base = P.base) (hF : F.base = schemeStackSmoothAtlas B) :
    ∃ (R : RelativeDmCotangentPresentation q)
      (W : StackCotangentTransitivityForComposite q γ hX hD hC R G) (he : _),
      RelativeDmCotangentPresentation.mk (f := γ) G.base R.base
        W.chartComparison.baseMap W.chartComparison.baseComm he = P ∧
      Nonempty (StackCotangentTransitivityForComposite q t hX hD hB R
        (E ▸ F : RelativeDmCotangentPresentation (q ≫ t))) := by
  obtain ⟨a,b,k,e,he⟩ := P
  change G.base = a at ha
  have hR : ∃ R : RelativeDmCotangentPresentation q, R.base = b :=
    ⟨RelativeDmCotangentPresentation.ofSmoothAtlas hX hD b,
      RelativeDmCotangentPresentation.ofSmoothAtlas_base hX hD b⟩
  obtain ⟨R,hb⟩ := hR
  subst a b
  obtain ⟨R',P,hb,hk,hc⟩ := relativeDmCotangentCommonRefinement_fixedBase G R
    (𝟙 X.toSchPseudofunctor) γ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (q.vcomp γ)) k e
  have hp : ∃ he', RelativeDmCotangentPresentation.mk (f := γ) G.base R'.base
      P.baseMap P.baseComm he' = ⟨G.base,R.base,k,e,he⟩ := by
    suffices ∀ (d : SmoothAtlas D.toSchPseudofunctor) (hd : d = R.base)
        (l : d.U ⟶ G.base.U) (w : ofPresheafHom (yoneda.map l) ≫ G.base.map ≅ d.map ≫ γ),
        l = eqToHom (congrArg SmoothAtlas.U hd) ≫ k → HEq w e →
        ∃ hw, RelativeDmCotangentPresentation.mk (f := γ) G.base d l w hw =
          ⟨G.base,R.base,k,e,he⟩ from this R'.base hb _ _ hk hc
    rintro d rfl l w hl hw
    simp only [eqToHom_refl, Category.id_comp] at hl
    subst l
    cases eq_of_heq hw
    exact ⟨he, rfl⟩
  obtain ⟨he',eq⟩ := hp
  obtain ⟨W,hT⟩ := bigJFixed_prescribed_transitivity hX hD hC R' G P
    (bigJFixed_chart_lift (h := γ) ⟨G.base,R'.base,P.baseMap,P.baseComm,he'⟩)
  subst P
  refine ⟨R',W,he',eq,?_⟩
  let l := W.chartComparison.sourceMap
  let m := U.chartComparison.sourceMap
  have z : ofPresheafHom (yoneda.map (l ≫ m)) ≫ F.source.map ≅ R'.source.map := by
    rw [Functor.map_comp]
    let d : ofPresheafHom (yoneda.map l ≫ yoneda.map m) ≅
        ofPresheafHom (yoneda.map l) ≫ ofPresheafHom (yoneda.map m) :=
      Pseudofunctor.ofPresheafMapComp (yoneda.map l) (yoneda.map m)
    exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d F.source.map ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _
        (U.chartComparison.sourceComm ≪≫ Bicategory.rightUnitor _) ≪≫
      W.chartComparison.sourceComm ≪≫ Bicategory.rightUnitor _
  let A := (E ▸ F : RelativeDmCotangentPresentation (q ≫ t))
  have ha : A.base = schemeStackSmoothAtlas B := by
    exact (show ∀ (f : St X ⟶ St (schemeStack B)) (e : (q ≫ γ) ≫ s = f),
      (e ▸ F : RelativeDmCotangentPresentation f).base = schemeStackSmoothAtlas B from
        by rintro _ rfl; exact hF) _ E
  have hz : ∃ l : R'.source.U ⟶ A.source.U,
      Nonempty (ofPresheafHom (yoneda.map l) ≫ A.source.map ≅ R'.source.map) := by
    suffices ∀ (f : St X ⟶ St (schemeStack B)) (e : (q ≫ γ) ≫ s = f),
        let A' := (e ▸ F : RelativeDmCotangentPresentation f)
        ∃ l : R'.source.U ⟶ A'.source.U,
          Nonempty (ofPresheafHom (yoneda.map l) ≫ A'.source.map ≅ R'.source.map) from this _ E
    rintro _ rfl
    exact ⟨_,⟨z⟩⟩
  obtain ⟨l',⟨z'⟩⟩ := hz
  obtain ⟨V⟩ := exists_presentationMap_to_scheme q t R' A ha l' z'
  exact stackCotangentTransitivity_of_lift hX hD hB R' A V
    (isSmoothAtlasLift_schemeStack t A.base R'.base ha V.baseMap V.baseComm)

/-- Simultaneous transitivity presentations for a family over the cut
and uncut bases, retaining the prescribed presentation of clutching. -/
theorem bigJFixed_clutching_tower
    {B : Scheme.{0}} {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (hB : IsAlgebraicStack (schemeStack B))
    (q : St X ⟶ St D) (γ : St D ⟶ St C)
    (s : St C ⟶ St (schemeStack B)) (t : St D ⟶ St (schemeStack B))
    (E : (q ≫ γ) ≫ s = q ≫ t) (P : RelativeDmCotangentPresentation γ) :
    ∃ (F : RelativeDmCotangentPresentation ((q ≫ γ) ≫ s))
      (G : RelativeDmCotangentPresentation (q ≫ γ)) (R : RelativeDmCotangentPresentation q)
      (W : StackCotangentTransitivityForComposite q γ hX hD hC R G) (he : _),
      RelativeDmCotangentPresentation.mk (f := γ) G.base R.base
        W.chartComparison.baseMap W.chartComparison.baseComm he = P ∧
      F.base = schemeStackSmoothAtlas B ∧
      Nonempty (StackCotangentTransitivityForComposite (q ≫ γ) s hX hC hB G F) ∧
      Nonempty (StackCotangentTransitivityForComposite q t hX hD hB R
        (E ▸ F : RelativeDmCotangentPresentation (q ≫ t))) := by
  obtain ⟨a,b,k,e,he⟩ := P
  have hG : ∃ (G : RelativeDmCotangentPresentation (q ≫ γ))
      (F : RelativeDmCotangentPresentation ((q ≫ γ) ≫ s)), G.base = a ∧
      F.base = schemeStackSmoothAtlas B ∧
      Nonempty (StackCotangentTransitivityForComposite (q ≫ γ) s hX hC hB G F) := by
    obtain ⟨F,hF,U⟩ := bigJFixed_evaluation_transitivity hX hC hB (q ≫ γ) s a
    exact ⟨_,F,RelativeDmCotangentPresentation.ofSmoothAtlas_base hX hC a,hF,U⟩
  obtain ⟨G,F,ha,hF,⟨U⟩⟩ := hG
  obtain ⟨R,W,he',eq,V⟩ := bigJFixed_clutching_extend hX hC hD hB q γ s t E
    ⟨a,b,k,e,he⟩ F G U ha hF
  exact ⟨F,G,R,W,he',eq,hF,⟨U⟩,V⟩

end HodgeAtoms.Stack
