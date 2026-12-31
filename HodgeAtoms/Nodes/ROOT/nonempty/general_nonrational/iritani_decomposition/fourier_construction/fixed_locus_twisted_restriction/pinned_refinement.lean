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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCommonBase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Refine a chosen presentation on the matching stack over its fixed
base atlas and realize the prescribed comparison with the uncut chart. -/
theorem bigJFixed_pinned_refinement {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (q : St X ⟶ St D) (γ : St D ⟶ St C) (T : RelativeDmCotangentPresentation γ)
    (G : RelativeDmCotangentPresentation (q ≫ γ)) (R : RelativeDmCotangentPresentation q)
    (ha : G.base = T.base) (hb : R.base = T.source) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) R.source hX
    let η := inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX
    ∃ (R' : RelativeDmCotangentPresentation q)
      (W : StackCotangentTransitivityForComposite q γ hX hD hC R' G) (he : _)
      (m : representedSmoothCech X hX.isAlgebraicStack R'.source ⟶
        representedSmoothCech X hX.isAlgebraicStack R.source) (h : R'.base = R.base),
      let ε' := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) R'.source hX
      RelativeDmCotangentPresentation.mk (f := γ) G.base R'.base
        W.chartComparison.baseMap W.chartComparison.baseComm he = T ∧
      m ≫ presentationCechMap hX hD R = presentationCechMap hX hD R' ≫
        eqToHom (congrArg (representedSmoothCech D hD) h) ∧
      Nonempty (RingedToposMorphism.Iso (ε.comp (Ringed m)) (η.comp ε')) := by
  intro ε η
  obtain ⟨a,b,k,e,he⟩ := T
  change G.base = a at ha
  change R.base = b at hb
  subst a b
  let i : ofPresheafHom (yoneda.map (𝟙 R.base.U)) ≅ 𝟙 _ :=
    eqToIso (congrArg (fun s => ofPresheafHom s) (yoneda.map_id R.base.U)) ≪≫
      Pseudofunctor.ofPresheafMapId (yoneda.obj R.base.U)
  let j := Bicategory.whiskerRightIso i R.base.map ≪≫
    (Bicategory.leftUnitor (a := (schemeStack R.base.U).toSchPseudofunctor)
      (b := D.toSchPseudofunctor) R.base.map)
  obtain ⟨R',P,F,hb,hk,hf,hc,hj,_,_⟩ := relativeDmCotangentCommonRefinement_twoMaps G R
    (𝟙 X.toSchPseudofunctor) γ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (q.vcomp γ))
    R.base k (𝟙 R.base.U) e j (by infer_instance)
  obtain ⟨⟨w,_⟩,⟨_,_,cmp,_⟩⟩ := F.totalSquares hX hX hD hD
  have hh := (relativeCechSquareSourceMap_identityAtlas hD (stackIdentity_isRepresentable D)
    R.base R'.base hb F.baseMap (hf.trans (Category.comp_id _)) F.baseComm
      (hj.trans (heq_of_eq (Iso.trans_assoc _ _ _)))).1
  have hh' := eq_of_heq (hh.trans (eqToHom_heq_id_cod _ _
    (congrArg (representedSmoothCech D hD) hb)).symm)
  rw [hh'] at w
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
  exact ⟨R',W,he',smoothAtlasCechMap (𝟙 X.toSchPseudofunctor) hX.isAlgebraicStack
    hX.isAlgebraicStack R.source R'.source F.sourceMap F.sourceComm,hb,eq,w,⟨cmp⟩⟩
end HodgeAtoms.Stack
