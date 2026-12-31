module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prescribed_transitivity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.same_base

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false in
/-- Realize an arbitrary relative presentation on the intermediate stack
as the two base charts of a cotangent transitivity triangle. -/
theorem bigJFixed_chart_tower {X B S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (R : RelativeDmCotangentPresentation h) :
    ∃ (G : RelativeDmCotangentPresentation g) (F : RelativeDmCotangentPresentation (g.vcomp h))
      (T : StackCotangentTransitivityForComposite g h hX hB hS G F) (he : _),
      RelativeDmCotangentPresentation.mk (f := h) F.base G.base
        T.chartComparison.baseMap T.chartComparison.baseComm he = R := by
  obtain ⟨a,b,k,e,he⟩ := R
  obtain ⟨U,v,hv,hvs⟩ := hX.exists_etale_atlas
  have hF : ∃ F : RelativeDmCotangentPresentation (g.vcomp h), F.base = a :=
    ⟨RelativeDmCotangentPresentation.ofEtaleAtlas hS a v hv hvs,
     RelativeDmCotangentPresentation.ofEtaleAtlas_base hS a v hv hvs⟩
  have hG : ∃ G : RelativeDmCotangentPresentation g, G.base = b :=
    ⟨RelativeDmCotangentPresentation.ofEtaleAtlas hB b v hv hvs,
     RelativeDmCotangentPresentation.ofEtaleAtlas_base hB b v hv hvs⟩
  obtain ⟨F,ha⟩ := hF
  obtain ⟨G,hb⟩ := hG
  subst a b
  obtain ⟨G',P,hb,hk,hc⟩ := relativeDmCotangentCommonRefinement_fixedBase F G
    (𝟙 X.toSchPseudofunctor) h (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp h)) k e
  have hp : ∃ he', RelativeDmCotangentPresentation.mk (f := h) F.base G'.base
      P.baseMap P.baseComm he' = ⟨F.base,G.base,k,e,he⟩ := by
    suffices ∀ (d : SmoothAtlas B.toSchPseudofunctor) (hd : d = G.base)
        (l : d.U ⟶ F.base.U) (w : ofPresheafHom (yoneda.map l) ≫ F.base.map ≅ d.map ≫ h),
        l = eqToHom (congrArg SmoothAtlas.U hd) ≫ k → HEq w e →
        ∃ hw, RelativeDmCotangentPresentation.mk (f := h) F.base d l w hw =
          ⟨F.base,G.base,k,e,he⟩ from this G'.base hb _ _ hk hc
    rintro d rfl l w hl hw
    simp only [eqToHom_refl, Category.id_comp] at hl
    subst l
    cases eq_of_heq hw
    exact ⟨he, rfl⟩
  obtain ⟨he',eq⟩ := hp
  obtain ⟨T,hT⟩ := bigJFixed_prescribed_transitivity hX hB hS G' F P
    (bigJFixed_chart_lift (h := h) ⟨F.base,G'.base,P.baseMap,P.baseComm,he'⟩)
  subst P
  exact ⟨G',F,T,he',eq⟩

end HodgeAtoms
