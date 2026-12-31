module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.transitivity_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- The comparison on the scheme identifies the projected conormal arrow
with truncation, and its chain projection is normalized in degree minus one. -/
theorem markedSchemeProjection {C E : Type*} [Category* C] [Category.{w} E]
    [Abelian C] [Abelian E] [HasDerivedCategory.{w} E]
    (F : C ⥤ E) [F.PreservesZeroMorphisms] {M G : C} (d : M ⟶ G)
    {LU LPpull LUtoSource LUP : DerivedCategory.{w} E}
    {etaleIso : LU ≅ LUtoSource} {ambientMap : LPpull ⟶ LUtoSource}
    {immersionMap : LUtoSource ⟶ LUP}
    {smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj (F.obj G)}
    {closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor E 0).obj (F.obj M))⟦(1 : ℤ)⟧}
    (μ : LU ⟶ DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)))) :
    let e := (cochainDoubleFunctor_mapComplex F (-1)).choose.app (Arrow.mk d)
    isConormalTransitivityComparison (F.map d) etaleIso ambientMap immersionMap
      smoothIso closed (μ ≫ DerivedCategory.Q.map e.inv) →
    ∃ π : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)) ⟶
        (CochainComplex.singleFunctor E (-1)).obj (F.obj M),
      π.f (-1) = F.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom ≫
          (singleObjXSelf (ComplexShape.up ℤ) (-1) (F.obj M)).inv ∧
      μ ≫ DerivedCategory.Q.map π ≫ (DerivedCategory.singleFunctorIsoCompQ E (-1)).inv.app (F.obj M) =
        etaleIso.hom ≫ immersionMap ≫ conormalTruncationMap closed := by
  intro e h
  obtain ⟨π,hπ,hc⟩ := h.comp_projection
  refine ⟨e.inv ≫ π, ?_, ?_⟩
  · let i := (eval E (ComplexShape.up ℤ) (-1)).mapIso e
    apply (cancel_epi i.hom).mp
    change e.hom.f (-1) ≫ e.inv.f (-1) ≫ π.f (-1) = e.hom.f (-1) ≫ _
    have hi : e.hom.f (-1) ≫ e.inv.f (-1) = 𝟙 _ := i.hom_inv_id
    have he : e.hom.f (-1) =
        (doubleXIso₀ (F.map d) (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom ≫
          F.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).inv :=
      ((cochainDoubleFunctor_mapComplex F (-1)).choose_spec (Arrow.mk d)).1
    rw [← Category.assoc, hi, Category.id_comp, hπ, he, Category.assoc,
      ← Category.assoc (F.map _) (F.map _), ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
  · let j := ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).app (F.obj M)
    have hh := congrArg (fun k => k ≫ j.hom) hc
    rw [conormalTruncationMap_def]
    simp only [Category.assoc, Iso.app_hom, j, Iso.inv_hom_id_app, Category.comp_id,
      CategoryTheory.Functor.map_comp] at hh ⊢
    exact hh

end HodgeAtoms.Stack
