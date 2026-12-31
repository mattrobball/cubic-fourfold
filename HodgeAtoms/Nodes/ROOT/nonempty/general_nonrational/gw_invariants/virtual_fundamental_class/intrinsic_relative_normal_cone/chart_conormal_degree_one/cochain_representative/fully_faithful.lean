module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

/-!
# Representatives in one degree are detected by a fully faithful functor
-/

public section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HodgeAtoms.Stack

universe w w' w'' v v' v'' u u' u''

variable {A : Type u} {B : Type u'} {C : Type u''} [Category.{v} A] [Category.{v'} B] [Category.{v''} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} C]
  {F : A ⥤ B} [F.Additive] {L : DerivedCategory A ⥤ DerivedCategory B}
  {α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
  {n : ℤ}

/-- Let `H` be the composite of `F` with a fully faithful functor `G` whose derived functor is faithful. A
representative for the composites of a derived map with the comparisons for `G` comes from a representative of
the derived map itself. -/
theorem RepresentsInDegree.exists_of_comp_functor {G : B ⥤ C} [G.Additive] [G.Full] [G.Faithful]
    {H : A ⥤ C} [H.Additive]
    {LG : DerivedCategory B ⥤ DerivedCategory C} [LG.Faithful] {LH : DerivedCategory A ⥤ DerivedCategory C}
    {β : DerivedCategory.Q ⋙ LG ⟶ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q} [IsIso β]
    {η : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    (c : LH ≅ L ⋙ LG) (m : H ≅ F ⋙ G) {K : CochainComplex A ℤ}
    (hc : c.hom.app (DerivedCategory.Q.obj K) ≫ LG.map (α.app K) ≫
        β.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      η.app K ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K)) {M : B}
    {χ : L.obj (DerivedCategory.Q.obj K) ⟶ (DerivedCategory.singleFunctor B n).obj M}
    {γ : H.obj (K.X n) ⟶ G.obj M}
    (h : RepresentsInDegree H LH η n K (G.obj M)
      (c.hom.app (DerivedCategory.Q.obj K) ≫ LG.map χ ≫ derivedSingleCochainComparison G LG β n M) γ) :
    ∃ δ : F.obj (K.X n) ⟶ M, RepresentsInDegree F L α n K M χ δ ∧ m.hom.app (K.X n) ≫ G.map δ = γ := by
  obtain ⟨Γ, hχ, hγ⟩ := (representsInDegree_iff H LH η n K _ _ _).1 h
  let s := (singleMapHomologicalComplex G (ComplexShape.up ℤ) n).app M
  let t : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    (NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).inv.app K
  have ht : (NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K ≫ t = 𝟙 _ :=
    (NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom_inv_id_app K
  obtain ⟨Δ, hΔ⟩ := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map_surjective (t ≫ Γ ≫ s.inv)
  let δ := Δ.f n ≫ (singleObjXSelf (ComplexShape.up ℤ) n M).hom
  let χ' := α.app K ≫ DerivedCategory.Q.map Δ ≫ (DerivedCategory.singleFunctorIsoCompQ B n).inv.app M
  have hδ : RepresentsInDegree F L α n K M χ' δ := (representsInDegree_iff F L α n K M _ _).2 ⟨Δ, rfl, rfl⟩
  have hmid : (NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map Δ ≫ s.hom = Γ := by
    rw [hΔ, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, reassoc_of% ht]
  have hval : m.hom.app (K.X n) ≫ G.map δ = γ := by
    rw [hγ, ← hmid]
    simp [δ, s]
  have hχ' : χ' = χ := by
    apply LG.map_injective
    have hmono : Mono (derivedSingleCochainComparison G LG β n M) := by
      rw [derivedSingleCochainComparison_eq_public]
      infer_instance
    rw [← cancel_mono (derivedSingleCochainComparison G LG β n M), ← cancel_epi (c.hom.app (DerivedCategory.Q.obj K))]
    refine Eq.trans ?_ hχ.symm
    have hn := β.naturality Δ
    dsimp only [Functor.comp_map] at hn
    have hi : LG.map ((DerivedCategory.singleFunctorIsoCompQ B n).inv.app M) ≫
        LG.map ((DerivedCategory.singleFunctorIsoCompQ B n).hom.app M) = 𝟙 _ := by
      rw [← LG.map_comp, Iso.inv_hom_id_app, LG.map_id]
    rw [derivedSingleCochainComparison]
    simp only [χ', Functor.map_comp, Category.assoc]
    rw [reassoc_of% hi, reassoc_of% hn, reassoc_of% hc, ← hmid]
    simp [s]
  exact ⟨δ, hχ' ▸ hδ, hval⟩

end HodgeAtoms.Stack
