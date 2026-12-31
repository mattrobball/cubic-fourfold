module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

/-!
# Laws for representatives in one degree
-/

public section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HodgeAtoms.Stack

universe w w' w'' v v' v'' u u' u''

variable {A : Type u} {B : Type u'} {C : Type u''} [Category.{v} A] [Category.{v'} B] [Category.{v''} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} C]
  (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
  (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (n : ℤ)

/-- A map represents a derived map in degree `n` when it is the component of a map of complexes
representing it. -/
theorem representsInDegree_iff (K : CochainComplex A ℤ) (M : B)
    (χ : L.obj (DerivedCategory.Q.obj K) ⟶ (DerivedCategory.singleFunctor B n).obj M)
    (γ : F.obj (K.X n) ⟶ M) :
    RepresentsInDegree F L α n K M χ γ ↔
      ∃ Γ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ (CochainComplex.singleFunctor B n).obj M,
        χ = α.app K ≫ DerivedCategory.Q.map Γ ≫ (DerivedCategory.singleFunctorIsoCompQ B n).inv.app M ∧
          γ = Γ.f n ≫ (singleObjXSelf (ComplexShape.up ℤ) n M).hom :=
  Iff.rfl

variable {F L α n}

/-- Composition with a map of the targets. -/
theorem RepresentsInDegree.comp_map {K : CochainComplex A ℤ} {M M' : B}
    {χ : L.obj (DerivedCategory.Q.obj K) ⟶ (DerivedCategory.singleFunctor B n).obj M}
    {γ : F.obj (K.X n) ⟶ M} (h : RepresentsInDegree F L α n K M χ γ) (m : M ⟶ M') :
    RepresentsInDegree F L α n K M' (χ ≫ (DerivedCategory.singleFunctor B n).map m) (γ ≫ m) := by
  obtain ⟨Γ, rfl, rfl⟩ := h
  refine ⟨Γ ≫ (CochainComplex.singleFunctor B n).map m, ?_, ?_⟩
  · have hn := (DerivedCategory.singleFunctorIsoCompQ B n).inv.naturality m
    dsimp only [Functor.comp_map] at hn
    simp only [Functor.map_comp, Category.assoc]
    rw [hn]
  · have hs : ((CochainComplex.singleFunctor B n).map m).f n =
        (singleObjXSelf (ComplexShape.up ℤ) n M).hom ≫ m ≫ (singleObjXSelf (ComplexShape.up ℤ) n M').inv :=
      single_map_f_self (ComplexShape.up ℤ) n m
    rw [comp_f, hs]
    simp

/-- Composition with a map of complexes at the source. -/
theorem RepresentsInDegree.map_comp {K K' : CochainComplex A ℤ} {M : B}
    {χ : L.obj (DerivedCategory.Q.obj K') ⟶ (DerivedCategory.singleFunctor B n).obj M}
    {γ : F.obj (K'.X n) ⟶ M} (h : RepresentsInDegree F L α n K' M χ γ) (κ : K ⟶ K') :
    RepresentsInDegree F L α n K M (L.map (DerivedCategory.Q.map κ) ≫ χ) (F.map (κ.f n) ≫ γ) := by
  obtain ⟨Γ, rfl, rfl⟩ := h
  refine ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).map κ ≫ Γ, ?_, ?_⟩
  · have hn := α.naturality κ
    dsimp only [Functor.comp_map] at hn
    rw [reassoc_of% hn, Functor.map_comp, Category.assoc]
  · rw [comp_f, Category.assoc]
    rfl

/-- A representative composed with an isomorphism of complexes at the source. -/
theorem RepresentsInDegree.of_iso_source {K K' : CochainComplex A ℤ} {M : B} (κ : K ≅ K')
    {χ : L.obj (DerivedCategory.Q.obj K') ⟶ (DerivedCategory.singleFunctor B n).obj M}
    {γ : F.obj (K.X n) ⟶ M}
    (h : RepresentsInDegree F L α n K M (L.map (DerivedCategory.Q.map κ.hom) ≫ χ) γ) :
    RepresentsInDegree F L α n K' M χ (F.map (κ.inv.f n) ≫ γ) := by
  have h' := h.map_comp κ.inv
  rwa [← Category.assoc, ← L.map_comp, ← DerivedCategory.Q.map_comp, κ.inv_hom_id,
    DerivedCategory.Q.map_id, L.map_id, Category.id_comp] at h'

/-- Composition with a second functor. The derived functors are compared by `c`, the functors by `m`. -/
theorem RepresentsInDegree.comp_functor {G : B ⥤ C} [G.Additive] {H : A ⥤ C} [H.Additive]
    {LG : DerivedCategory B ⥤ DerivedCategory C} {LH : DerivedCategory A ⥤ DerivedCategory C}
    {β : DerivedCategory.Q ⋙ LG ⟶ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {η : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    (c : LH ⟶ L ⋙ LG) (m : H ≅ F ⋙ G) {K : CochainComplex A ℤ}
    (hc : c.app (DerivedCategory.Q.obj K) ≫ LG.map (α.app K) ≫
        β.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      η.app K ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K)) {M : B}
    {χ : L.obj (DerivedCategory.Q.obj K) ⟶ (DerivedCategory.singleFunctor B n).obj M}
    {γ : F.obj (K.X n) ⟶ M} (h : RepresentsInDegree F L α n K M χ γ) :
    RepresentsInDegree H LH η n K (G.obj M)
      (c.app (DerivedCategory.Q.obj K) ≫ LG.map χ ≫ derivedSingleCochainComparison G LG β n M)
      (m.hom.app (K.X n) ≫ G.map γ) := by
  obtain ⟨Γ, rfl, rfl⟩ := h
  let s := (singleMapHomologicalComplex G (ComplexShape.up ℤ) n).hom.app M
  refine ⟨(NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K ≫
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).map Γ ≫ s, ?_, ?_⟩
  · have hn := β.naturality Γ
    dsimp only [Functor.comp_map] at hn
    have hi : LG.map ((DerivedCategory.singleFunctorIsoCompQ B n).inv.app M) ≫
        LG.map ((DerivedCategory.singleFunctorIsoCompQ B n).hom.app M) = 𝟙 _ := by
      rw [← LG.map_comp, Iso.inv_hom_id_app, LG.map_id]
    rw [derivedSingleCochainComparison]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% hi, reassoc_of% hn, reassoc_of% hc]
  · simp [s]

end HodgeAtoms.Stack
