module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

/-!
# A representative on a chart comes from a map to a two-term complex on the slice
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms.Stack

universe w w' w'' v v' v'' u u' u''

/-- A map followed by the inverse of an isomorphism and by the isomorphism is the map. -/
private theorem comp_inv_comp_hom {C : Type u} [Category.{v} C] {X Y Z : C} (a : X ⟶ Y) (e : Z ≅ Y) :
    (a ≫ e.inv) ≫ e.hom = a := by
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Two inverse pairs under a functor cancel. -/
private theorem map_inverse_pairs {B : Type u} {C : Type u'} [Category.{v} B] [Category.{v'} C] (G : B ⥤ C)
    {X Y Z : B} {P Q : C} (a : P ⟶ G.obj Y) (e : X ≅ Y) (t : Z ≅ Y) (b : G.obj Y ⟶ Q) :
    (a ≫ G.map e.inv) ≫ G.map (e.hom ≫ t.inv) ≫ G.map t.hom ≫ b = a ≫ b := by
  rw [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp

/-- An inverse pair in the middle of a composite may be replaced by the identity. -/
private theorem middle_pair_eq {B : Type u} [Category.{v} B] {X Y Z W : B} (a : X ⟶ Y) (e : Z ≅ Y) (b : Y ⟶ W) :
    (a ≫ e.inv) ≫ e.hom ≫ b = a ≫ 𝟙 Y ≫ b := by
  simp

/-- A functor applied to a triple composite whose last two maps are known. -/
private theorem comp_map_triple {B : Type u} {C : Type u'} [Category.{v} B] [Category.{v'} C] (G : B ⥤ C)
    {X Y Z W : B} {P : C} (m : P ⟶ G.obj X) (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) (e : Y ⟶ W) (he : b ≫ c = e) :
    m ≫ G.map ((a ≫ b) ≫ c) = m ≫ G.map (a ≫ e) := by
  rw [Category.assoc, he]

section Double

variable {B : Type u'} [Category.{v'} B] [Abelian B]

/-- The projection of the two-term complex of an arrow to its source. -/
private theorem exists_double_projection (n : ℤ) {M G : B} (d : M ⟶ G) :
    ∃ ϖ : (cochainDoubleFunctor B n).obj (Arrow.mk d) ⟶ (CochainComplex.singleFunctor B n).obj M,
      ϖ.f n = (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).hom ≫
        (singleObjXSelf (ComplexShape.up ℤ) n M).inv := by
  have h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  refine ⟨mkHomToSingle (K := double d h) (doubleXIso₀ d h).hom (fun i _ => ?_), ?_⟩
  · rw [double_d_eq_zero₁ d h i n (by omega), zero_comp]
  · exact mkHomToSingle_f (K := double d h) _ _

/-- When the target of an arrow is zero, the map of two-term complexes given by a map of arrows which is the
identity on the sources factors through the projection to the source. -/
private theorem exists_single_to_double (n : ℤ) {M G G' : B} (d : M ⟶ G) (d' : M ⟶ G') (hG' : IsZero G')
    (s : Arrow.mk d ⟶ Arrow.mk d') (hs : s.left = 𝟙 M)
    (ϖ : (cochainDoubleFunctor B n).obj (Arrow.mk d) ⟶ (CochainComplex.singleFunctor B n).obj M)
    (hϖ : ϖ.f n = (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).hom ≫
      (singleObjXSelf (ComplexShape.up ℤ) n M).inv) :
    ∃ ι : (CochainComplex.singleFunctor B n).obj M ⟶ (cochainDoubleFunctor B n).obj (Arrow.mk d'),
      ϖ ≫ ι = (cochainDoubleFunctor B n).map s ∧
        ι.f n ≫ (doubleXIso₀ d' (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).hom =
          (singleObjXSelf (ComplexShape.up ℤ) n M).hom := by
  have h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  have hz : IsZero ((double d' h).X (n + 1)) := hG'.of_iso (doubleXIso₁ d' h (by omega))
  let ι : (CochainComplex.singleFunctor B n).obj M ⟶ double d' h :=
    mkHomFromSingle (K := double d' h) (doubleXIso₀ d' h).inv (fun k hk => by
      obtain rfl : n + 1 = k := hk
      exact hz.eq_of_tgt _ _)
  have hι : ι.f n = (singleObjXSelf (ComplexShape.up ℤ) n M).hom ≫ (doubleXIso₀ d' h).inv :=
    mkHomFromSingle_f (K := double d' h) _ _
  refine ⟨ι, ?_, ?_⟩
  · refine from_double_hom_ext (hi₀₁ := h) ?_ (hz.eq_of_tgt _ _)
    refine (comp_f ϖ ι n).trans ((congrArg₂ (fun a b => a ≫ b) hϖ hι).trans ?_)
    rw [cochainDoubleFunctor_map_f0, hs]
    exact middle_pair_eq _ _ _
  · exact (congrArg (fun k => k ≫ (doubleXIso₀ d' h).hom) hι).trans (comp_inv_comp_hom _ _)

end Double

variable {A : Type u} {B : Type u'} {C : Type u''} [Category.{v} A] [Category.{v'} B] [Category.{v''} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} C]

/-- The comparison for a functor `G` on the projection of a two-term complex. -/
private theorem double_projection_comparison (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (n : ℤ) {M N : B} (d : M ⟶ N)
    (ϖ : (cochainDoubleFunctor B n).obj (Arrow.mk d) ⟶ (CochainComplex.singleFunctor B n).obj M)
    (hϖ : ϖ.f n = (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).hom ≫
      (singleObjXSelf (ComplexShape.up ℤ) n M).inv)
    (ϖ' : (cochainDoubleFunctor C n).obj (Arrow.mk (G.map d)) ⟶ (CochainComplex.singleFunctor C n).obj (G.obj M))
    (hϖ' : ϖ'.f n = (doubleXIso₀ (G.map d) (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).hom ≫
      (singleObjXSelf (ComplexShape.up ℤ) n (G.obj M)).inv) :
    G.mapDerivedCategory.map (DerivedCategory.Q.map ϖ ≫ (DerivedCategory.singleFunctorIsoCompQ B n).inv.app M) ≫
        derivedSingleCochainComparison G G.mapDerivedCategory G.mapDerivedCategoryFactors.hom n M =
      G.mapDerivedCategoryFactors.hom.app ((cochainDoubleFunctor B n).obj (Arrow.mk d)) ≫
        DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso G n).inv.app (Arrow.mk d) ≫ ϖ') ≫
          (DerivedCategory.singleFunctorIsoCompQ C n).inv.app (G.obj M) := by
  have h₁ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).map ϖ ≫
      (singleMapHomologicalComplex G (ComplexShape.up ℤ) n).hom.app M =
        (cochainDoubleFunctorMapComplexIso G n).inv.app (Arrow.mk d) ≫ ϖ' := by
    rw [← cancel_epi ((cochainDoubleFunctorMapComplexIso G n).hom.app (Arrow.mk d)), Iso.hom_inv_id_app_assoc]
    refine to_single_hom_ext ?_
    have hm := (cochainDoubleFunctorMapComplexIso_spec G n (Arrow.mk d)).1
    rw [comp_f, comp_f, singleMapHomologicalComplex_hom_app_self, hϖ', hm]
    dsimp only [Functor.mapHomologicalComplex_map_f]
    rw [hϖ]
    exact map_inverse_pairs G _ _ _ _
  have h₂ := G.mapDerivedCategoryFactors.hom.naturality ϖ
  dsimp only [Functor.comp_map] at h₂
  have hi : G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ B n).inv.app M) ≫
      G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ B n).hom.app M) = 𝟙 _ := by
    rw [← G.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, G.mapDerivedCategory.map_id]
  rw [derivedSingleCochainComparison, ← h₁]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hi, reassoc_of% h₂]

/-- Let a derived map to the two-term complex of `d : M ⟶ N` on the slice become, on the chart and after
projection to `M`, the map `χ`. A representative of `χ` on the chart is the component in degree `n` of a map of
complexes on the slice, which represents the given map followed by the projection to the two-term complex of
`M` with zero target. -/
theorem RepresentsInDegree.exists_map_to_double {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {G : B ⥤ C} [G.Additive] [G.Full] [G.Faithful] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [G.mapDerivedCategory.Faithful] {H : A ⥤ C} [H.Additive]
    {LH : DerivedCategory A ⥤ DerivedCategory C}
    {η : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    (c : LH ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory) (m : H ≅ F ⋙ G) {K : CochainComplex A ℤ}
    (hc : c.hom.app (DerivedCategory.Q.obj K) ≫ G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      η.app K ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K)) {n : ℤ}
    {M N N' : B} {d : M ⟶ N} {d' : M ⟶ N'} (hN' : IsZero N') (s : Arrow.mk d ⟶ Arrow.mk d') (hs : s.left = 𝟙 M)
    {L : DerivedCategory A} (μ : F.mapDerivedCategory.obj L ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor B n).obj (Arrow.mk d)))
    (χ : LH.obj L ⟶ (DerivedCategory.singleFunctor C n).obj (G.obj M))
    (ϖ' : (cochainDoubleFunctor C n).obj (Arrow.mk (G.map d)) ⟶ (CochainComplex.singleFunctor C n).obj (G.obj M))
    (hϖ' : ϖ'.f n = (doubleXIso₀ (G.map d) (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).hom ≫
      (singleObjXSelf (ComplexShape.up ℤ) n (G.obj M)).inv)
    (hχ : c.hom.app L ≫ G.mapDerivedCategory.map μ ≫
        G.mapDerivedCategoryFactors.hom.app ((cochainDoubleFunctor B n).obj (Arrow.mk d)) ≫
          DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso G n).inv.app (Arrow.mk d) ≫ ϖ') ≫
            (DerivedCategory.singleFunctorIsoCompQ C n).inv.app (G.obj M) = χ)
    (ψ : DerivedCategory.Q.obj K ⟶ L) (γ : H.obj (K.X n) ⟶ G.obj M)
    (h : RepresentsInDegree H LH η n K (G.obj M) (LH.map ψ ≫ χ) γ) :
    ∃ f : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ (cochainDoubleFunctor B n).obj (Arrow.mk d'),
      F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map f =
        F.mapDerivedCategory.map ψ ≫ μ ≫ DerivedCategory.Q.map ((cochainDoubleFunctor B n).map s) ∧
      m.hom.app (K.X n) ≫ G.map (f.f n ≫
        (doubleXIso₀ d' (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).hom) = γ := by
  obtain ⟨ϖ, hϖ⟩ := exists_double_projection n d
  obtain ⟨ι, hι, hι'⟩ := exists_single_to_double n d d' hN' s hs ϖ hϖ
  have hp := double_projection_comparison G n d ϖ hϖ ϖ' hϖ'
  let χ₀ := F.mapDerivedCategory.map ψ ≫ μ ≫ DerivedCategory.Q.map ϖ ≫
    (DerivedCategory.singleFunctorIsoCompQ B n).inv.app M
  have hχ₀ : LH.map ψ ≫ χ = c.hom.app (DerivedCategory.Q.obj K) ≫ G.mapDerivedCategory.map χ₀ ≫
      derivedSingleCochainComparison G G.mapDerivedCategory G.mapDerivedCategoryFactors.hom n M := by
    have hn := c.hom.naturality ψ
    dsimp only [Functor.comp_map] at hn
    rw [← hχ, ← hp, reassoc_of% hn]
    simp only [χ₀, Functor.map_comp, Category.assoc]
  rw [hχ₀] at h
  obtain ⟨δ, hδ, hδγ⟩ := RepresentsInDegree.exists_of_comp_functor c m hc h
  obtain ⟨Δ, hΔ, hδΔ⟩ := (representsInDegree_iff _ _ _ _ _ _ _ _).1 hδ
  refine ⟨Δ ≫ ι, ?_, ?_⟩
  · have h₃ : F.mapDerivedCategory.map ψ ≫ μ ≫ DerivedCategory.Q.map ϖ =
        F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map Δ := by
      rw [← cancel_mono ((DerivedCategory.singleFunctorIsoCompQ B n).inv.app M)]
      simpa only [Category.assoc] using hΔ
    rw [← hι, Functor.map_comp, Functor.map_comp, ← Category.assoc, ← h₃]
    simp only [Category.assoc]
  · refine (comp_map_triple G _ (Δ.f n) (ι.f n) _ _ hι').trans ?_
    exact (congrArg (fun k => m.hom.app (K.X n) ≫ G.map k) hδΔ.symm).trans hδγ

end HodgeAtoms.Stack
