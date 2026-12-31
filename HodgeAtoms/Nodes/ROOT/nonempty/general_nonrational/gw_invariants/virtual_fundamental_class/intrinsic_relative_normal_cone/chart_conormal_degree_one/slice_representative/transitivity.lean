module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.slice_representative.two_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.cochain_double_choose_eq

/-!
# Representatives of the conormal map of a transitivity comparison
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms.Stack

universe w w' w'' v v' v'' u u' u''

variable {A : Type u} {B : Type u'} {C : Type u''} [Category.{v} A] [Category.{v'} B] [Category.{w''} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} C]

/-- The inverse of the chosen comparison for two-term complexes is the inverse of the canonical one. -/
private theorem choose_inv_app (G : B ⥤ C) [G.Additive] (n : ℤ) (a : Arrow B) :
    ((cochainDoubleFunctor_mapComplex G n).choose.app a).inv = (cochainDoubleFunctorMapComplexIso G n).inv.app a := by
  have h : (cochainDoubleFunctor_mapComplex G n).choose.app a = (cochainDoubleFunctorMapComplexIso G n).app a :=
    Iso.ext (cochainDoubleFunctor_mapComplex_choose_eq G n a)
  rw [h]
  rfl

/-- Let the derived image under `G` of a map `μ` to the two-term complex of `d` be the conormal map of a
transitivity comparison. A representative on cochains of the cotangent map of the immersion followed by the
conormal truncation is `G` of the component in degree minus one of a map of complexes, which represents `μ`
followed by the projection to the two-term complex with zero target. -/
theorem isConormalTransitivityComparison.exists_map_to_double {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {G : B ⥤ C} [G.Additive] [G.Full] [G.Faithful] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [G.mapDerivedCategory.Faithful] {H : A ⥤ C} [H.Additive]
    {LH : DerivedCategory A ⥤ DerivedCategory C}
    {η : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    (c : LH ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory) (m : H ≅ F ⋙ G) {K : CochainComplex A ℤ}
    (hc : c.hom.app (DerivedCategory.Q.obj K) ≫ G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      η.app K ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K))
    {M N N' : B} {d : M ⟶ N} {d' : M ⟶ N'} (hN' : IsZero N') (s : Arrow.mk d ⟶ Arrow.mk d') (hs : s.left = 𝟙 M)
    {L : DerivedCategory A} (μ : F.mapDerivedCategory.obj L ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor B (-1)).obj (Arrow.mk d)))
    {LPpull LU LUP : DerivedCategory C} (etale : LH.obj L ≅ LU) {ambient : LPpull ⟶ LU} {immersion : LU ⟶ LUP}
    {smooth : LPpull ≅ (DerivedCategory.singleFunctor C 0).obj (G.obj N)}
    {closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor C 0).obj (G.obj M))⟦(1 : ℤ)⟧}
    (h : isConormalTransitivityComparison (G.map d) (c.symm.app L ≪≫ etale) ambient immersion smooth closed
      (G.mapDerivedCategory.map μ ≫ (G.mapDerivedCategoryFactors.app ((cochainDoubleFunctor B (-1)).obj (Arrow.mk d)) ≪≫
        DerivedCategory.Q.mapIso ((cochainDoubleFunctor_mapComplex G (-1)).choose.app (Arrow.mk d)).symm).hom))
    (δ : LH.obj L ⟶ LUP) (hδ : etale.hom ≫ immersion = δ)
    (ψ : DerivedCategory.Q.obj K ⟶ L) (γ : H.obj (K.X (-1)) ⟶ G.obj M)
    (hγ : RepresentsInDegree H LH η (-1) K (G.obj M) (LH.map ψ ≫ δ ≫ conormalTruncationMap closed) γ) :
    ∃ f : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ (cochainDoubleFunctor B (-1)).obj (Arrow.mk d'),
      F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map f =
        F.mapDerivedCategory.map ψ ≫ μ ≫ DerivedCategory.Q.map ((cochainDoubleFunctor B (-1)).map s) ∧
      m.hom.app (K.X (-1)) ≫ G.map (f.f (-1) ≫
        (doubleXIso₀ d' (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom) = γ := by
  obtain ⟨π, hπ, hp⟩ := h.comp_projection
  refine RepresentsInDegree.exists_map_to_double c m hc hN' s hs μ (δ ≫ conormalTruncationMap closed) π hπ ?_ ψ γ hγ
  have hp' := congrArg (fun k => c.hom.app L ≫ k ≫
    ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by simp)).hom.app (G.obj M)) hp
  subst hδ
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, choose_inv_app, Category.assoc,
    Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id] at hp'
  rw [conormalTruncationMap_def]
  simp only [Functor.map_comp, Category.assoc]
  exact hp'

end HodgeAtoms.Stack
