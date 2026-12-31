module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_representative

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

/-- The comparison with the exact slice pullback identifies the prescribed
representative with the negative map of a strict obstruction square. -/
theorem regularSpecialization_transportRepresentative {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {G : B ⥤ C} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {H : A ⥤ C} [H.Additive]
    {LH : DerivedCategory A ⥤ DerivedCategory C}
    {η : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    (c : LH ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory) (m : H ≅ F ⋙ G) {Y Y₀ : A} (r : Y ⟶ Y₀)
    (hc : let K := double r Stacks.ComplexShape.upIntRelNegOneZero;
    c.hom.app (DerivedCategory.Q.obj K) ≫ G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      η.app K ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K))
    {M N : B} {d : M ⟶ N}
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
    (ψ : DerivedCategory.Q.obj (double r Stacks.ComplexShape.upIntRelNegOneZero) ⟶ L)
    (h₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map (LH.map ψ)))
    (h₁ : Epi ((DerivedCategory.homologyFunctor C (-1)).map (LH.map ψ)))
    (γ : H.obj Y ⟶ G.obj M)
    (hγ : RepresentsInDegree H LH η (-1) (double r Stacks.ComplexShape.upIntRelNegOneZero)
      (G.obj M) (LH.map ψ ≫ δ ≫ conormalTruncationMap closed)
      (H.map (doubleXIso₀ r Stacks.ComplexShape.upIntRelNegOneZero).hom ≫ γ)) :
    ∃ (v : H.obj Y₀ ⟶ G.obj N) (w : γ ≫ G.map d = H.map r ≫ v),
      let f := doubleMap Stacks.ComplexShape.upIntRelNegOneZero (by decide) γ v w
      IsIso (homologyMap f 0) ∧ Epi (homologyMap f (-1)) := by
  let K := double r Stacks.ComplexShape.upIntRelNegOneZero
  have hi : IsIso (η.app K) := by
    have hcomp : IsIso (η.app K ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K)) := by
      dsimp only at hc
      unfold K
      rw [← hc]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (DerivedCategory.Q.map
      ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K))
  obtain ⟨v, w, _, h₀', h₁'⟩ := regularSpecialization_frameRepresentative
    (F := H) (D := LH) (α := η) r (G.map d) h (LH.map ψ ≫ c.hom.app L) hi
    (by rw [Functor.map_comp]; infer_instance) (by rw [Functor.map_comp]; infer_instance) γ
    (by
      simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_app_assoc]
      rw [← Category.assoc etale.hom, hδ]
      exact hγ)
  exact ⟨v, w, h₀', h₁'⟩

end HodgeAtoms.Stack
