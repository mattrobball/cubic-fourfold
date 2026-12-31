module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.NormalChartTransitivityData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.TriangleMorphismHomology
import StacksFrontier.AlgebraicGeometry.Duality.KoszulHighDegreeOrthogonality

public section

open CategoryTheory CategoryTheory.Pretriangulated
open DerivedCategory (homologyFunctor)
open Stacks.DerivedTruncation

namespace HodgeAtoms.Stack

universe w

variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory.{w} E]

/-- Complete a lift of the inclusion into a distinguished triangle. Its third
comparison is a truncation, since the first comparison is the identity and the
middle comparison is invertible in the indicated homological range. -/
theorem exists_triangle_of_truncated_lift {A B C L : DerivedCategory.{w} E}
    {ι : A ⟶ B} {π : B ⟶ C} {δ : C ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ι π δ ∈ distTriang _) (n : ℤ) (hg : C.IsGE n)
    (μ : L ⟶ B) (hμ : ∀ i : ℤ, n ≤ i → IsIso ((homologyFunctor E i).map μ))
    (u : A ⟶ L) (hu : u ≫ μ = ι) :
    ∃ (Z : DerivedCategory.{w} E) (v : L ⟶ Z)
      (e : (DerivedCategory.TStructure.t.truncGE n).obj Z ≅ C),
      Triangle.mk u v ((DerivedCategory.TStructure.t.truncGEπ n).app Z ≫ e.hom ≫ δ) ∈
        distTriang _ ∧
      v ≫ (DerivedCategory.TStructure.t.truncGEπ n).app Z ≫ e.hom = μ ≫ π := by
  obtain ⟨Z, v, w', hd⟩ := distinguished_cocone_triangle u
  have sq : u ≫ μ = 𝟙 A ≫ ι := by rw [hu, Category.id_comp]
  obtain ⟨r, hr, hw⟩ := complete_distinguished_triangle_morphism _ _ hd hT (𝟙 A) μ sq
  change Z ⟶ C at r
  let φ : Triangle.mk u v w' ⟶ Triangle.mk ι π δ := ⟨𝟙 A, μ, r, sq, hr, hw⟩
  have htr : IsIso ((DerivedCategory.TStructure.t.truncGE n).map r) := by
    apply (isIso_truncGE_map_iff_forall_isIso_homologyMap _ _).2
    intro i hi
    have := hμ (i + 1) (by omega)
    exact Stacks.DerivedCategory.isIso_homologyFunctor_map_hom₃ hd hT φ i
      (show Epi ((homologyFunctor E i).map (𝟙 A)) by infer_instance) (hμ i hi)
      (show IsIso ((homologyFunctor E (i + 1)).map (𝟙 A)) by infer_instance)
      (show Mono ((homologyFunctor E (i + 1)).map μ) by infer_instance)
  have hp := (DerivedCategory.TStructure.t.isGE_iff_isIso_truncGEπ_app n C).mp hg
  let e := asIso ((DerivedCategory.TStructure.t.truncGE n).map r) ≪≫
    (asIso ((DerivedCategory.TStructure.t.truncGEπ n).app C)).symm
  have he : (DerivedCategory.TStructure.t.truncGEπ n).app Z ≫ e.hom = r := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom]
    rw [← Category.assoc, ← (DerivedCategory.TStructure.t.truncGEπ n).naturality r]
    simp
  change w' ≫ (𝟙 A)⟦(1 : ℤ)⟧' = r ≫ δ at hw
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hw
  refine ⟨Z, v, e, ?_, ?_⟩
  · rw [← Category.assoc, he, ← hw]
    exact hd
  · rw [he]
    exact hr

/-- Reconstruct chart data for a specified comparison from its high homology maps
and lifts of the canonical inclusion in degree zero. -/
theorem NormalChartTransitivityData.exists_of_lift {M G : E} (d : M ⟶ G)
    {L : DerivedCategory.{w} E}
    (μ : L ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)))
    (hμ : ∀ i : ℤ, -1 ≤ i → IsIso ((homologyFunctor E i).map μ))
    (lift : ∀ ι : (CochainComplex.singleFunctor E 0).obj G ⟶
        (cochainDoubleFunctor E (-1)).obj (Arrow.mk d),
      ι.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
        (HomologicalComplex.doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
          (by decide)).inv →
      ∃ u : (DerivedCategory.singleFunctor E 0).obj G ⟶ L,
        u ≫ μ = (DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G ≫ DerivedCategory.Q.map ι) :
    ∃ chart : NormalChartTransitivityData d L, chart.conormalMap = μ := by
  obtain ⟨ι, π, ht⟩ := exists_isTwoTermConormalTriangleWith (E := E) d
  obtain ⟨j, hj, hι⟩ := ht.2.1
  obtain ⟨u, hu⟩ := lift j hj
  have hu' : u ≫ μ = ι := by
    rw [hu]
    simpa only [Triangle.mk_mor₁, Triangle.mk_obj₂, Iso.refl_hom, Iso.refl_inv,
      Category.id_comp, Category.comp_id] using hι.symm
  have hg := DerivedCategory.TStructure.t.isGE_shift
    ((DerivedCategory.singleFunctor E 0).obj M) 0 1 (-1) (by decide)
  obtain ⟨Z, v, e, hd, hv⟩ := exists_triangle_of_truncated_lift ht.1 (-1) hg μ hμ u hu'
  refine ⟨⟨_, L, Z, Iso.refl L, u, v, Iso.refl _, e, μ, ?_⟩, rfl⟩
  refine ⟨Triangle.mk ι π (((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧'),
    ?_, rfl, rfl, rfl, ht, ?_, ?_⟩
  · simp only [Iso.refl_inv, CategoryTheory.Functor.map_id, Category.comp_id]
    exact hd
  · simp only [Iso.refl_hom, Iso.refl_inv, eqToHom_refl, Category.id_comp,
      Category.comp_id, Triangle.mk_mor₁, Triangle.mk_obj₂]
    exact hu'
  · simp only [Iso.refl_inv, eqToHom_refl, Category.id_comp, Category.comp_id,
      Triangle.mk_mor₂, Triangle.mk_obj₃]
    exact hv

end HodgeAtoms.Stack
