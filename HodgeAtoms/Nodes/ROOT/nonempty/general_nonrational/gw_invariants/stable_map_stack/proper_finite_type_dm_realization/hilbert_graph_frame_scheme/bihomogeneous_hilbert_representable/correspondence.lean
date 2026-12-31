module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.graph
import TauCeti.CategoryTheory.Comma.Over

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

variable {V Wv : Scheme.{u}} (wv : Wv ⟶ V) {n : ℕ} (i : Wv ⟶ projectiveSpaceOver n V)

/-- Pulling an ideal sheaf back along the graph embedding and pushing it forward again
recovers any ideal sheaf containing the ideal of `W`. -/
theorem map_comap_graphEmbedding [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv) {T : Scheme.{u}} (t : T ⟶ V)
    (J : (projectiveSpaceOver n T).IdealSheafData)
    (hJ : i.ker.comap (projectiveSpaceOverMap n t) ≤ J) :
    (J.comap (graphEmbedding wv i hi t)).map (graphEmbedding wv i hi t) = J := by
  have := isClosedImmersion_graphEmbedding wv i hi t
  rw [AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_isClosedImmersion,
    ker_graphEmbedding wv i hi t, sup_eq_left.mpr hJ]

/-- The image of the ideal of a family contains the ideal of `W` pulled back to `ℙⁿ_T`. -/
theorem le_map_graphEmbedding [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv) {T : Scheme.{u}} (t : T ⟶ V)
    (I : (pullback t wv).IdealSheafData) :
    i.ker.comap (projectiveSpaceOverMap n t) ≤ I.map (graphEmbedding wv i hi t) := by
  rw [← ker_graphEmbedding wv i hi t, ← I.ker_subschemeι,
    ← AlgebraicGeometry.Scheme.Hom.ker_comp]
  exact AlgebraicGeometry.Scheme.Hom.le_ker_comp I.subschemeι (graphEmbedding wv i hi t)

/-- Pulling an ideal sheaf back along `W_T ↪ W ×_V T` then `T' ⟶ T` agrees with pulling back
along the base-changed graph embedding. -/
theorem comap_graphEmbedding_pullback_map
    (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv)
    {T' T : Over V} (a : T' ⟶ T) (J : (projectiveSpaceOver n T.left).IdealSheafData) :
    (J.comap (graphEmbedding wv i hi T.hom)).comap
        (pullback.lift (pullback.fst T'.hom wv ≫ a.left) (pullback.snd T'.hom wv)
          (by
            rw [Category.assoc, Over.w a, pullback.condition])) =
      (J.comap (projectiveSpaceOverMap n a.left)).comap (graphEmbedding wv i hi T'.hom) := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    graphEmbedding_comp wv i hi a.left T.hom T'.hom (Over.w a) _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]

/-- The subscheme cut out by `I.map γ` is isomorphic to the subscheme cut out by `I`. -/
theorem exists_iso_subscheme_map_graphEmbedding [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv) {T : Scheme.{u}} (t : T ⟶ V)
    (I : (pullback t wv).IdealSheafData) :
    ∃ θ : I.subscheme ≅ (I.map (graphEmbedding wv i hi t)).subscheme,
      θ.hom ≫ (I.map (graphEmbedding wv i hi t)).subschemeι =
        I.subschemeι ≫ graphEmbedding wv i hi t ∧
      θ.hom ≫ (I.map (graphEmbedding wv i hi t)).subschemeι ≫ (projectiveSpaceOver n T ↘ T) =
        I.subschemeι ≫ pullback.fst t wv := by
  have := isClosedImmersion_graphEmbedding wv i hi t
  obtain ⟨θ, hθ⟩ := exists_iso_subscheme_of_ker_eq (I.subschemeι ≫ graphEmbedding wv i hi t)
    (I.map (graphEmbedding wv i hi t))
    (by rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι])
  refine ⟨θ, hθ, ?_⟩
  rw [← Category.assoc, hθ, Category.assoc, graphEmbedding_structure]

/-- Flatness, local finite presentation and properness transport across `I ↦ I.map γ`. -/
theorem props_map_graphEmbedding_iff [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv) {T : Scheme.{u}} (t : T ⟶ V)
    (I : (pullback t wv).IdealSheafData) :
    (Flat (I.subschemeι ≫ pullback.fst t wv) ↔
        Flat ((I.map (graphEmbedding wv i hi t)).subschemeι ≫ (projectiveSpaceOver n T ↘ T))) ∧
      (LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst t wv) ↔
        LocallyOfFinitePresentation ((I.map (graphEmbedding wv i hi t)).subschemeι ≫
          (projectiveSpaceOver n T ↘ T))) ∧
      (IsProper (I.subschemeι ≫ pullback.fst t wv) ↔
        IsProper ((I.map (graphEmbedding wv i hi t)).subschemeι ≫
          (projectiveSpaceOver n T ↘ T))) := by
  obtain ⟨θ, -, hstr⟩ := exists_iso_subscheme_map_graphEmbedding wv i hi t I
  rw [← hstr]
  exact ⟨CategoryTheory.MorphismProperty.cancel_left_of_respectsIso @Flat θ.hom _,
    CategoryTheory.MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation
      θ.hom _,
    CategoryTheory.MorphismProperty.cancel_left_of_respectsIso @IsProper θ.hom _⟩

end HodgeAtoms.BihomogeneousHilbert
