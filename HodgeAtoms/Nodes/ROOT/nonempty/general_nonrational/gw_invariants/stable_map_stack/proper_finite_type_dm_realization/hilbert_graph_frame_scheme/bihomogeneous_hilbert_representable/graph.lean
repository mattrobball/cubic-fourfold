module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SchemeRepresentation
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Stacks.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- Along a closed immersion, pushing a sheaf of ideals forward and pulling it back again gives
it back. -/
theorem comap_map_of_isClosedImmersion {X Y : Scheme.{u}} (I : X.IdealSheafData) (j : X ⟶ Y)
    [IsClosedImmersion j] : (I.map j).comap j = I := by
  have h₁ : IsPullback I.subschemeι (𝟙 _) (𝟙 X) I.subschemeι :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  have h₂ : IsPullback I.subschemeι (𝟙 _) j (I.subschemeι ≫ j) := by
    have := h₁.paste_horiz (IsKernelPair.id_of_mono j)
    simpa only [Category.comp_id] using this
  have h₃ := Scheme.IdealSheafData.ker_eq_comap_of_isPullback (I.subschemeι ≫ j) h₂
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι] at h₃
  exact h₃.symm

/-- A closed immersion with kernel `J` identifies its source with the closed subscheme of
`J`. -/
theorem exists_iso_subscheme_of_ker_eq {Z X : Scheme.{u}} (f : Z ⟶ X) [IsClosedImmersion f]
    (J : X.IdealSheafData) (h : f.ker = J) :
    ∃ θ : Z ≅ J.subscheme, θ.hom ≫ J.subschemeι = f := by
  subst h
  exact ⟨asIso f.toImage, f.toImage_imageι⟩

variable {V Wv : Scheme.{u}} (wv : Wv ⟶ V) {n : ℕ} (i : Wv ⟶ projectiveSpaceOver n V)

/-- The embedding of the base change `W_T` into `ℙⁿ_T` given by an embedding of `W` into
`ℙⁿ_V`. -/
noncomputable def graphEmbedding
    (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv) {T : Scheme.{u}} (t : T ⟶ V) :
    pullback t wv ⟶ projectiveSpaceOver n T :=
  (isPullback_projectiveSpaceOverMap n t).lift (pullback.snd t wv ≫ i) (pullback.fst t wv)
    ((Category.assoc _ _ _).trans ((congrArg (pullback.snd t wv ≫ ·) hi).trans
      pullback.condition.symm))

theorem graphEmbedding_map (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv)
    {T : Scheme.{u}} (t : T ⟶ V) :
    graphEmbedding wv i hi t ≫ projectiveSpaceOverMap n t = pullback.snd t wv ≫ i :=
  IsPullback.lift_fst _ _ _ _

theorem graphEmbedding_structure (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv)
    {T : Scheme.{u}} (t : T ⟶ V) :
    graphEmbedding wv i hi t ≫ (projectiveSpaceOver n T ↘ T) = pullback.fst t wv :=
  IsPullback.lift_snd _ _ _ _

theorem isPullback_graphEmbedding (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv)
    {T : Scheme.{u}} (t : T ⟶ V) :
    IsPullback (graphEmbedding wv i hi t) (pullback.snd t wv) (projectiveSpaceOverMap n t) i := by
  refine IsPullback.flip (IsPullback.of_bot ?_ (graphEmbedding_map wv i hi t).symm
    (isPullback_projectiveSpaceOverMap n t))
  change IsPullback (pullback.snd t wv) (graphEmbedding wv i hi t ≫ (projectiveSpaceOver n T ↘ T))
    (i ≫ (projectiveSpaceOver n V ↘ V)) t
  rw [graphEmbedding_structure, hi]
  exact (IsPullback.of_hasPullback t wv).flip

theorem isClosedImmersion_graphEmbedding [IsClosedImmersion i] (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv)
    {T : Scheme.{u}} (t : T ⟶ V) :
    IsClosedImmersion (graphEmbedding wv i hi t) :=
  MorphismProperty.of_isPullback (isPullback_graphEmbedding wv i hi t).flip
    (inferInstanceAs (IsClosedImmersion i))

theorem ker_graphEmbedding [IsClosedImmersion i] (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv)
    {T : Scheme.{u}} (t : T ⟶ V) :
    (graphEmbedding wv i hi t).ker = i.ker.comap (projectiveSpaceOverMap n t) :=
  Scheme.IdealSheafData.ker_eq_comap_of_isPullback i (isPullback_graphEmbedding wv i hi t)

theorem graphEmbedding_comp (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv)
    {T T' : Scheme.{u}} (g : T' ⟶ T) (t : T ⟶ V) (t' : T' ⟶ V)
    (h : g ≫ t = t') (m : pullback t' wv ⟶ pullback t wv)
    (h₁ : m ≫ pullback.fst t wv = pullback.fst t' wv ≫ g)
    (h₂ : m ≫ pullback.snd t wv = pullback.snd t' wv) :
    m ≫ graphEmbedding wv i hi t = graphEmbedding wv i hi t' ≫ projectiveSpaceOverMap n g := by
  apply (isPullback_projectiveSpaceOverMap n t).hom_ext
  · simp only [Category.assoc]
    rw [graphEmbedding_map, projectiveSpaceOverMap_comp, h, graphEmbedding_map, reassoc_of% h₂]
  · have hw : projectiveSpaceOverMap n g ≫ (projectiveSpaceOver n T ↘ T) =
        (projectiveSpaceOver n T' ↘ T') ≫ g := (isPullback_projectiveSpaceOverMap n g).w
    simp only [Category.assoc]
    change m ≫ graphEmbedding wv i hi t ≫ (projectiveSpaceOver n T ↘ T) =
      graphEmbedding wv i hi t' ≫ projectiveSpaceOverMap n g ≫ (projectiveSpaceOver n T ↘ T)
    rw [graphEmbedding_structure, h₁, hw, ← Category.assoc, graphEmbedding_structure]

end HodgeAtoms.BihomogeneousHilbert
