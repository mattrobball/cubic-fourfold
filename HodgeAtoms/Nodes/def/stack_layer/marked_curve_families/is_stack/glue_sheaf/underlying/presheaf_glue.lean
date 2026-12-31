module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_families.is_stack.glue_sheaf.underlying.cech
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_families.is_stack.glue_sheaf.underlying.small_subfamily

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- **Glueing fppf sheaves over the members of a covering (Stacks 04TR, big fppf site, values
in `Type u`).** Let `f i : U i ⟶ T` generate an fppf covering sieve, and let `X i` be fppf
sheaves of sets on schemes with maps `π i : X i ⟶ yoneda.obj (U i)`. Suppose given, for every
scheme `V` and lifts `g : V ⟶ U i`, `h : V ⟶ U k` with `g ≫ f i = h ≫ f k`, maps
`φ : V ×_{U i} X i ⟶ V ×_{U k} X k` over `V`, compatible with base change along `V' ⟶ V`, equal
to the identity on the diagonal and satisfying the cocycle condition. Then there are an fppf
sheaf `Y` with `p : Y ⟶ yoneda.obj T` and maps `a i : X i ⟶ Y` making each square over
`f i` cartesian and compatible with the `φ`. -/
@[blueprint "fppf_presheaf_descent_glue"]
theorem fppfPresheafDescentGlue {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T) (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : ι → SchemePresheaf.{u}) (π : ∀ i, X i ⟶ yoneda.obj (U i))
    (hX : ∀ i, Presieve.IsSheaf Scheme.fppfTopology (X i))
    (φ : ∀ (V : Scheme.{u}) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k), g ≫ f i = h ≫ f k →
      (pullback (π i) (yoneda.map g) ⟶ pullback (π k) (yoneda.map h)))
    (hφ_snd : ∀ (V : Scheme.{u}) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
      (w : g ≫ f i = h ≫ f k), φ V i k g h w ≫ pullback.snd _ _ = pullback.snd _ _)
    (hφ_nat : ∀ (V V' : Scheme.{u}) (r : V' ⟶ V) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
      (w : g ≫ f i = h ≫ f k),
      φ V' i k (r ≫ g) (r ≫ h) (by rw [Category.assoc, Category.assoc, w]) ≫
          pullback.map (π k) (yoneda.map (r ≫ h)) (π k) (yoneda.map h) (𝟙 _) (yoneda.map r)
            (𝟙 _) (by simp) (by simp) =
        pullback.map (π i) (yoneda.map (r ≫ g)) (π i) (yoneda.map g) (𝟙 _) (yoneda.map r)
            (𝟙 _) (by simp) (by simp) ≫ φ V i k g h w)
    (hφ_id : ∀ (V : Scheme.{u}) (i : ι) (g : V ⟶ U i), φ V i i g g rfl = 𝟙 _)
    (hφ_comp : ∀ (V : Scheme.{u}) (i k l : ι) (g : V ⟶ U i) (h : V ⟶ U k) (e : V ⟶ U l)
      (w₁ : g ≫ f i = h ≫ f k) (w₂ : h ≫ f k = e ≫ f l),
      φ V i k g h w₁ ≫ φ V k l h e w₂ = φ V i l g e (w₁.trans w₂)) :
    ∃ (Y : SchemePresheaf.{u}) (p : Y ⟶ yoneda.obj T) (a : ∀ i, X i ⟶ Y),
      Presheaf.IsSheaf Scheme.fppfTopology Y ∧
      (∀ i, IsPullback (a i) (π i) p (yoneda.map (f i))) ∧
      ∀ (V : Scheme.{u}) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k) (w : g ≫ f i = h ≫ f k),
        φ V i k g h w ≫ pullback.fst _ _ ≫ a k = pullback.fst _ _ ≫ a i := by
  obtain ⟨K, ε, hK⟩ := fppfExistsSmallSubfamily f hcover
  refine ⟨Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K)
      (ε := ε)),
    glueProj (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε),
    fun i => glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i, ?_, ?_, ?_⟩
  · have hyon : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj T) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    have hP := cechPresheaf_isSheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) hX
    exact (isSheaf_iff_isSheaf_of_type _ _).mpr
      ((Over.isSheaf_over_iff_isSheaf_sigmaPresheaf Scheme.fppfTopology hyon).mp
        ((isSheaf_iff_isSheaf_of_type _ _).mp hP))
  · intro i
    exact glueMap_isPullback (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (hφ_id := hφ_id) (K := K) (ε := ε) hX hK i
  · intro V i k g h w
    exact glueMap_compat (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) V i k g h w

end HodgeAtoms.Stack
