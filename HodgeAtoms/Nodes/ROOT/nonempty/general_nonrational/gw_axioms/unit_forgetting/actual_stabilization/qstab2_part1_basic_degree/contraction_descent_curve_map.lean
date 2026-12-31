module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.exists_map_descends_fg_subalgebra

public section

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace HodgeAtoms

universe u

/-- A morphism between a curve over the bottom stage and a target curve over the bottom stage,
defined after base change to `Spec A`, descends to a morphism between base changes over a
finitely generated `R`-subalgebra of `A` above the bottom stage. The descended morphism is
compatible with the original one after base change back to `A`. -/
theorem descendCurveMorphism
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (hInj : Function.Injective (algebraMap R A))
    (X Y : Scheme.{u})
    (πX : X ⟶ Spec (.of (⊥ : Subalgebra R A)))
    (πY : Y ⟶ Spec (.of (⊥ : Subalgebra R A)))
    [CompactSpace X] [QuasiSeparatedSpace X]
    (hπY : LocallyOfFinitePresentation
      (πY ≫ Spec.map (CommRingCat.ofHom (algebraMap R (⊥ : Subalgebra R A)))))
    (g : pullback πX (Spec.map (CommRingCat.ofHom (⊥ : Subalgebra R A).val.toRingHom)) ⟶ Y)
    (hg : g ≫ πY =
      pullback.snd πX (Spec.map (CommRingCat.ofHom (⊥ : Subalgebra R A).val.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (⊥ : Subalgebra R A).val.toRingHom)) :
    ∃ (A₁ : Subalgebra R A), ∃ (hA₁ : A₁.FG), ∃ (hbot : (⊥ : Subalgebra R A) ≤ A₁),
      let φ₁ : Spec (.of A₁) ⟶ Spec (.of (⊥ : Subalgebra R A)) :=
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hbot).toRingHom)
      let φA₁ : Spec (.of A) ⟶ Spec (.of A₁) :=
        Spec.map (CommRingCat.ofHom A₁.val.toRingHom)
      let X₁ := pullback πX φ₁
      let Y₁ := pullback πY φ₁
      ∃ (f₁ : X₁ ⟶ Y) (r₁ : X₁ ⟶ Y₁)
        (l : pullback (pullback.snd πX φ₁) φA₁ ⟶
          pullback πX (Spec.map (CommRingCat.ofHom (⊥ : Subalgebra R A).val.toRingHom))),
        r₁ ≫ pullback.snd πY φ₁ = pullback.snd πX φ₁ ∧
        r₁ ≫ pullback.fst πY φ₁ = f₁ ∧
        l ≫ g = pullback.fst (pullback.snd πX φ₁) φA₁ ≫ f₁ ∧
        l ≫ pullback.fst πX (Spec.map (CommRingCat.ofHom (⊥ : Subalgebra R A).val.toRingHom)) =
          pullback.fst (pullback.snd πX φ₁) φA₁ ≫ pullback.fst πX φ₁ ∧
        l ≫ pullback.snd πX (Spec.map (CommRingCat.ofHom (⊥ : Subalgebra R A).val.toRingHom)) =
          pullback.snd (pullback.snd πX φ₁) φA₁ := by
  classical
  let b : Subalgebra R A := ⊥
  let φ₀ : Spec (.of A) ⟶ Spec (.of b) :=
    Spec.map (CommRingCat.ofHom b.val.toRingHom)
  let φA : Spec (.of A) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R A))
  let φb : Spec (.of b) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R b))
  let sYs : Y ⟶ Spec (.of R) := πY ≫ φb
  haveI : LocallyOfFinitePresentation sYs := hπY
  have hφ : φ₀ ≫ φb = φA := by
    dsimp only [φ₀, φb, φA]
    rw [← Spec.map_comp]
    congr 2
  have hgR : g ≫ sYs = pullback.snd πX φ₀ ≫ φA := by
    calc g ≫ sYs = (g ≫ πY) ≫ φb := (Category.assoc _ _ _).symm
      _ = (pullback.snd πX φ₀ ≫ φ₀) ≫ φb := by rw [hg]
      _ = pullback.snd πX φ₀ ≫ (φ₀ ≫ φb) := Category.assoc _ _ _
      _ = pullback.snd πX φ₀ ≫ φA := by rw [hφ]
  obtain ⟨A₁, hA₁, hb, f₁, ψ, hψ, hf₁R, l, hlfst, hlsnd, hldesc⟩ :=
    Stack.exists_map_descends_fg_subalgebra R A b Subalgebra.fg_bot Y sYs X πX φ₀ rfl g hgR
  let φ₁ : Spec (.of A₁) ⟶ Spec (.of b) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hb).toRingHom)
  subst ψ
  let φA₁ : Spec (.of A) ⟶ Spec (.of A₁) :=
    Spec.map (CommRingCat.ofHom A₁.val.toRingHom)
  have hbij : Function.Bijective (algebraMap R b) := by
    constructor
    · intro x y hxy
      apply hInj
      have := congrArg Subtype.val hxy
      simpa [b] using this
    · intro y
      have hy : (y : A) ∈ (⊥ : Subalgebra R A) := y.2
      obtain ⟨x, hx⟩ := Algebra.mem_bot.mp hy
      exact ⟨x, Subtype.ext (by simpa [b] using hx)⟩
  haveI hφbIso : IsIso φb := by
    dsimp only [φb]
    exact (AlgebraicGeometry.isIso_SpecMap_iff (f := CommRingCat.ofHom (algebraMap R b))).mpr hbij
  have hφ1φb : φ₁ ≫ φb = Spec.map (CommRingCat.ofHom (algebraMap R A₁)) := by
    dsimp only [φ₁, φb]
    rw [← Spec.map_comp]
    congr 2
  have hf₁_over : f₁ ≫ πY = pullback.snd πX φ₁ ≫ φ₁ := by
    have hcancel : (f₁ ≫ πY) ≫ φb = (pullback.snd πX φ₁ ≫ φ₁) ≫ φb := by
      calc (f₁ ≫ πY) ≫ φb = f₁ ≫ sYs := Category.assoc _ _ _
        _ = pullback.snd πX φ₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₁)) := by
            simpa [φA₁, φ₁] using hf₁R
        _ = pullback.snd πX φ₁ ≫ (φ₁ ≫ φb) := by rw [hφ1φb]
        _ = (pullback.snd πX φ₁ ≫ φ₁) ≫ φb := (Category.assoc _ _ _).symm
    exact (cancel_mono φb).mp hcancel
  let r₁ : pullback πX φ₁ ⟶ pullback πY φ₁ :=
    pullback.lift f₁ (pullback.snd πX φ₁) (by simpa only [Category.assoc] using hf₁_over)
  have hr₁_snd : r₁ ≫ pullback.snd πY φ₁ = pullback.snd πX φ₁ := pullback.lift_snd _ _ _
  have hr₁_fst : r₁ ≫ pullback.fst πY φ₁ = f₁ := pullback.lift_fst _ _ _
  refine ⟨A₁, hA₁, hb, f₁, r₁, l, hr₁_snd, hr₁_fst, ?_, ?_, ?_⟩
  · simpa [b, φ₀, φ₁, φA₁] using hldesc
  · simpa [b, φ₀, φ₁, φA₁] using hlfst
  · simpa [b, φ₀, φ₁, φA₁] using hlsnd

end HodgeAtoms
