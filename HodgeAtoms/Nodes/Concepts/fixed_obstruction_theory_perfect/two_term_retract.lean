module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import StacksFrontier.Algebra.Homology.DoubleMappingCone
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
import StacksFrontier.CategoryTheory.Triangulated.CoproductComparison
import StacksFrontier.CategoryTheory.Triangulated.ZeroRetract

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Limits
open Stacks.CategoryTheory.Pretriangulated

namespace HodgeAtoms

universe v u

/-- A cochain complex concentrated in degrees `-1` and `0` is isomorphic to the two-term
complex of its differential. -/
theorem isoDoubleOfTwoTerm {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
    (K : CochainComplex C ℤ)
    (hK : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → IsZero (K.X j)) :
    Nonempty (K ≅ HomologicalComplex.double (K.d (-1) 0)
      (by decide : (ComplexShape.up ℤ).Rel (-1) 0)) := by
  let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let f : K.X (-1) ⟶ K.X 0 := K.d (-1) 0
  have hzero : ∀ k : ℤ, (ComplexShape.up ℤ).Rel 0 k →
      (𝟙 (K.X 0) : K.X 0 ⟶ K.X 0) ≫ K.d 0 k = 0 := by
    intro k hk
    have hk1 : k = 1 := by simp at hk; omega
    subst hk1
    exact (hK 1 (by decide) (by decide)).eq_of_tgt _ _
  let φ : HomologicalComplex.double f hRel ⟶ K :=
    HomologicalComplex.mkHomFromDouble hRel (by decide) (𝟙 (K.X (-1))) (𝟙 (K.X 0))
      (by simp [f]) hzero
  have hφ₀ : φ.f (-1) = (HomologicalComplex.doubleXIso₀ f hRel).hom := by
    dsimp [φ]
    rw [HomologicalComplex.mkHomFromDouble_f₀]
    simp
  have hφ₁ : φ.f 0 = (HomologicalComplex.doubleXIso₁ f hRel (by decide)).hom := by
    dsimp [φ]
    rw [HomologicalComplex.mkHomFromDouble_f₁]
    simp
  have hiso : ∀ n : ℤ, IsIso (φ.f n) := by
    intro n
    by_cases h₀ : n = -1
    · subst h₀
      rw [hφ₀]
      infer_instance
    by_cases h₁ : n = 0
    · subst h₁
      rw [hφ₁]
      infer_instance
    have hX := HomologicalComplex.isZero_double_X f hRel n h₀ h₁
    have hY := hK n h₀ h₁
    exact ⟨hX.from_ (K.X n), hX.eq_of_src _ _, hY.eq_of_src _ _⟩
  haveI := HomologicalComplex.Hom.isIso_of_components φ
  exact ⟨(asIso φ).symm⟩

/-- The standard two-term complex of a morphism `f : A ⟶ B` sits in a distinguished triangle
`[A] ⟶ [B] ⟶ Q(double f) ⟶ [A]⟦1⟧`. -/
theorem twoTerm_triangle_distinguished {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {A B : C} (f : A ⟶ B) (hRel : (ComplexShape.up ℤ).Rel (-1) 0) :
    Triangle.mk ((DerivedCategory.singleFunctor C 0).map f)
      (Stacks.CochainComplex.doubleInclQ f hRel)
      (Stacks.CochainComplex.doubleProjQ f hRel) ∈
      distTriang (DerivedCategory C) :=
  Stacks.CochainComplex.doubleTriangleQ_distinguished f hRel

/-- Homology vanishing for the fibre of a morphism in a distinguished triangle. -/
theorem homology_isZero_of_fibre_triangle {C : Type v} [Category.{u} C] [Abelian C]
    [HasDerivedCategory C]
    {X Y Z : DerivedCategory C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory C))
    (hY : ∀ k : ℤ, k ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor C k).obj Y))
    (hZ : ∀ k : ℤ, k ≠ -1 → k ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor C k).obj Z))
    (hg : Epi ((DerivedCategory.homologyFunctor C 0).map g)) :
    ∀ k : ℤ, k ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor C k).obj X) := by
  let T : Triangle (DerivedCategory C) := Triangle.mk f g h
  have hT' : T ∈ distTriang (DerivedCategory C) := hT
  intro k hk
  by_cases hk1 : k = 1
  · subst hk1
    have hS3 := DerivedCategory.HomologySequence.exact₃ T hT' 0 1 rfl
    have hδ : DerivedCategory.HomologySequence.δ T 0 1 rfl = 0 := by
      have h := (ShortComplex.Exact.epi_f_iff hS3).mp (by simpa [T] using hg)
      simpa [T] using h
    have hS1 := DerivedCategory.HomologySequence.exact₁ T hT' 0 1 rfl
    have hgzero : (DerivedCategory.homologyFunctor C 1).map f = 0 := by
      have hzero : IsZero ((DerivedCategory.homologyFunctor C 1).obj Y) :=
        hY 1 (by decide)
      exact hzero.eq_of_tgt _ _
    have hzero := hS1.isZero_X₂ (by simpa [T] using hδ) (by simpa [T] using hgzero)
    simpa [T] using hzero
  · have hS1 := DerivedCategory.HomologySequence.exact₁ T hT' (k - 1) k (by omega)
    have hz1 : IsZero ((DerivedCategory.homologyFunctor C (k - 1)).obj Z) :=
      hZ (k - 1) (by omega) (by omega)
    have hz3 : IsZero ((DerivedCategory.homologyFunctor C k).obj Y) := hY k hk
    have hzero := hS1.isZero_of_both_isZero (by simpa [T] using hz1)
      (by simpa [T] using hz3)
    simpa [T] using hzero

/-- The direct sum of two distinguished triangles is a distinguished triangle on the biproduct. -/
theorem biprod_fibre_triangle {D : Type*} [Category D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
    [HasBinaryBiproducts D]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : D}
    {f₁ : X₁ ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁} {h₁ : Z₁ ⟶ X₁⟦(1 : ℤ)⟧}
    {f₂ : X₂ ⟶ Y₂} {g₂ : Y₂ ⟶ Z₂} {h₂ : Z₂ ⟶ X₂⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk f₁ g₁ h₁ ∈ distTriang D)
    (hT₂ : Triangle.mk f₂ g₂ h₂ ∈ distTriang D) :
    ∃ h : Z₁ ⊞ Z₂ ⟶ (X₁ ⊞ X₂)⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.map f₁ f₂) (biprod.map g₁ g₂) h ∈ distTriang D := by
  have mkIso : ∀ (F : Bool → D), ∃ (e : (∐ fun b : Bool => F b) ≅ F false ⊞ F true),
      Sigma.ι (fun b => F b) false ≫ e.hom = biprod.inl ∧
      Sigma.ι (fun b => F b) true ≫ e.hom = biprod.inr := by
    intro F
    let p : ∀ b : Bool, F b ⟶ F false ⊞ F true := fun b =>
      match b with
      | false => biprod.inl
      | true => biprod.inr
    refine ⟨⟨Sigma.desc p, biprod.desc (Sigma.ι F false) (Sigma.ι F true), ?_, ?_⟩, ?_, ?_⟩
    · refine Sigma.hom_ext _ _ (fun b => ?_)
      cases b <;> simp [p]
    · refine biprod.hom_ext' _ _ ?_ ?_
      · simp [p]
      · simp [p]
    · simp [p]
    · simp [p]
  let T₀ : Triangle D := Triangle.mk f₁ g₁ h₁
  let T₁ : Triangle D := Triangle.mk f₂ g₂ h₂
  let T : Bool → Triangle D := fun b => match b with | false => T₀ | true => T₁
  have hT : ∀ b, T b ∈ distTriang D := by
    intro b
    cases b
    · simpa [T] using hT₁
    · simpa [T] using hT₂
  let CT : Triangle D := coproductTriangle T
  have hCT : CT ∈ distTriang D :=
    Stacks.CategoryTheory.Pretriangulated.coproductTriangle_distinguished T hT
  obtain ⟨e₁, he₁f, he₁t⟩ := mkIso (fun b => (T b).obj₁)
  obtain ⟨e₂, he₂f, he₂t⟩ := mkIso (fun b => (T b).obj₂)
  obtain ⟨e₃, he₃f, he₃t⟩ := mkIso (fun b => (T b).obj₃)
  let h : Z₁ ⊞ Z₂ ⟶ (X₁ ⊞ X₂)⟦(1 : ℤ)⟧ :=
    e₃.inv ≫ CT.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧'
  refine ⟨h, ?_⟩
  let B : Triangle D := Triangle.mk (biprod.map f₁ f₂) (biprod.map g₁ g₂) h
  have comm₁ : CT.mor₁ ≫ e₂.hom = e₁.hom ≫ B.mor₁ := by
    refine Sigma.hom_ext _ _ (fun b => ?_)
    cases b
    · change Sigma.ι (fun b => (T b).obj₁) false ≫
          (Limits.Sigma.map (fun b => (T b).mor₁) ≫ e₂.hom) =
        Sigma.ι (fun b => (T b).obj₁) false ≫ e₁.hom ≫ biprod.map f₁ f₂
      rw [Sigma.ι_map_assoc, ← Category.assoc (Sigma.ι (fun b => (T b).obj₁) false)
        e₁.hom (biprod.map f₁ f₂), he₂f, he₁f]
      simp only [T, T₀, biprod.inl_map]
      rfl
    · change Sigma.ι (fun b => (T b).obj₁) true ≫
          (Limits.Sigma.map (fun b => (T b).mor₁) ≫ e₂.hom) =
        Sigma.ι (fun b => (T b).obj₁) true ≫ e₁.hom ≫ biprod.map f₁ f₂
      rw [Sigma.ι_map_assoc, ← Category.assoc (Sigma.ι (fun b => (T b).obj₁) true)
        e₁.hom (biprod.map f₁ f₂), he₂t, he₁t]
      simp only [T, T₀, T₁, biprod.inr_map]
      rfl
  have comm₂ : CT.mor₂ ≫ e₃.hom = e₂.hom ≫ B.mor₂ := by
    refine Sigma.hom_ext _ _ (fun b => ?_)
    cases b
    · change Sigma.ι (fun b => (T b).obj₂) false ≫
          (Limits.Sigma.map (fun b => (T b).mor₂) ≫ e₃.hom) =
        Sigma.ι (fun b => (T b).obj₂) false ≫ e₂.hom ≫ biprod.map g₁ g₂
      rw [Sigma.ι_map_assoc, ← Category.assoc (Sigma.ι (fun b => (T b).obj₂) false)
        e₂.hom (biprod.map g₁ g₂), he₃f, he₂f]
      simp only [T, T₀, biprod.inl_map]
      rfl
    · change Sigma.ι (fun b => (T b).obj₂) true ≫
          (Limits.Sigma.map (fun b => (T b).mor₂) ≫ e₃.hom) =
        Sigma.ι (fun b => (T b).obj₂) true ≫ e₂.hom ≫ biprod.map g₁ g₂
      rw [Sigma.ι_map_assoc, ← Category.assoc (Sigma.ι (fun b => (T b).obj₂) true)
        e₂.hom (biprod.map g₁ g₂), he₃t, he₂t]
      simp only [T, T₀, T₁, biprod.inr_map]
      rfl
  have comm₃ : CT.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧' = e₃.hom ≫ B.mor₃ := by
    change CT.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧' =
      e₃.hom ≫ (e₃.inv ≫ CT.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧')
    rw [← Category.assoc, e₃.hom_inv_id, Category.id_comp]
    rfl
  exact isomorphic_distinguished _ hCT _ (Triangle.isoMk CT B e₁ e₂ e₃ comm₁ comm₂ comm₃).symm

/-- Replacing the middle map of a distinguished triangle by its composite with an automorphism
of the middle object gives another distinguished triangle. -/
theorem triangle_mor₂_precomp_iso {D : Type*} [Category D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
    {F X Y : D} {f : F ⟶ X} {u : X ⟶ Y} {h : Y ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f u h ∈ distTriang D) (s : X ≅ X) :
    Triangle.mk (f ≫ s.inv) (s.hom ≫ u) h ∈ distTriang D := by
  let T₁ : Triangle D := Triangle.mk f u h
  let T₂ : Triangle D := Triangle.mk (f ≫ s.inv) (s.hom ≫ u) h
  have hT₁ : T₁ ∈ distTriang D := hT
  have comm₁ : T₁.mor₁ ≫ s.symm.hom = (Iso.refl F).hom ≫ T₂.mor₁ := by
    simp [T₁, T₂]
  have comm₂ : T₁.mor₂ ≫ (Iso.refl Y).hom = s.symm.hom ≫ T₂.mor₂ := by
    simp [T₁, T₂, Category.assoc]
  have comm₃ : T₁.mor₃ ≫ (Iso.refl F).hom⟦(1 : ℤ)⟧' = (Iso.refl Y).hom ≫ T₂.mor₃ := by
    simp [T₁, T₂]
  exact isomorphic_distinguished _ hT₁ _ (Triangle.isoMk T₁ T₂ (Iso.refl F) s.symm (Iso.refl Y)
    comm₁ comm₂ comm₃).symm

/-- The rotated octahedron triangle: given three fibre-form distinguished triangles forming a
commuting composition, there is a distinguished triangle `Z₁₃ ⟶ Z₂₃ ⟶ Z₁₂⟦1⟧`. -/
theorem octahedron_fibre_triangle {D : Type*} [Category D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
    [IsTriangulated D]
    {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : D}
    {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} (comm : u₁₂ ≫ u₂₃ = u₁₃)
    {v₁₂ : Z₁₂ ⟶ X₁} {w₁₂ : X₂ ⟶ Z₁₂⟦(1 : ℤ)⟧}
    (h₁₂ : Triangle.mk v₁₂ u₁₂ w₁₂ ∈ distTriang D)
    {v₂₃ : Z₂₃ ⟶ X₂} {w₂₃ : X₃ ⟶ Z₂₃⟦(1 : ℤ)⟧}
    (h₂₃ : Triangle.mk v₂₃ u₂₃ w₂₃ ∈ distTriang D)
    {v₁₃ : Z₁₃ ⟶ X₁} {w₁₃ : X₃ ⟶ Z₁₃⟦(1 : ℤ)⟧}
    (h₁₃ : Triangle.mk v₁₃ u₁₃ w₁₃ ∈ distTriang D) :
    ∃ (m₃ : Z₁₃ ⟶ Z₂₃) (l : Z₁₂⟦(1 : ℤ)⟧ ⟶ Z₁₃⟦(1 : ℤ)⟧),
      Triangle.mk m₃ (v₂₃ ≫ w₁₂) l ∈ distTriang D := by
  let o := CategoryTheory.Triangulated.someOctahedron' comm h₁₂ h₂₃ h₁₃
  refine ⟨o.m₃, -o.m₁⟦(1 : ℤ)⟧', ?_⟩
  exact rot_of_distTriang _ o.mem

/-- The long exact homology sequence of a distinguished triangle with single complexes at the
two outer vertices yields a short exact sequence in the abelian category. -/
theorem homology_shortExact_of_triangle {C : Type v} [Category.{u} C] [Abelian C]
    [HasDerivedCategory C]
    {A B : C} {Z : DerivedCategory C}
    {f : (DerivedCategory.singleFunctor C 0).obj A ⟶ Z}
    {g : Z ⟶ (DerivedCategory.singleFunctor C 0).obj B}
    {h : (DerivedCategory.singleFunctor C 0).obj B ⟶
      ((DerivedCategory.singleFunctor C 0).obj A)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory C)) :
    ∃ S : ShortComplex C, S.X₁ = A ∧
      S.X₂ = (DerivedCategory.homologyFunctor C 0).obj Z ∧ S.X₃ = B ∧ S.ShortExact := by
  let T : Triangle (DerivedCategory C) := Triangle.mk f g h
  have hT' : T ∈ distTriang (DerivedCategory C) := hT
  let H0 := DerivedCategory.homologyFunctor C 0
  let eA : H0.obj ((DerivedCategory.singleFunctor C 0).obj A) ≅ A :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app A
  let eB : H0.obj ((DerivedCategory.singleFunctor C 0).obj B) ≅ B :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app B
  let f₀ : A ⟶ H0.obj Z := eA.inv ≫ H0.map f
  let g₀ : H0.obj Z ⟶ B := H0.map g ≫ eB.hom
  have hzero : f₀ ≫ g₀ = 0 := by
    have hfg : f ≫ g = 0 := by
      simpa [T] using (comp_distTriang_mor_zero₁₂ T hT')
    rw [show f₀ ≫ g₀ = (eA.inv ≫ (H0.map f ≫ H0.map g)) ≫ eB.hom by
      simp [f₀, g₀, Category.assoc]]
    rw [← Functor.map_comp, hfg, Functor.map_zero, comp_zero, zero_comp]
  let S : ShortComplex C := ShortComplex.mk f₀ g₀ hzero
  have hSingle (n : ℤ) (hn : n ≠ 0) (X : C) :
      IsZero ((DerivedCategory.homologyFunctor C n).obj
        ((DerivedCategory.singleFunctor C 0).obj X)) := by
    let e := (DerivedCategory.homologyFunctorFactors C n).app
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj X)
    have hz : IsZero ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj X |>.homology n) :=
      HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 X n hn
    exact hz.of_iso e
  let S₀ : ShortComplex C :=
    ShortComplex.mk (H0.map f) (H0.map g)
      (by
        have hfg : f ≫ g = 0 := by
          simpa [T] using (comp_distTriang_mor_zero₁₂ T hT')
        rw [← Functor.map_comp, hfg, Functor.map_zero])
  have hEx0 : S₀.Exact := DerivedCategory.HomologySequence.exact₂ T hT' 0
  have hiso : S₀ ≅ S := by
    refine ShortComplex.isoMk eA (Iso.refl (H0.obj Z)) eB ?_ ?_
    · simp [S₀, S, f₀, Category.assoc]
    · simp [S₀, S, g₀]
  have hEx : S.Exact := ShortComplex.exact_of_iso hiso hEx0
  have hMonoHf : Mono (H0.map f) := by
    let S₁ : ShortComplex C :=
      ShortComplex.mk (DerivedCategory.HomologySequence.δ T (-1) 0 (by omega))
        (H0.map f)
        (DerivedCategory.HomologySequence.δ_comp T hT' (-1) 0 (by omega))
    have hEx1 : S₁.Exact := DerivedCategory.HomologySequence.exact₁ T hT' (-1) 0 (by omega)
    have hδ0 : S₁.f = 0 := by
      have hz : IsZero (S₁.X₁) := by
        dsimp [S₁]
        simpa [T] using hSingle (-1) (by decide) B
      exact hz.eq_of_src _ _
    have hmono : Mono S₁.g := (ShortComplex.exact_iff_mono S₁ hδ0).mp hEx1
    simpa [S₁, T] using hmono
  have hEpiHg : Epi (H0.map g) := by
    let S₃ : ShortComplex C :=
      ShortComplex.mk (H0.map g)
        (DerivedCategory.HomologySequence.δ T 0 1 rfl)
        (DerivedCategory.HomologySequence.comp_δ T hT' 0 1 rfl)
    have hEx3 : S₃.Exact := DerivedCategory.HomologySequence.exact₃ T hT' 0 1 rfl
    have hδ0 : S₃.g = 0 := by
      have hz : IsZero (S₃.X₃) := by
        dsimp [S₃]
        simpa [T] using hSingle 1 (by decide) A
      exact hz.eq_of_tgt _ _
    have hepi : Epi S₃.f := hEx3.epi_f hδ0
    simpa [S₃, T] using hepi
  have hMonoF0 : Mono f₀ := by
    haveI : Mono (H0.map f) := hMonoHf
    dsimp [f₀]
    infer_instance
  have hEpiG0 : Epi g₀ := by
    haveI : Epi (H0.map g) := hEpiHg
    dsimp [g₀]
    infer_instance
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' hEx hMonoF0 hEpiG0
  exact ⟨S, rfl, rfl, rfl, hS⟩

/-- A retract of a two-term complex in a derived category is a two-term complex, at the level
of a property of terms closed under extensions, retracts and isomorphisms. -/
theorem exists_twoTerm_of_retract {C : Type v} [Category.{u} C] [Abelian C]
    [HasDerivedCategory C]
    (Fl : ObjectProperty C) [Fl.IsClosedUnderIsomorphisms]
    (hext : ∀ S : ShortComplex C, S.ShortExact → Fl S.X₁ → Fl S.X₃ → Fl S.X₂)
    (hret : ∀ {A B : C}, Retract A B → Fl B → Fl A)
    (P : CochainComplex C ℤ) (h0 : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (hFl : ∀ n : ℤ, n = -1 ∨ n = 0 → Fl (P.X n))
    {M : DerivedCategory C} (ρ : Retract M (DerivedCategory.Q.obj P)) :
    ∃ N : CochainComplex C ℤ, (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (N.X n)) ∧
      (∀ n : ℤ, n = -1 ∨ n = 0 → Fl (N.X n)) ∧ Nonempty (M ≅ DerivedCategory.Q.obj N) := by
  let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let A : C := P.X (-1)
  let B : C := P.X 0
  let B1 : DerivedCategory C := (DerivedCategory.singleFunctor C 0).obj B
  let H0 := DerivedCategory.homologyFunctor C 0
  let QP : DerivedCategory C := DerivedCategory.Q.obj P
  have hSingle : ∀ (k : ℤ), k ≠ 0 → ∀ (X : C),
      IsZero ((DerivedCategory.homologyFunctor C k).obj
        ((DerivedCategory.singleFunctor C 0).obj X)) := by
    intro k hk X
    let e := (DerivedCategory.homologyFunctorFactors C k).app
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj X)
    exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 X k hk).of_iso e
  -- Step (a): the two-term complex of `P.d (-1) 0` fits in a triangle with middle `QP`.
  obtain ⟨eP⟩ := isoDoubleOfTwoTerm P h0
  let q : B1 ⟶ QP :=
    Stacks.CochainComplex.doubleInclQ (P.d (-1) 0) hRel ≫
      (DerivedCategory.Q.mapIso eP).inv
  let p : QP ⟶ ((DerivedCategory.singleFunctor C 0).obj A)⟦(1 : ℤ)⟧ :=
    (DerivedCategory.Q.mapIso eP).hom ≫
      Stacks.CochainComplex.doubleProjQ (P.d (-1) 0) hRel
  have hTq : Triangle.mk ((DerivedCategory.singleFunctor C 0).map (P.d (-1) 0)) q p ∈
      distTriang (DerivedCategory C) := by
    have hbase := Stacks.CochainComplex.doubleTriangleQ_distinguished (P.d (-1) 0) hRel
    exact Stacks.CategoryTheory.Pretriangulated.mk_mem_distTriang_of_iso_obj₃
      (Triangle.mk ((DerivedCategory.singleFunctor C 0).map (P.d (-1) 0))
        (Stacks.CochainComplex.doubleInclQ (P.d (-1) 0) hRel)
        (Stacks.CochainComplex.doubleProjQ (P.d (-1) 0) hRel)) hbase
      (DerivedCategory.Q.mapIso eP)
  -- Step (b): split `QP` as `M ⊞ M'` using the retraction `ρ`.
  obtain ⟨M', g, hM', hTri⟩ := distinguished_cocone_triangle ρ.i
  have hmono_i : Mono ρ.i := by
    refine Preadditive.mono_of_cancel_zero ρ.i fun {Z} f hf => ?_
    have h := congrArg (fun u => u ≫ ρ.r) hf
    simpa [Category.assoc, ρ.retract] using h
  have hzeroM' : hM' = 0 := by
    let T0 : Triangle (DerivedCategory C) := Triangle.mk ρ.i g hM'
    have hT0 : T0 ∈ distTriang (DerivedCategory C) := hTri
    exact Triangle.mor₃_eq_zero_of_mono₁ T0 hT0 (by simpa [T0] using hmono_i)
  have hTri0 : Triangle.mk ρ.i g 0 ∈ distTriang (DerivedCategory C) := by
    have h := hTri
    rw [hzeroM'] at h
    exact h
  obtain ⟨e, hei, heg⟩ := exists_iso_binaryBiproduct_of_distTriang
    (Triangle.mk ρ.i g 0) hTri0 rfl
  let e' : QP ≅ M ⊞ M' := e
  have hei' : ρ.i ≫ e'.hom = (biprod.inl : M ⟶ M ⊞ M') := hei
  have heg' : g = e'.hom ≫ biprod.snd := heg
  let iM : M ⟶ QP := ρ.i
  let r : QP ⟶ M := e'.hom ≫ biprod.fst
  let r' : QP ⟶ M' := e'.hom ≫ biprod.snd
  let i' : M' ⟶ QP := biprod.inr ≫ e'.inv
  have hri : iM ≫ r = 𝟙 M := by
    have h : iM ≫ e'.hom = (biprod.inl : M ⟶ M ⊞ M') := hei'
    calc iM ≫ r = iM ≫ e'.hom ≫ biprod.fst := by simp [r, Category.assoc]
      _ = biprod.inl ≫ biprod.fst := by
        rw [← Category.assoc, h]
      _ = 𝟙 M := biprod.inl_fst
  have hri' : i' ≫ r' = 𝟙 M' := by
    calc
      i' ≫ r' = (biprod.inr : M' ⟶ M ⊞ M') ≫ (e'.inv ≫ e'.hom) ≫
          (biprod.snd : M ⊞ M' ⟶ M') := by
        simp [i', r', Category.assoc]
      _ = (biprod.inr : M' ⟶ M ⊞ M') ≫ (biprod.snd : M ⊞ M' ⟶ M') := by simp
      _ = 𝟙 M' := biprod.inr_snd
  have hi_eq : iM = biprod.inl ≫ e'.inv := by
    have h := congrArg (fun u => u ≫ e'.inv) hei'
    simpa [iM, Category.assoc] using h
  have heps : (r ≫ iM) + (r' ≫ i') = 𝟙 QP := by
    have h1 : r ≫ iM = (e'.hom ≫ (biprod.fst ≫ biprod.inl)) ≫ e'.inv := by
      simp [r, hi_eq, Category.assoc]
    have h2 : r' ≫ i' = (e'.hom ≫ (biprod.snd ≫ biprod.inr)) ≫ e'.inv := by
      simp [r', i', Category.assoc]
    rw [h1, h2]
    have hcomb : ((e'.hom ≫ (biprod.fst ≫ biprod.inl)) ≫ e'.inv) +
        ((e'.hom ≫ (biprod.snd ≫ biprod.inr)) ≫ e'.inv) =
        (e'.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)) ≫ e'.inv := by
      rw [← Preadditive.add_comp, ← Preadditive.comp_add]
    rw [hcomb, biprod.total]
    simp
  have hge : g = r' := heg'
  have hTri_b : Triangle.mk iM r' 0 ∈ distTriang (DerivedCategory C) := by
    have h := hTri0
    rw [hge] at h
    simpa [iM] using h
  -- Step (c): homology of `M`, `M'` lies in degrees `-1` and `0`, and the fibres `n`, `n'`.
  have hQP_hom : ∀ k : ℤ, k ≠ -1 → k ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor C k).obj QP) := by
    intro k hk1 hk0
    have hExact : P.ExactAt k :=
      HomologicalComplex.ExactAt.of_isZero (h0 k hk1 hk0)
    have hz : IsZero (P.homology k) :=
      (HomologicalComplex.exactAt_iff_isZero_homology P k).mp hExact
    exact hz.of_iso ((DerivedCategory.homologyFunctorFactors C k).app P)
  have hM_hom : ∀ k : ℤ, k ≠ -1 → k ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor C k).obj M) := by
    intro k hk1 hk0
    exact Stacks.CategoryTheory.Limits.IsZero.of_retract (hQP_hom k hk1 hk0)
      (ρ.map (DerivedCategory.homologyFunctor C k))
  let ρ' : Retract M' QP := ⟨i', r', hri'⟩
  have hM'_hom : ∀ k : ℤ, k ≠ -1 → k ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor C k).obj M') := by
    intro k hk1 hk0
    exact Stacks.CategoryTheory.Limits.IsZero.of_retract (hQP_hom k hk1 hk0)
      (ρ'.map (DerivedCategory.homologyFunctor C k))
  let eps : QP ⟶ QP := r ≫ iM
  let eps' : QP ⟶ QP := r' ≫ i'
  let qn : B1 ⟶ M := q ≫ r
  let qn' : B1 ⟶ M' := q ≫ r'
  obtain ⟨n, fn, hn, hTn⟩ := distinguished_cocone_triangle₁ qn
  obtain ⟨n', fn', hn', hTn'⟩ := distinguished_cocone_triangle₁ qn'
  have hH0q_epi : Epi (H0.map q) := by
    let Tq : Triangle (DerivedCategory C) :=
      Triangle.mk ((DerivedCategory.singleFunctor C 0).map (P.d (-1) 0)) q p
    have hTq' : Tq ∈ distTriang (DerivedCategory C) := hTq
    let S3 : ShortComplex C :=
      ShortComplex.mk (H0.map q)
        (DerivedCategory.HomologySequence.δ Tq 0 1 rfl)
        (DerivedCategory.HomologySequence.comp_δ Tq hTq' 0 1 rfl)
    have hEx3 : S3.Exact := DerivedCategory.HomologySequence.exact₃ Tq hTq' 0 1 rfl
    have hδ0 : S3.g = 0 := by
      have hz : IsZero (S3.X₃) := by
        dsimp [S3]
        simpa [Tq, A, H0] using hSingle 1 (by decide) A
      exact hz.eq_of_tgt _ _
    have hepi : Epi S3.f := hEx3.epi_f hδ0
    simpa [S3, Tq] using hepi
  have hH0r_epi : Epi (H0.map r) := by
    have hcomp : H0.map iM ≫ H0.map r = 𝟙 (H0.obj M) := by
      rw [← Functor.map_comp, hri]
      simp
    exact epi_of_epi_fac hcomp
  have hH0qn_epi : Epi (H0.map qn) := by
    have h : H0.map qn = H0.map q ≫ H0.map r := by simp [qn]
    rw [h]
    infer_instance
  have hH0r'_epi : Epi (H0.map r') := by
    have hcomp : H0.map i' ≫ H0.map r' = 𝟙 (H0.obj M') := by
      rw [← Functor.map_comp, hri']
      simp
    exact epi_of_epi_fac hcomp
  have hH0qn'_epi : Epi (H0.map qn') := by
    have h : H0.map qn' = H0.map q ≫ H0.map r' := by simp [qn']
    rw [h]
    infer_instance
  have hn_hom : ∀ k : ℤ, k ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor C k).obj n) :=
    homology_isZero_of_fibre_triangle hTn
      (by intro k hk; exact hSingle k hk B)
      (by intro k hk1 hk0; exact hM_hom k hk1 hk0)
      hH0qn_epi
  have hn'_hom : ∀ k : ℤ, k ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor C k).obj n') :=
    homology_isZero_of_fibre_triangle hTn'
      (by intro k hk; exact hSingle k hk B)
      (by intro k hk1 hk0; exact hM'_hom k hk1 hk0)
      hH0qn'_epi
  let N0 : C := H0.obj n
  let N0' : C := H0.obj n'
  obtain ⟨en⟩ := Stacks.DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero
    n 0 (fun k hk => hn_hom k hk)
  obtain ⟨en'⟩ := Stacks.DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero
    n' 0 (fun k hk => hn'_hom k hk)
  -- Step (d): the biproduct `n ⊞ n'` and the shear trick.
  obtain ⟨hsum0, hTsum0⟩ := biprod_fibre_triangle hTn hTn'
  have hTsumQ : Triangle.mk (biprod.map fn fn')
      ((biprod.map qn qn') ≫ e'.inv) (e'.hom ≫ hsum0) ∈
      distTriang (DerivedCategory C) :=
    Stacks.CategoryTheory.Pretriangulated.mk_mem_distTriang_of_iso_obj₃
      (Triangle.mk (biprod.map fn fn') (biprod.map qn qn') hsum0) hTsum0 e
  let u : B1 ⊞ B1 ⟶ QP := biprod.desc (q ≫ eps) (q ≫ eps')
  have hu : (biprod.map qn qn') ≫ e'.inv = u := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · calc biprod.inl ≫ ((biprod.map qn qn') ≫ e'.inv)
          = q ≫ eps := by
            rw [← Category.assoc, biprod.inl_map, Category.assoc, ← hi_eq]
            simp [qn, eps, Category.assoc]
        _ = biprod.inl ≫ u := by rw [biprod.inl_desc]
    · calc biprod.inr ≫ ((biprod.map qn qn') ≫ e'.inv)
          = q ≫ eps' := by
            rw [← Category.assoc, biprod.inr_map, Category.assoc]
            simp [qn', i', eps', Category.assoc]
        _ = biprod.inr ≫ u := by rw [biprod.inr_desc]
  have hTu : Triangle.mk (biprod.map fn fn') u (e'.hom ≫ hsum0) ∈
      distTriang (DerivedCategory C) := by
    have h := hTsumQ
    rw [hu] at h
    exact h
  let sHom : B1 ⊞ B1 ⟶ B1 ⊞ B1 := biprod.lift biprod.fst (biprod.fst + biprod.snd)
  let sInv : B1 ⊞ B1 ⟶ B1 ⊞ B1 := biprod.lift biprod.fst (biprod.snd - biprod.fst)
  have hsHomInv : sHom ≫ sInv = 𝟙 (B1 ⊞ B1) := by
    refine biprod.hom_ext _ _ ?_ ?_
    · simp [sHom, sInv, Category.assoc, biprod.lift_fst]
    · simp [sHom, sInv, Category.assoc, biprod.lift_fst, biprod.lift_snd,
        Preadditive.comp_add, Preadditive.comp_sub]
  have hsInvHom : sInv ≫ sHom = 𝟙 (B1 ⊞ B1) := by
    refine biprod.hom_ext _ _ ?_ ?_
    · simp [sHom, sInv, Category.assoc, biprod.lift_fst]
    · simp [sHom, sInv, Category.assoc, biprod.lift_fst, biprod.lift_snd,
        Preadditive.comp_add, Preadditive.comp_sub]
  let shear : B1 ⊞ B1 ≅ B1 ⊞ B1 := ⟨sHom, sInv, hsHomInv, hsInvHom⟩
  let w : B1 ⊞ B1 ⟶ QP := biprod.desc q (q ≫ eps')
  have hs_lin : biprod.inl ≫ sHom = biprod.inl + biprod.inr := by
    simp [sHom, biprod.lift_eq, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  have hs_rin : biprod.inr ≫ sHom = biprod.inr := by
    simp [sHom, biprod.lift_eq, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  have hs : shear.hom ≫ u = w := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · calc biprod.inl ≫ (shear.hom ≫ u)
          = (biprod.inl ≫ sHom) ≫ u := by
            change biprod.inl ≫ (sHom ≫ u) = _; rw [← Category.assoc]
        _ = (biprod.inl + biprod.inr) ≫ u := by rw [hs_lin]
        _ = biprod.inl ≫ u + biprod.inr ≫ u := by rw [Preadditive.add_comp]
        _ = (q ≫ eps) + (q ≫ eps') := by rw [show u = biprod.desc (q ≫ eps) (q ≫ eps') from rfl,
            biprod.inl_desc, biprod.inr_desc]
        _ = q ≫ (eps + eps') := by rw [← Preadditive.comp_add]
        _ = q := by rw [heps, Category.comp_id]
        _ = biprod.inl ≫ w := by rw [show w = biprod.desc q (q ≫ eps') from rfl, biprod.inl_desc]
    · calc biprod.inr ≫ (shear.hom ≫ u)
          = (biprod.inr ≫ sHom) ≫ u := by
            change biprod.inr ≫ (sHom ≫ u) = _; rw [← Category.assoc]
        _ = biprod.inr ≫ u := by rw [hs_rin]
        _ = q ≫ eps' := by rw [show u = biprod.desc (q ≫ eps) (q ≫ eps') from rfl, biprod.inr_desc]
        _ = biprod.inr ≫ w := by rw [show w = biprod.desc q (q ≫ eps') from rfl, biprod.inr_desc]
  have hTw : Triangle.mk ((biprod.map fn fn') ≫ shear.inv) w (e'.hom ≫ hsum0) ∈
      distTriang (DerivedCategory C) := by
    have hpre := triangle_mor₂_precomp_iso hTu shear
    rw [hs] at hpre
    exact hpre
  -- Step (e): octahedron, giving a triangle `[A] ⟶ n ⊞ n' ⟶ [B]`.
  have huw : biprod.inl ≫ w = q := by
    rw [show w = biprod.desc q (q ≫ eps') from rfl, biprod.inl_desc]
  let Tbip : Triangle (DerivedCategory C) :=
    Pretriangulated.binaryBiproductTriangle B1 B1
  have hTbip : Tbip ∈ distTriang (DerivedCategory C) :=
    Pretriangulated.binaryBiproductTriangle_distinguished B1 B1
  let T12 : Triangle (DerivedCategory C) := Tbip.invRotate
  have hT12 : T12 ∈ distTriang (DerivedCategory C) :=
    Pretriangulated.inv_rot_of_distTriang Tbip hTbip
  have h12arw : T12.mor₂ = (biprod.inl : B1 ⟶ B1 ⊞ B1) := by
    simp [T12, Tbip]
  have hT12' : Triangle.mk T12.mor₁ (biprod.inl : B1 ⟶ B1 ⊞ B1) T12.mor₃ ∈
      distTriang (DerivedCategory C) := by
    rw [← h12arw]
    exact hT12
  obtain ⟨m₃, l, hToct⟩ := octahedron_fibre_triangle (D := DerivedCategory C)
    huw hT12' hTw hTq
  have hT12obj : T12.obj₁ = B1⟦(-1 : ℤ)⟧ := by
    simp [T12, Tbip]
  let eB : T12.obj₁⟦(1 : ℤ)⟧ ≅ B1 :=
    (shiftFunctor (DerivedCategory C) (1 : ℤ)).mapIso (eqToIso hT12obj) ≪≫
      (shiftFunctorCompIsoId (DerivedCategory C) (-1) 1 (by norm_num)).app B1
  let gfinal : (n ⊞ n') ⟶ B1 :=
    (((biprod.map fn fn') ≫ shear.inv) ≫ T12.mor₃) ≫ eB.hom
  let hfinal : B1 ⟶ ((DerivedCategory.singleFunctor C 0).obj A)⟦(1 : ℤ)⟧ :=
    eB.inv ≫ l
  have hTfinal : Triangle.mk m₃ gfinal hfinal ∈ distTriang (DerivedCategory C) := by
    exact Stacks.CategoryTheory.Pretriangulated.mk_mem_distTriang_of_iso_obj₃
      (Triangle.mk m₃ (((biprod.map fn fn') ≫ shear.inv) ≫ T12.mor₃) l) hToct eB.symm
  obtain ⟨S, hS1, hS2, hS3, hS⟩ :=
    homology_shortExact_of_triangle (A := A) (B := B) (Z := n ⊞ n')
      (f := m₃) (g := gfinal) (h := hfinal) hTfinal
  have hFlS1 : Fl S.X₁ := by
    rw [hS1]
    exact hFl (-1) (Or.inl rfl)
  have hFlS3 : Fl S.X₃ := by
    rw [hS3]
    exact hFl 0 (Or.inr rfl)
  have hFlS2 : Fl S.X₂ := hext S hS hFlS1 hFlS3
  have hFlH0 : Fl (H0.obj (n ⊞ n')) := by
    rw [← hS2]
    exact hFlS2
  let retN : Retract N0 (H0.obj (n ⊞ n')) :=
    (Retract.mk (i := (biprod.inl : n ⟶ n ⊞ n')) (r := biprod.fst)
      (retract := biprod.inl_fst)).map H0
  have hFlN0 : Fl N0 := hret retN hFlH0
  -- Step (f): transport the fibre triangle for `n` across `n ≅ [N0]`, and build `N`.
  let α : (DerivedCategory.singleFunctor C 0).obj N0 ⟶ B1 := en.inv ≫ fn
  let Tn' : Triangle (DerivedCategory C) :=
    Triangle.mk α qn (hn ≫ en.hom⟦(1 : ℤ)⟧')
  have hTn' : Tn' ∈ distTriang (DerivedCategory C) := by
    have hiso : Triangle.mk fn qn hn ≅ Tn' := by
      refine Triangle.isoMk (Triangle.mk fn qn hn) Tn' en (Iso.refl B1) (Iso.refl M)
        ?_ ?_ ?_
      · simp [Tn', α, Category.assoc]
      · simp [Tn']
      · simp [Tn']
    exact isomorphic_distinguished _ hTn _ hiso.symm
  obtain ⟨f, hf⟩ := (DerivedCategory.singleFunctor C 0).map_surjective α
  let N : CochainComplex C ℤ := HomologicalComplex.double f hRel
  let Tf : Triangle (DerivedCategory C) :=
    Triangle.mk ((DerivedCategory.singleFunctor C 0).map f)
      (Stacks.CochainComplex.doubleInclQ f hRel)
      (Stacks.CochainComplex.doubleProjQ f hRel)
  have hTf : Tf ∈ distTriang (DerivedCategory C) := twoTerm_triangle_distinguished f hRel
  have hcomm : Tn'.mor₁ ≫ (Iso.refl B1).hom =
      (Iso.refl ((DerivedCategory.singleFunctor C 0).obj N0)).hom ≫ Tf.mor₁ := by
    simp [Tn', Tf, hf]
  let isoFinal : Tn' ≅ Tf :=
    Pretriangulated.isoTriangleOfIso₁₂ Tn' Tf hTn' hTf (Iso.refl _) (Iso.refl _) hcomm
  let eM : M ≅ DerivedCategory.Q.obj N := Triangle.π₃.mapIso isoFinal
  refine ⟨N, ?_, ?_, ⟨eM⟩⟩
  · intro k hk1 hk0
    exact HomologicalComplex.isZero_double_X f hRel k hk1 hk0
  · intro k hk
    rcases hk with rfl | rfl
    · exact ObjectProperty.prop_of_iso Fl (HomologicalComplex.doubleXIso₀ f hRel).symm hFlN0
    · exact ObjectProperty.prop_of_iso Fl
        (HomologicalComplex.doubleXIso₁ f hRel (by decide)).symm (hFl 0 (Or.inr rfl))

end HodgeAtoms
