module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Two-term presentation from a morphism into a shifted single object monic on `H^{-1}`
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace HodgeAtoms

/-- In an abelian category `C`, let `P` be a property of objects closed under isomorphisms,
zero, binary biproducts, cokernels, and extensions. If an object `K` of `D(C)` has all
cohomology objects in `P`, vanishing outside degrees `-1` and `0`, and admits a morphism
`α : K ⟶ (singleFunctor C (-1)).obj I` with `I` in `P` such that `H^{-1}(α)` is a
monomorphism, then `K` is isomorphic in `D(C)` to `Q(D)` for a cochain complex `D`
concentrated in degrees `-1` and `0` with all terms in `P`. -/
theorem exists_twoTerm_of_mono_single
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms]
    (hZero : P 0)
    (hBiprod : ∀ {A B : C}, P A → P B → P (A ⊞ B))
    (hCoker : P.IsClosedUnderCokernels)
    (hExt : P.IsClosedUnderExtensions)
    (K : DerivedCategory C)
    (hKqc : ∀ i : ℤ, P ((DerivedCategory.homologyFunctor C i).obj K))
    (hKvan : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor C n).obj K))
    (I : C) (hI : P I)
    (α : K ⟶ (DerivedCategory.singleFunctor C (-1)).obj I)
    (hα : Mono ((DerivedCategory.homologyFunctor C (-1)).map α)) :
    ∃ (D : CochainComplex C ℤ),
      (∀ j, P (D.X j)) ∧ D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
        Nonempty (DerivedCategory.Q.obj D ≅ K) := by
  have hPzero : ∀ {X : C}, IsZero X → P X := fun hX =>
    P.prop_of_iso hX.isoZero.symm hZero
  -- Convert `α : K ⟶ single(-1)(I)` to `α' : K ⟶ (single(0)(I))⟦1⟧`.
  let eShift : ((DerivedCategory.singleFunctor C 0).obj I)⟦(1 : ℤ)⟧ ≅
      (DerivedCategory.singleFunctor C (-1)).obj I :=
    ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).app I
  let α' : K ⟶ ((DerivedCategory.singleFunctor C 0).obj I)⟦(1 : ℤ)⟧ := α ≫ eShift.inv
  have hα' : Mono ((DerivedCategory.homologyFunctor C (-1)).map α') := by
    dsimp only [α']
    rw [Functor.map_comp]
    have : Mono ((DerivedCategory.homologyFunctor C (-1)).map α) := hα
    exact mono_comp _ _
  -- Complete `α'` to a distinguished triangle `single(0)(I) ⟶ B_obj ⟶ K ⟶ (single(0)(I))⟦1⟧`.
  obtain ⟨B_obj, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle₂ α'
  let T : Triangle (DerivedCategory C) := Triangle.mk g h α'
  -- Helper: cohomology of `single(0)(I)` vanishes outside degree 0, and is `I` in degree 0.
  have hSingleVan : ∀ n : ℤ, n ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor C n).obj
        ((DerivedCategory.singleFunctor C 0).obj I)) := by
    intro n hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact DerivedCategory.isZero_of_isGE ((DerivedCategory.singleFunctor C 0).obj I) 0 n hlt
    · exact DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor C 0).obj I) 0 n hgt
  have hSingle0 : P ((DerivedCategory.homologyFunctor C 0).obj
      ((DerivedCategory.singleFunctor C 0).obj I)) :=
    P.prop_of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app I).symm hI
  -- Connecting map `δ T (-1) 0` is mono because `H^{-1}(α')` is mono.
  let δneg := DerivedCategory.HomologySequence.δ T (-1) 0 (by omega)
  have hδMono : Mono δneg := by
    dsimp only [δneg, DerivedCategory.HomologySequence.δ, Functor.shiftMap, T]
    exact mono_comp ((DerivedCategory.homologyFunctor C (-1)).map α') _
  -- Show `H^n(B_obj) = 0` for all `n ≠ 0`.
  have hBvan : ∀ n : ℤ, n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor C n).obj B_obj) := by
    intro n hn
    have h1 := hSingleVan n hn
    have hex2 := DerivedCategory.HomologySequence.exact₂ T hT n
    by_cases hn1 : n = -1
    · subst hn1
      have hcomp : (DerivedCategory.homologyFunctor C (-1)).map h ≫ δneg = 0 :=
        DerivedCategory.HomologySequence.comp_δ T hT (-1) 0 (by omega)
      have hmor2_zero : (DerivedCategory.homologyFunctor C (-1)).map h = 0 := by
        rw [← cancel_mono δneg, hcomp, zero_comp]
      have hmor1_zero : (DerivedCategory.homologyFunctor C (-1)).map g = 0 :=
        h1.eq_of_src _ _
      have hmor2_mono : Mono ((DerivedCategory.homologyFunctor C (-1)).map h) :=
        (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT (-1)).2 hmor1_zero
      rw [IsZero.iff_id_eq_zero]
      rw [← cancel_mono ((DerivedCategory.homologyFunctor C (-1)).map h)]
      simp [hmor2_zero]
    · have hK0 := hKvan n hn1 hn
      exact hex2.isZero_of_both_isZero h1 hK0
  -- Deduce `B_obj.IsGE 0` and `B_obj.IsLE 0`.
  have hBge : B_obj.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    exact hBvan i (ne_of_lt hi)
  have hBle : B_obj.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact hBvan i (ne_of_gt hi)
  -- Show `H^0(B_obj)` is in `P` using weak Serre closure under cokernels and extensions.
  have hB0P : P ((DerivedCategory.homologyFunctor C 0).obj B_obj) := by
    let δ0 := DerivedCategory.HomologySequence.δ T (-1) 0 (by omega)
    let f0 := (DerivedCategory.homologyFunctor C 0).map g
    let g0 := (DerivedCategory.homologyFunctor C 0).map h
    have hex1 := DerivedCategory.HomologySequence.exact₁ T hT (-1) 0 (by omega)
    have hex2 := DerivedCategory.HomologySequence.exact₂ T hT 0
    have hf0g0 : f0 ≫ g0 = 0 := by
      dsimp only [f0, g0]
      rw [← Functor.map_comp]
      have h12 : g ≫ h = 0 := Pretriangulated.comp_distTriang_mor_zero₁₂ T hT
      rw [h12, Functor.map_zero]
    have hδ1_zero : DerivedCategory.HomologySequence.δ T 0 1 (by omega) = 0 :=
      (hSingleVan 1 (by omega)).eq_of_tgt _ _
    have hg0_epi : Epi g0 :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT 0 1 (by omega)).2 hδ1_zero
    -- `cokernel δ0` is in `P`.
    have hCokerP : P (cokernel δ0) :=
      P.prop_cokernel δ0 (hKqc (-1)) hSingle0
    -- Factor `f0` through `cokernel.π δ0` to get `ι : cokernel δ0 ⟶ H^0(B_obj)`.
    let ι : cokernel δ0 ⟶ (DerivedCategory.homologyFunctor C 0).obj B_obj :=
      cokernel.desc δ0 f0 (DerivedCategory.HomologySequence.δ_comp T hT (-1) 0 (by omega))
    have hι_comp : cokernel.π δ0 ≫ ι = f0 := cokernel.π_desc _ _ _
    have hι_mono : Mono ι := hex1.mono_cokernelDesc
    have hιg0 : ι ≫ g0 = 0 := by
      rw [← cancel_epi (cokernel.π δ0), ← Category.assoc, hι_comp, comp_zero]
      exact hf0g0
    let S₁ : ShortComplex C := ShortComplex.mk f0 g0 hf0g0
    let S₂ : ShortComplex C := ShortComplex.mk ι g0 hιg0
    let ψ : S₁ ⟶ S₂ :=
      { τ₁ := cokernel.π δ0
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := by dsimp [S₁, S₂]; rw [Category.comp_id, hι_comp]
        comm₂₃ := by dsimp [S₁, S₂]; rw [Category.id_comp, Category.comp_id] }
    have hSES : S₂.ShortExact :=
      { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp hex2
        mono_f := hι_mono
        epi_g := hg0_epi }
    exact hExt.prop_X₂_of_shortExact hSES hCokerP (hKqc 0)
  -- Identify `B_obj ≅ (singleFunctor C 0).obj B` with `P B`.
  obtain ⟨B, ⟨eB⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE B_obj 0
  have hBP : P B :=
    P.prop_of_iso
      (((DerivedCategory.homologyFunctor C 0).mapIso eB ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app B))
      hB0P
  -- Lift `g ≫ eB.hom : single(0)(I) ⟶ single(0)(B)` to `f : I ⟶ B` via fullness of `singleFunctor`.
  let g' : (DerivedCategory.singleFunctor C 0).obj I ⟶ (DerivedCategory.singleFunctor C 0).obj B :=
    g ≫ eB.hom
  obtain ⟨f, hf⟩ := (DerivedCategory.singleFunctor C 0).map_surjective g'
  -- Build the two-term cochain complex `D = mappingCone (single 0 f)`.
  let sf := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map f
  let D : CochainComplex C ℤ := CochainComplex.mappingCone sf
  -- Verify that `D` is strictly concentrated in `[-1, 0]` and every term is in `P`.
  have hDterm : ∀ j : ℤ, P (D.X j) := by
    intro j
    let eX : D.X j ≅ (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj I).X (j + 1)) ⊞
        (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj B).X j) :=
      HomologicalComplex.homotopyCofiber.XIsoBiprod sf j (j + 1) rfl
    have h1 : P (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj I).X (j + 1)) := by
      by_cases hj : j + 1 = 0
      · rw [hj]
        exact P.prop_of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 I).symm hI
      · exact hPzero (HomologicalComplex.isZero_single_obj_X _ 0 I (j + 1) hj)
    have h2 : P (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj B).X j) := by
      by_cases hj : j = 0
      · subst hj
        exact P.prop_of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).symm hBP
      · exact hPzero (HomologicalComplex.isZero_single_obj_X _ 0 B j hj)
    exact P.prop_of_iso eX.symm (hBiprod h1 h2)
  have hDge : D.IsStrictlyGE (-1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro j hj
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨HomologicalComplex.isZero_single_obj_X _ 0 I (j + 1) (by omega),
      HomologicalComplex.isZero_single_obj_X _ 0 B j (by omega)⟩
  have hDle : D.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro j hj
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨HomologicalComplex.isZero_single_obj_X _ 0 I (j + 1) (by omega),
      HomologicalComplex.isZero_single_obj_X _ 0 B j (by omega)⟩
  -- Compare the mapping cone distinguished triangle with `T` to obtain `Q.obj D ≅ K`.
  let Tcone := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle sf)
  have hTcone : Tcone ∈ distTriang (DerivedCategory C) :=
    DerivedCategory.mappingCone_triangle_distinguished sf
  have hcomm : Tcone.mor₁ ≫ eB.inv = 𝟙 _ ≫ T.mor₁ := by
    change DerivedCategory.Q.map sf ≫ eB.inv = 𝟙 _ ≫ g
    rw [Category.id_comp, DerivedCategory.Q_map_single_map, hf]
    simp [g']
  obtain ⟨c, hc2, hc3⟩ :=
    Pretriangulated.complete_distinguished_triangle_morphism Tcone T hTcone hT
      (𝟙 ((DerivedCategory.singleFunctor C 0).obj I)) eB.inv hcomm
  let φ : Tcone ⟶ T := Triangle.homMk _ _ (𝟙 _) eB.inv c hcomm hc2 hc3
  have hc_iso : IsIso c :=
    Pretriangulated.isIso₃_of_isIso₁₂ φ hTcone hT
      (show IsIso (𝟙 _) from inferInstance) (show IsIso eB.inv from inferInstance)
  exact ⟨D, hDterm, hDge, hDle, ⟨asIso c⟩⟩

end HodgeAtoms
