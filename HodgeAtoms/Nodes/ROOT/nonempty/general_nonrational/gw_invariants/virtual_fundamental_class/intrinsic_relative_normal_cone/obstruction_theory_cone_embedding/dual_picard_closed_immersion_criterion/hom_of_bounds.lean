module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import StacksFrontier.Algebra.Homology.DerivedCategory.CanonicalDeltaFunctor

/-!
# Maps between bounded derived objects are detected by a single cohomology

Let `A` be an abelian category with a derived category, let `n : ℤ`, and let
`X Y : DerivedCategory A` with `X` in `D^{≤ n}` and `Y` in `D^{≥ n}` for the
canonical t-structure. Then the map
`(X ⟶ Y) → Hom_A(H^n X, H^n Y)` given by `f ↦ (homologyFunctor A n).map f`
is bijective: every map on `n`-th cohomology comes from a unique map in the
derived category. The same bounds say `f = 0` if and only if `H^n f = 0`.

The proof truncates the source at `n` from above (`t.truncGEπ`) and the target at
`n` from below (`t.truncLEι`); both truncation maps become isomorphisms on `H^n`
(`isIso_homologyFunctor_truncGEπ`, `isIso_homologyFunctor_truncLEι`), the truncated
objects lie in the heart `D^{[n, n]}`, and on the heart the single-degree functor
is fully faithful (`exists_map_of_isLE_isGE`).
-/

public section

open CategoryTheory Limits Pretriangulated

namespace HodgeAtoms

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] (n : ℤ)

/-- The truncation map `X ⟶ τ_{≥ n} X` of an object in `D^{≤ n}` is an isomorphism
on `n`-th cohomology. -/
theorem isIso_homologyFunctor_truncGEπ {X : DerivedCategory A} [X.IsLE n] :
    IsIso ((DerivedCategory.homologyFunctor A n).map
      ((DerivedCategory.TStructure.t.truncGEπ n).app X)) := by
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished (n - 1) n (by omega) X
  have i1 : DerivedCategory.TStructure.t.IsLE
      ((DerivedCategory.TStructure.t.triangleLEGE (n - 1) n (by omega)).obj X).obj₁ (n - 1) :=
    inferInstanceAs (DerivedCategory.TStructure.t.IsLE
      ((DerivedCategory.TStructure.t.truncLE (n - 1)).obj X) (n - 1))
  let := i1
  have iso := Stacks.isIso_homology_mor₂ _ hT n
    (DerivedCategory.isZero_of_isLE _ (n - 1) n (by omega))
    (DerivedCategory.isZero_of_isLE _ (n - 1) (n + 1) (by omega))
  rwa [CategoryTheory.Triangulated.TStructure.triangleLEGE_obj_mor₂] at iso

/-- The truncation map `τ_{≤ n} Y ⟶ Y` of an object in `D^{≥ n}` is an isomorphism
on `n`-th cohomology. -/
theorem isIso_homologyFunctor_truncLEι {Y : DerivedCategory A} [Y.IsGE n] :
    IsIso ((DerivedCategory.homologyFunctor A n).map
      ((DerivedCategory.TStructure.t.truncLEι n).app Y)) := by
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished n (n + 1) (by omega) Y
  have j3 : DerivedCategory.TStructure.t.IsGE
      ((DerivedCategory.TStructure.t.triangleLEGE n (n + 1) (by omega)).obj Y).obj₃ (n + 1) :=
    inferInstanceAs (DerivedCategory.TStructure.t.IsGE
      ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj Y) (n + 1))
  let := j3
  have iso := Stacks.isIso_homology_mor₁ _ hT n
    (DerivedCategory.isZero_of_isGE _ (n + 1) n (by omega))
    (DerivedCategory.isZero_of_isGE _ (n + 1) (n - 1) (by omega))
  rwa [CategoryTheory.Triangulated.TStructure.triangleLEGE_obj_mor₁] at iso

/-- A map between two objects of `D^{[n, n]}` is detected by `n`-th cohomology:
every map on cohomology comes from a map in the derived category. -/
theorem exists_map_of_isLE_isGE {W W' : DerivedCategory A} [W.IsLE n] [W.IsGE n]
    [W'.IsLE n] [W'.IsGE n]
    (g : (DerivedCategory.homologyFunctor A n).obj W ⟶
      (DerivedCategory.homologyFunctor A n).obj W') :
    ∃ ĝ : W ⟶ W', (DerivedCategory.homologyFunctor A n).map ĝ = g := by
  obtain ⟨mx, ⟨ex⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE W n
  obtain ⟨my, ⟨ey⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE W' n
  let s := DerivedCategory.singleFunctorCompHomologyFunctorIso A n
  let Φ : (DerivedCategory.homologyFunctor A n).obj W ≅ mx :=
    (DerivedCategory.homologyFunctor A n).mapIso ex ≪≫ s.app mx
  let Ψ : (DerivedCategory.homologyFunctor A n).obj W' ≅ my :=
    (DerivedCategory.homologyFunctor A n).mapIso ey ≪≫ s.app my
  set h' := Φ.inv ≫ g ≫ Ψ.hom with hh'
  have h1 : (DerivedCategory.homologyFunctor A n).map
        ((DerivedCategory.singleFunctor A n).map h') =
      s.hom.app mx ≫ h' ≫ s.inv.app my := by
    have hNat := NatTrans.naturality s.hom h'
    rw [Functor.comp_map, Functor.id_map] at hNat
    calc (DerivedCategory.homologyFunctor A n).map ((DerivedCategory.singleFunctor A n).map h')
        = ((DerivedCategory.homologyFunctor A n).map
            ((DerivedCategory.singleFunctor A n).map h') ≫ s.hom.app my) ≫ s.inv.app my := by
          rw [Category.assoc, Iso.hom_inv_id_app]
          exact (Category.comp_id _).symm
      _ = (s.hom.app mx ≫ h') ≫ s.inv.app my := by rw [← hNat]
      _ = s.hom.app mx ≫ h' ≫ s.inv.app my := by rw [Category.assoc]
  have h2 : (DerivedCategory.homologyFunctor A n).map ex.hom =
      Φ.hom ≫ s.inv.app mx := by
    have e : Φ.hom = (DerivedCategory.homologyFunctor A n).map ex.hom ≫ s.hom.app mx := rfl
    rw [e, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have h3 : (DerivedCategory.homologyFunctor A n).map ey.inv =
      s.hom.app my ≫ Ψ.inv := by
    have e : Ψ.inv = s.inv.app my ≫ (DerivedCategory.homologyFunctor A n).map ey.inv := rfl
    rw [e, ← Category.assoc, Iso.hom_inv_id_app]
    exact (Category.id_comp _).symm
  refine ⟨ex.hom ≫ (DerivedCategory.singleFunctor A n).map h' ≫ ey.inv, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, h2, h1, h3, hh']
  have e1 : s.inv.app mx ≫ s.hom.app mx = 𝟙 mx := Iso.inv_hom_id_app s mx
  have e2 : s.inv.app my ≫ s.hom.app my = 𝟙 my := Iso.inv_hom_id_app s my
  have e3 : Φ.hom ≫ Φ.inv = 𝟙 _ := Iso.hom_inv_id Φ
  have e4 : Ψ.hom ≫ Ψ.inv = 𝟙 _ := Iso.hom_inv_id Ψ
  simp only [Category.assoc]
  calc Φ.hom ≫ s.inv.app mx ≫ s.hom.app mx ≫ Φ.inv ≫ g ≫ Ψ.hom ≫ s.inv.app my ≫
        s.hom.app my ≫ Ψ.inv
      = Φ.hom ≫ (s.inv.app mx ≫ s.hom.app mx) ≫ Φ.inv ≫ g ≫ Ψ.hom ≫
        (s.inv.app my ≫ s.hom.app my) ≫ Ψ.inv := by
        simp only [Category.assoc]
    _ = Φ.hom ≫ 𝟙 mx ≫ Φ.inv ≫ g ≫ Ψ.hom ≫ 𝟙 my ≫ Ψ.inv := by rw [e1, e2]
    _ = Φ.hom ≫ Φ.inv ≫ g ≫ Ψ.hom ≫ Ψ.inv := by
        simp only [Category.id_comp]
    _ = g := by simp

/-- For `X` in `D^{≤ n}` and `Y` in `D^{≥ n}`, the map
`(X ⟶ Y) → Hom_A(H^n X, H^n Y)` induced by `n`-th cohomology is bijective. -/
theorem hom_of_bounds_bijective {X Y : DerivedCategory A} [X.IsLE n] [Y.IsGE n] :
    Function.Bijective fun f : X ⟶ Y => (DerivedCategory.homologyFunctor A n).map f := by
  have hsub : ∀ k : X ⟶ Y, (DerivedCategory.homologyFunctor A n).map k = 0 → k = 0 :=
    fun k hk => Stacks.hom_eq_zero_of_isLE_isGE X Y n k hk
  refine ⟨fun f g hfg ↦ ?_, fun g ↦ ?_⟩
  · have hfg' : (DerivedCategory.homologyFunctor A n).map f =
        (DerivedCategory.homologyFunctor A n).map g := hfg
    have : (DerivedCategory.homologyFunctor A n).map (f - g) = 0 := by
      rw [Functor.map_sub, hfg', sub_self]
    have h := hsub (f - g) this
    rwa [sub_eq_zero] at h
  · have isoX := isIso_homologyFunctor_truncGEπ n (X := X)
    have isoY := isIso_homologyFunctor_truncLEι n (Y := Y)
    set pX : X ⟶ (DerivedCategory.TStructure.t.truncGE n).obj X :=
      (DerivedCategory.TStructure.t.truncGEπ n).app X with hpX
    set iY : (DerivedCategory.TStructure.t.truncLE n).obj Y ⟶ Y :=
      (DerivedCategory.TStructure.t.truncLEι n).app Y with hiY
    set gW := CategoryTheory.inv ((DerivedCategory.homologyFunctor A n).map pX) ≫ g ≫
      CategoryTheory.inv ((DerivedCategory.homologyFunctor A n).map iY) with hgW
    obtain ⟨ĝ, hĝ⟩ := exists_map_of_isLE_isGE n gW
      (W := (DerivedCategory.TStructure.t.truncGE n).obj X)
      (W' := (DerivedCategory.TStructure.t.truncLE n).obj Y)
    refine ⟨pX ≫ ĝ ≫ iY, ?_⟩
    show (DerivedCategory.homologyFunctor A n).map (pX ≫ ĝ ≫ iY) = g
    rw [Functor.map_comp, Functor.map_comp, hĝ, hgW]
    simp only [Category.assoc]
    calc (DerivedCategory.homologyFunctor A n).map pX ≫ CategoryTheory.inv ((DerivedCategory.homologyFunctor A n).map pX) ≫ g ≫ CategoryTheory.inv ((DerivedCategory.homologyFunctor A n).map iY) ≫ (DerivedCategory.homologyFunctor A n).map iY
      = ((DerivedCategory.homologyFunctor A n).map pX ≫ CategoryTheory.inv ((DerivedCategory.homologyFunctor A n).map pX)) ≫ g ≫
        (CategoryTheory.inv ((DerivedCategory.homologyFunctor A n).map iY) ≫ (DerivedCategory.homologyFunctor A n).map iY) := by
          simp only [Category.assoc]
      _ = g := by
          simp only [IsIso.hom_inv_id ((DerivedCategory.homologyFunctor A n).map pX),
            IsIso.inv_hom_id ((DerivedCategory.homologyFunctor A n).map iY),
            Category.id_comp, Category.comp_id]

/-- For `X` in `D^{≤ n}` and `Y` in `D^{≥ n}`, a morphism
`f : X ⟶ Y` vanishes if and only if `n`-th cohomology vanishes on it. -/
theorem hom_of_bounds_eq_zero_iff {X Y : DerivedCategory A} [X.IsLE n] [Y.IsGE n]
    {f : X ⟶ Y} : (DerivedCategory.homologyFunctor A n).map f = 0 ↔ f = 0 := by
  constructor
  · exact Stacks.hom_eq_zero_of_isLE_isGE X Y n f
  · rintro rfl
    simp

/-- The map on morphism sets given by `n`-th cohomology is natural in both
arguments: precomposing with `f : X' ⟶ X` and postcomposing with `h : Y ⟶ Y'`
commutes with taking `n`-th cohomology. -/
theorem hom_of_bounds_natural {X' X Y Y' : DerivedCategory A} (f : X' ⟶ X) (h : Y ⟶ Y')
    {g : X ⟶ Y} :
    (DerivedCategory.homologyFunctor A n).map (f ≫ g ≫ h) =
      (DerivedCategory.homologyFunctor A n).map f ≫
        (DerivedCategory.homologyFunctor A n).map g ≫
          (DerivedCategory.homologyFunctor A n).map h := by
  rw [Functor.map_comp, Functor.map_comp]

end HodgeAtoms
