module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree

/-!
# Cohomology of the dual of a morphism

If `f : A ⟶ B` is an isomorphism on `H⁰` and an epimorphism on `H⁻¹` between complexes with no
positive cohomology, then the map of duals `B^∨ ⟶ A^∨` is an isomorphism on `H⁰` and a
monomorphism on `H¹`.  The duality is used only through the adjunction
`Hom(Y, X^∨) ≃ Hom(X, Y^∨)` and the bound `Y ≤ n → Y^∨ ≥ -n`; it need not be triangulated.
-/

public section

open CategoryTheory Limits Pretriangulated Opposite MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- In a closed braided monoidal category, the dual `[-, 𝟙]` is adjoint to itself on the right. -/
theorem exists_dualHom_equiv {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    [MonoidalClosed D] :
    ∃ e : ∀ X Y : D, (Y ⟶ ((internalHom.flip).obj (𝟙_ D)).obj (op X)) ≃
        (X ⟶ ((internalHom.flip).obj (𝟙_ D)).obj (op Y)),
      ∀ {X X' Y : D} (g : X ⟶ X') (φ : Y ⟶ ((internalHom.flip).obj (𝟙_ D)).obj (op X')),
        e X Y (φ ≫ ((internalHom.flip).obj (𝟙_ D)).map g.op) = g ≫ e X' Y φ := by
  refine ⟨fun X Y => ((ihom.adjunction X).homEquiv Y (𝟙_ D)).symm.trans
    (((β_ Y X).symm.homCongr (Iso.refl (𝟙_ D))).trans ((ihom.adjunction Y).homEquiv X (𝟙_ D))),
    fun {X X' Y} g φ => ?_⟩
  have h : uncurry (φ ≫ ((internalHom.flip).obj (𝟙_ D)).map g.op) = g ▷ Y ≫ uncurry φ :=
    uncurry_pre_app (𝟙_ D) φ g
  change curry ((β_ Y X).hom ≫ uncurry (φ ≫ ((internalHom.flip).obj (𝟙_ D)).map g.op) ≫
      𝟙 (𝟙_ D)) = g ≫ curry ((β_ Y X').hom ≫ uncurry φ ≫ 𝟙 (𝟙_ D))
  rw [Category.comp_id, Category.comp_id, h, ← curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc]

/-- Two closed structures on a monoidal category give isomorphic duals. -/
theorem nonempty_iso_dualHom_of_monoidalClosed {D : Type*} [Category* D] [MonoidalCategory D]
    (c₁ c₂ : MonoidalClosed D) (Y : D) :
    Nonempty ((letI := c₁; ((internalHom.flip).obj (𝟙_ D)).obj (op Y)) ≅
      (letI := c₂; ((internalHom.flip).obj (𝟙_ D)).obj (op Y))) :=
  ⟨((c₁.closed Y).adj.rightAdjointUniq (c₂.closed Y).adj).app (𝟙_ D)⟩

/-- Let `dual` be a contravariant functor with `Hom(Y, dual X) ≃ Hom(X, dual Y)` which sends
`D^{≤ n}` into `D^{≥ -n}`.  If the cone of `f` lies in `D^{≤ -2}`, then the fibre of `dual f` lies
in `D^{≥ 2}`. -/
theorem isGE_two_fibre_of_dualHom {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (t : Triangulated.TStructure D) (dual : Dᵒᵖ ⥤ D)
    (e : ∀ X Y : D, (Y ⟶ dual.obj (op X)) ≃ (X ⟶ dual.obj (op Y)))
    (he : ∀ {X X' Y : D} (g : X ⟶ X') (φ : Y ⟶ dual.obj (op X')),
      e X Y (φ ≫ dual.map g.op) = g ≫ e X' Y φ)
    (hbound : ∀ (n : ℤ) (Y : D), t.IsLE Y n → t.IsGE (dual.obj (op Y)) (-n))
    {A B C : D} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang D) (hC : t.IsLE C (-2))
    {K : D} (a : K ⟶ dual.obj (op B)) (c : dual.obj (op A) ⟶ K⟦(1 : ℤ)⟧)
    (hS : Triangle.mk a (dual.map f.op) c ∈ distTriang D) :
    t.IsGE K 2 := by
  have inj : ∀ (Y : D), t.IsLE Y 1 → ∀ φ₁ φ₂ : Y ⟶ dual.obj (op B),
      φ₁ ≫ dual.map f.op = φ₂ ≫ dual.map f.op → φ₁ = φ₂ := by
    intro Y hY φ₁ φ₂ hφ
    apply (e B Y).injective
    have h1 : f ≫ e B Y φ₁ = f ≫ e B Y φ₂ := by rw [← he, ← he, hφ]
    have h2 : f ≫ (e B Y φ₁ - e B Y φ₂) = 0 := by
      rw [Preadditive.comp_sub, h1, sub_self]
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hT (e B Y φ₁ - e B Y φ₂) h2
    have hk0 : k = 0 :=
      t.zero_of_isLE_of_isGE k (-2) (-1) (by omega) hC (hbound 1 Y hY)
    rw [hk0] at hk
    exact sub_eq_zero.1 (hk.trans comp_zero)
  have surj : ∀ (Y : D), t.IsLE Y 0 → ∀ ψ : Y ⟶ dual.obj (op A),
      ∃ ρ : Y ⟶ dual.obj (op B), ρ ≫ dual.map f.op = ψ := by
    intro Y hY ψ
    have hY' : t.IsGE (dual.obj (op Y)) 0 := by simpa using hbound 0 Y hY
    have hC' : t.IsLE (C⟦(-1 : ℤ)⟧) (-1) := by
      have := hC
      exact t.isLE_shift C (-2) (-1) (-1) (by omega)
    have h0 : (Triangle.mk f g h).invRotate.mor₁ ≫ e A Y ψ = 0 :=
      t.zero_of_isLE_of_isGE _ (-1) 0 (by omega) hC' hY'
    obtain ⟨χ, hχ⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (e A Y ψ) h0
    refine ⟨(e B Y).symm χ, (e A Y).injective ?_⟩
    rw [he, Equiv.apply_symm_apply]
    exact hχ.symm
  refine (t.isGE_iff_orthogonal 1 2 (by omega) K).2 fun Y φ hY => ?_
  have h1 : φ ≫ a = 0 := by
    refine inj Y hY _ _ ?_
    have h0 : a ≫ dual.map f.op = 0 := comp_distTriang_mor_zero₁₂ _ hS
    rw [Category.assoc, h0, comp_zero, zero_comp]
  have h2 : (shiftFunctor D (1 : ℤ)).map φ ≫ (shiftFunctor D (1 : ℤ)).map a = 0 := by
    rw [← Functor.map_comp, h1, Functor.map_zero]
  obtain ⟨χ, hχ⟩ := Triangle.coyoneda_exact₁ _ hS ((shiftFunctor D (1 : ℤ)).map φ) h2
  have hY1 : t.IsLE (Y⟦(1 : ℤ)⟧) 0 := by
    have := hY
    exact t.isLE_shift Y 1 1 0 (by omega)
  obtain ⟨ρ, hρ⟩ := surj _ hY1 χ
  have h3 : (shiftFunctor D (1 : ℤ)).map φ = 0 := by
    have h0 : dual.map f.op ≫ c = 0 := comp_distTriang_mor_zero₂₃ _ hS
    calc (shiftFunctor D (1 : ℤ)).map φ = χ ≫ c := hχ
      _ = (ρ ≫ dual.map f.op) ≫ c := by rw [hρ]
      _ = 0 := by rw [Category.assoc, h0, comp_zero]
  exact (shiftFunctor D (1 : ℤ)).map_injective (by rw [h3, Functor.map_zero])

/-- The cone of a map which is an isomorphism on `H⁰` and an epimorphism on `H⁻¹`, between
objects without positive cohomology, lies in `D^{≤ -2}`. -/
theorem isLE_neg_two_cone {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A B Z : DerivedCategory C} (f : A ⟶ B) (g : B ⟶ Z) (h : Z ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory C))
    (hA : ∀ i : ℤ, 0 < i → IsZero ((DerivedCategory.homologyFunctor C i).obj A))
    (hB : ∀ i : ℤ, 0 < i → IsZero ((DerivedCategory.homologyFunctor C i).obj B))
    (h0 : IsIso ((DerivedCategory.homologyFunctor C 0).map f))
    (h1 : Epi ((DerivedCategory.homologyFunctor C (-1)).map f)) :
    Z.IsLE (-2) := by
  refine (DerivedCategory.isLE_iff Z (-2)).2 fun i hi => ?_
  have hg : (DerivedCategory.homologyFunctor C i).map g = 0 := by
    rcases lt_or_ge 0 i with hi0 | hi0
    · exact (hB i hi0).eq_of_src _ _
    · have hepi : Epi ((DerivedCategory.homologyFunctor C i).map f) := by
        obtain rfl | rfl : i = 0 ∨ i = -1 := by omega
        · have := h0
          infer_instance
        · exact h1
      exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT i).1 hepi
  have hδ : DerivedCategory.HomologySequence.δ (Triangle.mk f g h) i (i + 1) rfl = 0 := by
    rcases lt_or_ge i 0 with hi0 | hi0
    · obtain rfl : i = -1 := by omega
      have := h0
      have hmono : Mono ((DerivedCategory.homologyFunctor C (-1 + 1)).map f) := by
        change Mono ((DerivedCategory.homologyFunctor C 0).map f)
        infer_instance
      exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT
        (-1) (-1 + 1) rfl).1 hmono
    · exact (hA (i + 1) (by omega)).eq_of_tgt _ _
  exact (DerivedCategory.HomologySequence.exact₃ _ hT i (i + 1) rfl).isZero_X₂ hg hδ

/-- An exact functor turns a map whose fibre lies in `D^{≥ 2}` into a map which is an isomorphism
on `H⁰` and a monomorphism on `H¹`. -/
theorem isIso_mono_homology_of_isGE_two_fibre {C₁ C₂ : Type*} [Category* C₁] [Abelian C₁]
    [Category* C₂] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (Φ : C₁ ⥤ C₂) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    {K P Q : DerivedCategory C₁} (a : K ⟶ P) (d : P ⟶ Q) (c : Q ⟶ K⟦(1 : ℤ)⟧)
    (hS : Triangle.mk a d c ∈ distTriang (DerivedCategory C₁)) (hK : K.IsGE 2) :
    IsIso ((DerivedCategory.homologyFunctor C₂ 0).map (Φ.mapDerivedCategory.map d)) ∧
      Mono ((DerivedCategory.homologyFunctor C₂ 1).map (Φ.mapDerivedCategory.map d)) := by
  have hT := Φ.mapDerivedCategory.map_distinguished _ hS
  have hz : ∀ i : ℤ, i < 2 →
      IsZero ((DerivedCategory.homologyFunctor C₂ i).obj (Φ.mapDerivedCategory.obj K)) :=
    fun i hi => Stacks.CategoryTheory.Functor.isZero_homologyFunctor_mapDerivedCategory_obj
      Φ K i ((DerivedCategory.isGE_iff K 2).1 hK i hi)
  have hmono : ∀ i : ℤ, i < 2 →
      Mono ((DerivedCategory.homologyFunctor C₂ i).map (Φ.mapDerivedCategory.map d)) :=
    fun i hi => (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT i).2
      ((hz i hi).eq_of_src _ _)
  have hepi : Epi ((DerivedCategory.homologyFunctor C₂ 0).map (Φ.mapDerivedCategory.map d)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT 0 1 (by omega)).2
      ((hz 1 (by omega)).eq_of_tgt _ _)
  have := hmono 0 (by omega)
  exact ⟨isIso_of_mono_of_epi _, hmono 1 (by omega)⟩

/-- The dual of a map which is an isomorphism on `H⁰` and an epimorphism on `H⁻¹` is, after any
exact functor, an isomorphism on `H⁰` and a monomorphism on `H¹`.  Here the dual is `L` followed
by the internal Hom into the unit. -/
theorem isIso_mono_homology_dualHom_map {C₀ C₁ C₂ : Type*} [Category* C₀] [Abelian C₀]
    [Category* C₁] [Abelian C₁] [Category* C₂] [Abelian C₂] [HasDerivedCategory C₀]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    [MonoidalCategory (DerivedCategory C₁)] [BraidedCategory (DerivedCategory C₁)]
    [MonoidalClosed (DerivedCategory C₁)]
    (L : DerivedCategory C₀ ⥤ DerivedCategory C₁) [L.CommShift ℤ] [L.IsTriangulated]
    (hL : ∀ (n : ℤ) (X : DerivedCategory C₀), X.IsLE n → (L.obj X).IsLE n)
    (hbound : ∀ (n : ℤ) (Y : DerivedCategory C₁), Y.IsLE n →
      (((internalHom.flip).obj (𝟙_ (DerivedCategory C₁))).obj (op Y)).IsGE (-n))
    (Φ : C₁ ⥤ C₂) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    {A B : DerivedCategory C₀} (f : A ⟶ B)
    (hA : ∀ i : ℤ, 0 < i → IsZero ((DerivedCategory.homologyFunctor C₀ i).obj A))
    (hB : ∀ i : ℤ, 0 < i → IsZero ((DerivedCategory.homologyFunctor C₀ i).obj B))
    (h0 : IsIso ((DerivedCategory.homologyFunctor C₀ 0).map f))
    (h1 : Epi ((DerivedCategory.homologyFunctor C₀ (-1)).map f)) :
    IsIso ((DerivedCategory.homologyFunctor C₂ 0).map (Φ.mapDerivedCategory.map
        ((L.op ⋙ (internalHom.flip).obj (𝟙_ (DerivedCategory C₁))).map f.op))) ∧
      Mono ((DerivedCategory.homologyFunctor C₂ 1).map (Φ.mapDerivedCategory.map
        ((L.op ⋙ (internalHom.flip).obj (𝟙_ (DerivedCategory C₁))).map f.op))) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hZ : Z.IsLE (-2) := isLE_neg_two_cone f g h hT hA hB h0 h1
  have hLT := L.map_distinguished _ hT
  obtain ⟨e, he⟩ := exists_dualHom_equiv (D := DerivedCategory C₁)
  obtain ⟨K, a, c, hS⟩ := distinguished_cocone_triangle₁
    (((internalHom.flip).obj (𝟙_ (DerivedCategory C₁))).map (L.map f).op)
  have hK : K.IsGE 2 :=
    isGE_two_fibre_of_dualHom DerivedCategory.TStructure.t
      ((internalHom.flip).obj (𝟙_ (DerivedCategory C₁))) e he hbound
      (L.map f) (L.map g) (L.map h ≫ (L.commShiftIso (1 : ℤ)).hom.app A) hLT (hL _ _ hZ) a c hS
  exact isIso_mono_homology_of_isGE_two_fibre Φ a _ c hS hK

end HodgeAtoms
