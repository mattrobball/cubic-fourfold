module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Topology.Sheaves.Sheaf

@[expose] public section

open CategoryTheory Category Limits Opposite TopologicalSpace

universe u v w

namespace HodgeAtoms

variable (X : TopCat.{u}) (A : Type v) (U : A → TopologicalSpace.Opens X)

local notation "J" => Opens.grothendieckTopology X

/-- The canonical restrictions to the onefold intersections, followed by the native total
complex inclusion, obey the cochain-map equation. This is the sole proof obligation left open in
this draft; the component maps are defined by the local `c` in the statement. -/
@[blueprint
  "def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.restriction_augmentation.restriction_family_is_a_cochain_map"]
theorem restrictionAugmentationFamilyIsACochainMap
    (I : CochainComplex (CategoryTheory.Sheaf J AddCommGrpCat.{max v w}) ℕ) :
    letI : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) := {
      π := fun ⟨p, q⟩ => p + q
      ε₁ := fun _ => 1
      ε₂ := fun ⟨p, _⟩ => (-1 : ℤˣ) ^ p
      rel₁ := by
        intro p p' h q
        change p + 1 = p' at h
        change p + q + 1 = p' + q
        omega
      rel₂ := by
        intro p q q' h
        change q + 1 = q' at h
        change p + q + 1 = p + q'
        omega
      ε₂_ε₁ h₁ _ := by
        dsimp [ComplexShape.up] at h₁
        subst_vars
        simp [pow_succ] };
    let P := CategoryTheory.sheafToPresheaf J AddCommGrpCat.{max v w}
    letI : (P ⋙ CategoryTheory.cechComplexFunctor U).PreservesZeroMorphisms := {
      map_zero F G := by
        change (CategoryTheory.cechComplexFunctor U).map
          (P.map (0 : F ⟶ G)) = 0
        apply HomologicalComplex.hom_ext
        intro n
        apply Limits.Pi.hom_ext
        intro t
        simp only [CategoryTheory.cechComplexFunctor,
          CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor]
        change (Limits.Pi.map (fun i => (0 : _ ⟶ _)) ≫ Limits.Pi.π _ t) = _
        rw [Limits.Pi.map_π]
        simp
        exact zero_comp.symm };
    let S := (((CategoryTheory.sheafSections J AddCommGrpCat.{max v w}).obj (op ⊤)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I
    let K₀ : HomologicalComplex₂ AddCommGrpCat.{max v w} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
      ((P ⋙ CategoryTheory.cechComplexFunctor U).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I
    let K := K₀.flip
    let T := K.total (ComplexShape.up ℕ)
    let c := fun q =>
      (Limits.Pi.lift fun t : Fin 1 → A =>
        (P.obj (I.X q)).map
          (homOfLE (show (∏ᶜ fun j : Fin 1 => U (t j)) ≤ ⊤ from le_top)).op) ≫
      K.ιTotal (ComplexShape.up ℕ) 0 q q (by
        change 0 + q = q
        exact Nat.zero_add q)
    ∀ i j : ℕ, (ComplexShape.up ℕ).Rel i j →
      c i ≫ T.d i j = S.d i j ≫ c j := by
  let : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) := {
    π := fun ⟨p, q⟩ => p + q
    ε₁ := fun _ => 1
    ε₂ := fun ⟨p, _⟩ => (-1 : ℤˣ) ^ p
    rel₁ := by
      intro p p' h q
      change p + 1 = p' at h
      change p + q + 1 = p' + q
      omega
    rel₂ := by
      intro p q q' h
      change q + 1 = q' at h
      change p + q + 1 = p + q'
      omega
    ε₂_ε₁ h₁ _ := by
      dsimp [ComplexShape.up] at h₁
      subst_vars
      simp [pow_succ] }
  intro P S K₀ K T c i j hij
  let r : ∀ q, (P.obj (I.X q)).obj (op ⊤) ⟶ (K.X 0).X q := fun q =>
    Limits.Pi.lift fun t : Fin 1 → A =>
      (P.obj (I.X q)).map
        (homOfLE (show (∏ᶜ fun j : Fin 1 => U (t j)) ≤ ⊤ from le_top)).op
  have hc : ∀ q, c q = r q ≫ K.ιTotal (ComplexShape.up ℕ) 0 q q (by
        change 0 + q = q
        exact Nat.zero_add q) := fun q => rfl
  have hj : (ComplexShape.up ℕ).Rel 0 1 := rfl
  have h1 : i + 1 = j := hij
  have hd₁ : r i ≫ (K.d 0 1).f i = 0 := by
    have hd : (K.d 0 1).f i = ((cechComplexFunctor U).obj (P.obj (I.X i))).d 0 1 := rfl
    rw [hd]
    let Y := (CategoryTheory.Limits.FormalCoproduct.cosimplicialObjectFunctor
      (CategoryTheory.Limits.FormalCoproduct.mk _ U).cech).obj (P.obj (I.X i))
    have hdd : ((cechComplexFunctor U).obj (P.obj (I.X i))).d 0 1 = Y.δ 0 - Y.δ 1 := by
      refine (CochainComplex.of_d (fun n => Y.obj (SimplexCategory.mk n))
        (AlgebraicTopology.AlternatingCofaceMapComplex.objD Y) 0).trans ?_
      simp only [AlgebraicTopology.AlternatingCofaceMapComplex.objD, ]
      simp
      exact (sub_eq_add_neg _ _).symm
    let r0 : (P.obj (I.X i)).obj (op ⊤) ⟶ Y.obj (SimplexCategory.mk 0) := r i
    have key : r0 ≫ (Y.δ 0 - Y.δ 1) = 0 := by
      rw [Preadditive.comp_sub, sub_eq_zero]
      apply Limits.Pi.hom_ext
      intro t
      simp [Y, CategoryTheory.CosimplicialObject.δ]
      erw [Category.assoc, Category.assoc, Limits.limit.lift_π, Limits.limit.lift_π]
      simp only [r0, r]
      erw [Limits.limit.lift_π_assoc, Limits.limit.lift_π_assoc]
      erw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (Subsingleton.elim _ _)
    rw [hdd]
    exact key
  have hd₂ : r i ≫ (K.X 0).d i j = S.d i j ≫ r j := by
    apply Limits.Pi.hom_ext
    intro t
    have hd : (K.X 0).d i j = ((cechComplexFunctor U).map (P.map (I.d i j))).f 0 := rfl
    rw [hd]
    simp only [r, S, cechComplexFunctor,
      CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor]
    simp
    erw [Category.assoc, Category.assoc, Limits.Pi.map_π, Limits.limit.lift_π_assoc,
      Limits.limit.lift_π]
    exact (I.d i j).hom.naturality _
    
  rw [hc, hc, Category.assoc,
    show T.d i j = K.D₁ (ComplexShape.up ℕ) i j + K.D₂ (ComplexShape.up ℕ) i j from rfl,
    Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂, K.d₁_eq (ComplexShape.up ℕ) hj i j (by change 1 + i = j; omega),
    K.d₂_eq (ComplexShape.up ℕ) 0 hij j (by change 0 + j = j; omega)]
  have e₁ : (ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, i) = 1 := rfl
  have e₂ : (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, i) = 1 :=
    pow_zero _
  rw [e₁, e₂, one_smul, one_smul, Preadditive.comp_add, reassoc_of% hd₁,
    zero_comp, zero_add, reassoc_of% hd₂]

/-- The Čech restriction augmentation cochain morphism with its degreewise component fixed to
the canonical restriction family followed by Mathlib's native total-complex summand inclusion. -/
@[blueprint
  "def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.restriction_augmentation"]
noncomputable def restrictionAugmentation (I : CochainComplex (CategoryTheory.Sheaf J AddCommGrpCat.{max v w}) ℕ) :
    letI : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) := {
      π := fun ⟨p, q⟩ => p + q
      ε₁ := fun _ => 1
      ε₂ := fun ⟨p, _⟩ => (-1 : ℤˣ) ^ p
      rel₁ := by
        intro p p' h q
        change p + 1 = p' at h
        change p + q + 1 = p' + q
        omega
      rel₂ := by
        intro p q q' h
        change q + 1 = q' at h
        change p + q + 1 = p + q'
        omega
      ε₂_ε₁ h₁ _ := by
        dsimp [ComplexShape.up] at h₁
        subst_vars
        simp [pow_succ] };
    let P := CategoryTheory.sheafToPresheaf J AddCommGrpCat.{max v w}
    letI : (P ⋙ CategoryTheory.cechComplexFunctor U).PreservesZeroMorphisms := {
      map_zero F G := by
        change (CategoryTheory.cechComplexFunctor U).map
          (P.map (0 : F ⟶ G)) = 0
        apply HomologicalComplex.hom_ext
        intro n
        apply Limits.Pi.hom_ext
        intro t
        simp only [CategoryTheory.cechComplexFunctor,
          CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor]
        change (Limits.Pi.map (fun i => (0 : _ ⟶ _)) ≫ Limits.Pi.π _ t) = _
        rw [Limits.Pi.map_π]
        simp
        exact zero_comp.symm };
    (((CategoryTheory.sheafSections J AddCommGrpCat.{max v w}).obj (op ⊤)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I ⟶
    let K₀ : HomologicalComplex₂ AddCommGrpCat.{max v w} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
      ((P ⋙ CategoryTheory.cechComplexFunctor U).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I
    (K₀.flip).total (ComplexShape.up ℕ) := by
  letI : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) := {
    π := fun ⟨p, q⟩ => p + q
    ε₁ := fun _ => 1
    ε₂ := fun ⟨p, _⟩ => (-1 : ℤˣ) ^ p
    rel₁ := by
      intro p p' h q
      change p + 1 = p' at h
      change p + q + 1 = p' + q
      omega
    rel₂ := by
      intro p q q' h
      change q + 1 = q' at h
      change p + q + 1 = p + q'
      omega
    ε₂_ε₁ h₁ _ := by
      dsimp [ComplexShape.up] at h₁
      subst_vars
      simp [pow_succ] }
  let P := CategoryTheory.sheafToPresheaf J AddCommGrpCat.{max v w}
  letI : (P ⋙ CategoryTheory.cechComplexFunctor U).PreservesZeroMorphisms := {
    map_zero F G := by
      change (CategoryTheory.cechComplexFunctor U).map
        (P.map (0 : F ⟶ G)) = 0
      apply HomologicalComplex.hom_ext
      intro n
      apply Limits.Pi.hom_ext
      intro t
      simp only [CategoryTheory.cechComplexFunctor,
        CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor]
      change (Limits.Pi.map (fun i => (0 : _ ⟶ _)) ≫ Limits.Pi.π _ t) = _
      rw [Limits.Pi.map_π]
      simp
      exact zero_comp.symm }
  let K₀ : HomologicalComplex₂ AddCommGrpCat.{max v w} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    ((P ⋙ CategoryTheory.cechComplexFunctor U).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I
  let K := K₀.flip
  let c := fun q =>
    (Limits.Pi.lift fun t : Fin 1 → A =>
      (P.obj (I.X q)).map
        (homOfLE (show (∏ᶜ fun j : Fin 1 => U (t j)) ≤ ⊤ from le_top)).op) ≫
      K.ιTotal (ComplexShape.up ℕ) 0 q q (by
        change 0 + q = q
        exact Nat.zero_add q)
  refine { f := c, comm' := ?_ }
  intro i j hij
  exact restrictionAugmentationFamilyIsACochainMap X A U I i j hij

end HodgeAtoms
