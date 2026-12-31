module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_images
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.dual_weight_support

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Dualizing the normal splitting yields a splitting of the conormal bundle via evaluation. -/
theorem bigJFixed_dual_splitting {D : Scheme.{0}} {J : Type*} [Fintype J]
    (C : FiniteLocallyFreeSheaf D) (V : J → FiniteLocallyFreeSheaf D)
    (v : ∀ j, (V j).obj ⟶ (FiniteLocallyFreeSheaf.dual C).obj)
    (p : ∀ j, (FiniteLocallyFreeSheaf.dual C).obj ⟶ (V j).obj)
    (hs : ∀ j, v j ≫ p j = 𝟙 _) (ht : ∑ j, p j ≫ v j = 𝟙 _)
    (ho : ∀ j k, j ≠ k → v j ≫ p k = 0) :
    let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
      (pre (v j)).app (𝟙_ D.Modules)
    ∃ m : ∀ j, (FiniteLocallyFreeSheaf.dual (V j)).obj ⟶ C.obj,
      (∀ j, m j ≫ r j = 𝟙 _) ∧ (∑ j, r j ≫ m j = 𝟙 _) ∧
      (∀ j k, j ≠ k → m j ≫ r k = 0) := by
  have hd_comp : ∀ {X Y Z : D.Modules} (f : X ⟶ Y) (g : Y ⟶ Z),
      (pre (f ≫ g)).app (𝟙_ D.Modules) =
        (pre g).app (𝟙_ D.Modules) ≫ (pre f).app (𝟙_ D.Modules) := by
    intro X Y Z f g
    rw [MonoidalClosed.pre_map, CategoryTheory.NatTrans.comp_app]
  have hd_id : ∀ {X : D.Modules}, (pre (𝟙 X)).app (𝟙_ D.Modules) = 𝟙 _ := by
    intro X
    rw [MonoidalClosed.pre_id, CategoryTheory.NatTrans.id_app]
  have hd_zero : ∀ {X Y : D.Modules}, (pre (0 : X ⟶ Y)).app (𝟙_ D.Modules) = 0 := by
    intro X Y
    have h := pre_add_app_unit (0 : X ⟶ Y) (0 : X ⟶ Y)
    simp only [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hd_sum : ∀ {X Y : D.Modules} (s : Finset J) (f : J → (X ⟶ Y)),
      (pre (∑ i ∈ s, f i)).app (𝟙_ D.Modules) =
        ∑ i ∈ s, (pre (f i)).app (𝟙_ D.Modules) := by
    intro X Y s f
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact hd_zero
    | insert a s ha ih => simp only [Finset.sum_insert ha, pre_add_app_unit, ih]
  have hev1 : (FiniteLocallyFreeSheaf.evalIso C).inv.hom ≫
      (FiniteLocallyFreeSheaf.evalIso C).hom.hom =
      𝟙 (FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual C)).obj := by
    have h2 := congrArg (fun f => f.hom) (FiniteLocallyFreeSheaf.evalIso C).inv_hom_id
    rw [ObjectProperty.FullSubcategory.comp_hom] at h2
    exact h2
  have hev2 : (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
      (FiniteLocallyFreeSheaf.evalIso C).inv.hom = 𝟙 C.obj := by
    have h2 := congrArg (fun f => f.hom) (FiniteLocallyFreeSheaf.evalIso C).hom_inv_id
    rw [ObjectProperty.FullSubcategory.comp_hom] at h2
    exact h2
  refine ⟨fun j => (pre (p j)).app (𝟙_ D.Modules) ≫
    (FiniteLocallyFreeSheaf.evalIso C).inv.hom, ?_, ?_, ?_⟩
  · intro j
    show ((pre (p j)).app (𝟙_ D.Modules) ≫ (FiniteLocallyFreeSheaf.evalIso C).inv.hom) ≫
      ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre (v j)).app (𝟙_ D.Modules)) = 𝟙 _
    calc ((pre (p j)).app (𝟙_ D.Modules) ≫ (FiniteLocallyFreeSheaf.evalIso C).inv.hom) ≫
          ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre (v j)).app (𝟙_ D.Modules))
        = (pre (p j)).app (𝟙_ D.Modules) ≫ (pre (v j)).app (𝟙_ D.Modules) := by
          rw [CategoryTheory.Category.assoc,
            ← CategoryTheory.Category.assoc (FiniteLocallyFreeSheaf.evalIso C).inv.hom
              (FiniteLocallyFreeSheaf.evalIso C).hom.hom ((pre (v j)).app (𝟙_ D.Modules)),
            hev1, CategoryTheory.Category.id_comp]
      _ = (pre (v j ≫ p j)).app (𝟙_ D.Modules) := (hd_comp (v j) (p j)).symm
      _ = 𝟙 _ := by rw [hs j]; exact hd_id
  · have hterm : ∀ j, ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (pre (v j)).app (𝟙_ D.Modules)) ≫
        ((pre (p j)).app (𝟙_ D.Modules) ≫ (FiniteLocallyFreeSheaf.evalIso C).inv.hom) =
        (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
          (pre (p j ≫ v j)).app (𝟙_ D.Modules) ≫
          (FiniteLocallyFreeSheaf.evalIso C).inv.hom := by
      intro j
      rw [hd_comp]
      simp only [CategoryTheory.Category.assoc]
    show ∑ j, ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (pre (v j)).app (𝟙_ D.Modules)) ≫
        ((pre (p j)).app (𝟙_ D.Modules) ≫ (FiniteLocallyFreeSheaf.evalIso C).inv.hom) = 𝟙 _
    simp only [hterm]
    calc ∑ j, (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
          (pre (p j ≫ v j)).app (𝟙_ D.Modules) ≫ (FiniteLocallyFreeSheaf.evalIso C).inv.hom
        = (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
            (∑ j, (pre (p j ≫ v j)).app (𝟙_ D.Modules)) ≫
            (FiniteLocallyFreeSheaf.evalIso C).inv.hom := by
          simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp]
      _ = (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
            (pre (∑ j, p j ≫ v j)).app (𝟙_ D.Modules) ≫
            (FiniteLocallyFreeSheaf.evalIso C).inv.hom := by
          rw [hd_sum]
      _ = (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
            (FiniteLocallyFreeSheaf.evalIso C).inv.hom := by
          rw [ht, hd_id, CategoryTheory.Category.id_comp]
      _ = 𝟙 _ := hev2
  · intro j k hjk
    show ((pre (p j)).app (𝟙_ D.Modules) ≫ (FiniteLocallyFreeSheaf.evalIso C).inv.hom) ≫
      ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre (v k)).app (𝟙_ D.Modules)) = 0
    calc ((pre (p j)).app (𝟙_ D.Modules) ≫ (FiniteLocallyFreeSheaf.evalIso C).inv.hom) ≫
          ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre (v k)).app (𝟙_ D.Modules))
        = (pre (p j)).app (𝟙_ D.Modules) ≫ (pre (v k)).app (𝟙_ D.Modules) := by
          rw [CategoryTheory.Category.assoc,
            ← CategoryTheory.Category.assoc (FiniteLocallyFreeSheaf.evalIso C).inv.hom
              (FiniteLocallyFreeSheaf.evalIso C).hom.hom ((pre (v k)).app (𝟙_ D.Modules)),
            hev1, CategoryTheory.Category.id_comp]
      _ = (pre (v k ≫ p j)).app (𝟙_ D.Modules) := (hd_comp (v k) (p j)).symm
      _ = 0 := by rw [ho k j (Ne.symm hjk)]; exact hd_zero

/-- Determine the conormal contributions to the moving images by testing against normal vectors. -/
theorem bigJFixed_conormal_images {D : Scheme.{0}} {J B : Type*} [Fintype J] [Zero B]
    (C : FiniteLocallyFreeSheaf D) (V : J → FiniteLocallyFreeSheaf D)
    (v : ∀ j, (V j).obj ⟶ (FiniteLocallyFreeSheaf.dual C).obj)
    (p : ∀ j, (FiniteLocallyFreeSheaf.dual C).obj ⟶ (V j).obj)
    (hs : ∀ j, v j ≫ p j = 𝟙 _) (ht : ∑ j, p j ≫ v j = 𝟙 _)
    (ho : ∀ j k, j ≠ k → v j ≫ p k = 0)
    {U Q : D.Modules} (i : C.obj ⟶ U) [Mono i] (q : U ⟶ Q)
    (w : i ≫ q = 0) (hex : (ShortComplex.mk i q w).Exact)
    (a : J → B) (ha : Function.Injective a) (hn : ∀ j, a j ≠ 0)
    (P : B → (U ⟶ U)) (hid : ∀ b, P b ≫ P b = P b)
    (hq : ∀ b, b ≠ 0 → P b ≫ q = 0)
    (htest : let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (pre (v j)).app (𝟙_ D.Modules)
      ∀ b, ∃ t : C.obj ⟶ C.obj, i ≫ P b = t ≫ i ∧
        (∀ j, b = a j → t ≫ r j = r j) ∧ (∀ j, b ≠ a j → t ≫ r j = 0)) :
    (∀ j, Nonempty (Limits.image (P (a j)) ≅ SheafOfModules.dual (R := D.sheaf) (V j).obj)) ∧
      ∀ b, b ≠ 0 → b ∉ Set.range a → IsZero (Limits.image (P b)) := by
  obtain ⟨m, h1, h2, h3⟩ := bigJFixed_dual_splitting C V v p hs ht ho
  exact bigJFixed_scheme_images i q w hex (fun j => (FiniteLocallyFreeSheaf.dual (V j)).obj)
    m _ h1 h2 a ha hn P hid hq h3 htest

end HodgeAtoms
