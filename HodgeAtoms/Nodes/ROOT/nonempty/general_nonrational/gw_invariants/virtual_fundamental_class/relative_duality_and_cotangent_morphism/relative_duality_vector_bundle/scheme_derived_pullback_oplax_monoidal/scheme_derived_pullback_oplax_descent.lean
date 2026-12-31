module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.def.SchemeModulePullbackDerivation
import Mathlib.CategoryTheory.Localization.Monoidal.Functor

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

private theorem exists_oplax_tensorator_localization
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {Q : C ⥤ D} [Q.Monoidal]
    {W : MorphismProperty C} [W.ContainsIdentities] [Q.IsLocalization W]
    {F : D ⥤ E} {G : C ⥤ E} [G.OplaxMonoidal]
    (e : Q ⋙ F ≅ G) :
    ∃ δ : curriedTensorPost F ⟶ curriedTensorPre F,
      ∀ X Y : C, (δ.app (Q.obj X)).app (Q.obj Y) =
        F.map (Functor.LaxMonoidal.μ Q X Y) ≫ e.hom.app (X ⊗ Y) ≫
          Functor.OplaxMonoidal.δ G X Y ≫ (e.inv.app X ⊗ₘ e.inv.app Y) := by
  letI : Localization.Lifting Q W G F := ⟨e⟩
  let τ : curriedTensorPost G ⟶ curriedTensorPre G :=
    { app X :=
        { app Y := Functor.OplaxMonoidal.δ G X Y
          naturality := by
            intro Y Y' f
            exact (Functor.OplaxMonoidal.δ_natural_right G X f).symm }
      naturality := by
        intro X X' f
        ext Y
        exact (Functor.OplaxMonoidal.δ_natural_left G f Y).symm }
  refine ⟨Localization.lift₂NatTrans Q Q W W _ _ _ _ τ, ?_⟩
  intro X Y
  rw [Localization.lift₂NatTrans_app_app]
  have hL : Localization.Lifting.iso Q W G F = e := rfl
  simp [τ, hL]

private theorem exists_oplax_of_localization
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {Q : C ⥤ D} [Q.Monoidal]
    {W : MorphismProperty C} [W.ContainsIdentities] [Q.IsLocalization W]
    {F : D ⥤ E} {G : C ⥤ E} [G.OplaxMonoidal]
    (e : Q ⋙ F ≅ G) :
    ∃ m : F.OplaxMonoidal,
      letI := m
      (∀ X Y : C, Functor.OplaxMonoidal.δ (Q ⋙ F) X Y ≫ (e.hom.app X ⊗ₘ e.hom.app Y) =
        e.hom.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ G X Y) ∧
      Functor.OplaxMonoidal.η (Q ⋙ F) =
        e.hom.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η G := by
  obtain ⟨δF, hδF⟩ := exists_oplax_tensorator_localization (W := W) e
  haveI : Q.EssSurj := Localization.essSurj Q W
  have hkey : ∀ {X Y : D} {A B : C} (i : X ≅ Q.obj A) (j : Y ≅ Q.obj B),
      (δF.app X).app Y ≫ ((F.map i.hom ≫ e.hom.app A) ⊗ₘ (F.map j.hom ≫ e.hom.app B)) =
        F.map ((i.hom ⊗ₘ j.hom) ≫ Functor.LaxMonoidal.μ Q A B) ≫ e.hom.app (A ⊗ B) ≫
          Functor.OplaxMonoidal.δ G A B := by
    intro X Y A B i j
    have h1 : F.map (i.hom ▷ Y) ≫ (δF.app (Q.obj A)).app Y =
        (δF.app X).app Y ≫ (F.map i.hom ▷ F.obj Y) :=
      NatTrans.congr_app (δF.naturality i.hom) Y
    have h2 : F.map (Q.obj A ◁ j.hom) ≫ (δF.app (Q.obj A)).app (Q.obj B) =
        (δF.app (Q.obj A)).app Y ≫ (F.obj (Q.obj A) ◁ F.map j.hom) :=
      (δF.app (Q.obj A)).naturality j.hom
    have ht : ((F.map i.hom ≫ e.hom.app A) ⊗ₘ (F.map j.hom ≫ e.hom.app B)) =
        (F.map i.hom ▷ F.obj Y) ≫ (F.obj (Q.obj A) ◁ F.map j.hom) ≫
          (e.hom.app A ⊗ₘ e.hom.app B) := by
      rw [← tensorHom_comp_tensorHom, tensorHom_def, Category.assoc]
    rw [ht]
    simp only [Category.assoc, ← reassoc_of% h1, ← reassoc_of% h2, ← Functor.map_comp]
    rw [hδF A B]
    simp [← Functor.map_comp, tensorHom_comp_tensorHom]
    simp only [← Functor.map_comp_assoc, ← tensorHom_def_assoc]
  refine ⟨{ η := F.map (Functor.LaxMonoidal.ε Q) ≫ e.hom.app (𝟙_ C) ≫
              Functor.OplaxMonoidal.η G
            δ := fun X Y => (δF.app X).app Y
            δ_natural_left := by
              intro X Y f X'
              have h : F.map (f ▷ X') ≫ (δF.app Y).app X' =
                  (δF.app X).app X' ≫ (F.map f ▷ F.obj X') :=
                NatTrans.congr_app (δF.naturality f) X'
              exact h.symm
            δ_natural_right := by
              intro X Y X' f
              have h : F.map (X' ◁ f) ≫ (δF.app X').app Y =
                  (δF.app X').app X ≫ (F.obj X' ◁ F.map f) :=
                (δF.app X').naturality f
              exact h.symm
            oplax_associativity := by
              intro X Y Z
              obtain ⟨A, ⟨iA⟩⟩ := Functor.EssSurj.mem_essImage Q X
              obtain ⟨B, ⟨iB⟩⟩ := Functor.EssSurj.mem_essImage Q Y
              obtain ⟨C₁, ⟨iC⟩⟩ := Functor.EssSurj.mem_essImage Q Z
              let φX : F.obj X ⟶ G.obj A := F.map iA.symm.hom ≫ e.hom.app A
              let φY : F.obj Y ⟶ G.obj B := F.map iB.symm.hom ≫ e.hom.app B
              let φZ : F.obj Z ⟶ G.obj C₁ := F.map iC.symm.hom ≫ e.hom.app C₁
              let iXY : (X ⊗ Y) ≅ Q.obj (A ⊗ B) :=
                (tensorIso iA.symm iB.symm) ≪≫ Functor.Monoidal.μIso Q A B
              let φXY : F.obj (X ⊗ Y) ⟶ G.obj (A ⊗ B) :=
                F.map iXY.hom ≫ e.hom.app (A ⊗ B)
              let iYZ : (Y ⊗ Z) ≅ Q.obj (B ⊗ C₁) :=
                (tensorIso iB.symm iC.symm) ≪≫ Functor.Monoidal.μIso Q B C₁
              let φYZ : F.obj (Y ⊗ Z) ⟶ G.obj (B ⊗ C₁) :=
                F.map iYZ.hom ≫ e.hom.app (B ⊗ C₁)
              let iXY3 : ((X ⊗ Y) ⊗ Z) ≅ Q.obj ((A ⊗ B) ⊗ C₁) :=
                (tensorIso iXY iC.symm) ≪≫ Functor.Monoidal.μIso Q (A ⊗ B) C₁
              let φXY3 : F.obj ((X ⊗ Y) ⊗ Z) ⟶ G.obj ((A ⊗ B) ⊗ C₁) :=
                F.map iXY3.hom ≫ e.hom.app ((A ⊗ B) ⊗ C₁)
              let iX3 : (X ⊗ (Y ⊗ Z)) ≅ Q.obj (A ⊗ (B ⊗ C₁)) :=
                (tensorIso iA.symm iYZ) ≪≫ Functor.Monoidal.μIso Q A (B ⊗ C₁)
              let φX3 : F.obj (X ⊗ (Y ⊗ Z)) ⟶ G.obj (A ⊗ (B ⊗ C₁)) :=
                F.map iX3.hom ≫ e.hom.app (A ⊗ (B ⊗ C₁))
              have hXY : (δF.app X).app Y ≫ (φX ⊗ₘ φY) =
                  φXY ≫ Functor.OplaxMonoidal.δ G A B := by
                have h := hkey iA.symm iB.symm
                simp only [φX, φY, φXY, iXY]
                simpa using h
              have hYZ : (δF.app Y).app Z ≫ (φY ⊗ₘ φZ) =
                  φYZ ≫ Functor.OplaxMonoidal.δ G B C₁ := by
                have h := hkey iB.symm iC.symm
                simp only [φY, φZ, φYZ, iYZ]
                simpa using h
              have hXY3 : (δF.app (X ⊗ Y)).app Z ≫ (φXY ⊗ₘ φZ) =
                  φXY3 ≫ Functor.OplaxMonoidal.δ G (A ⊗ B) C₁ := by
                have h := hkey iXY iC.symm
                simp only [φXY, φZ, φXY3, iXY3]
                simpa using h
              have hX3 : (δF.app X).app (Y ⊗ Z) ≫ (φX ⊗ₘ φYZ) =
                  φX3 ≫ Functor.OplaxMonoidal.δ G A (B ⊗ C₁) := by
                have h := hkey iA.symm iYZ
                simp only [φX, φYZ, φX3, iX3]
                simpa using h
              have hΦ : F.map (α_ X Y Z).hom ≫ φX3 =
                  φXY3 ≫ G.map (α_ A B C₁).hom := by
                have hD : (α_ X Y Z).hom ≫
                    ((iA.symm.hom ⊗ₘ ((iB.symm.hom ⊗ₘ iC.symm.hom) ≫
                      Functor.LaxMonoidal.μ Q B C₁)) ≫
                      Functor.LaxMonoidal.μ Q A (B ⊗ C₁)) =
                    (((iA.symm.hom ⊗ₘ iB.symm.hom) ≫ Functor.LaxMonoidal.μ Q A B) ⊗ₘ
                      iC.symm.hom) ≫ Functor.LaxMonoidal.μ Q (A ⊗ B) C₁ ≫
                      Q.map (α_ A B C₁).hom := by
                  have hQ := Functor.LaxMonoidal.associativity Q A B C₁
                  have step1 : (iA.symm.hom ⊗ₘ ((iB.symm.hom ⊗ₘ iC.symm.hom) ≫
                        Functor.LaxMonoidal.μ Q B C₁)) =
                      (iA.symm.hom ⊗ₘ (iB.symm.hom ⊗ₘ iC.symm.hom)) ≫
                        ((Q.obj A) ◁ Functor.LaxMonoidal.μ Q B C₁) := by
                    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
                  calc (α_ X Y Z).hom ≫
                        ((iA.symm.hom ⊗ₘ ((iB.symm.hom ⊗ₘ iC.symm.hom) ≫
                          Functor.LaxMonoidal.μ Q B C₁)) ≫
                          Functor.LaxMonoidal.μ Q A (B ⊗ C₁))
                      = (α_ X Y Z).hom ≫
                          (iA.symm.hom ⊗ₘ (iB.symm.hom ⊗ₘ iC.symm.hom)) ≫
                          ((Q.obj A) ◁ Functor.LaxMonoidal.μ Q B C₁) ≫
                          Functor.LaxMonoidal.μ Q A (B ⊗ C₁) := by
                        simp only [step1, Category.assoc]
                    _ = ((iA.symm.hom ⊗ₘ iB.symm.hom) ⊗ₘ iC.symm.hom) ≫
                          (α_ (Q.obj A) (Q.obj B) (Q.obj C₁)).hom ≫
                          ((Q.obj A) ◁ Functor.LaxMonoidal.μ Q B C₁) ≫
                          Functor.LaxMonoidal.μ Q A (B ⊗ C₁) := by
                        simp only [← MonoidalCategory.associator_naturality_assoc]
                    _ = (((iA.symm.hom ⊗ₘ iB.symm.hom) ≫
                          Functor.LaxMonoidal.μ Q A B) ⊗ₘ iC.symm.hom) ≫
                          Functor.LaxMonoidal.μ Q (A ⊗ B) C₁ ≫
                          Q.map (α_ A B C₁).hom := by
                        simp only [Category.assoc, ← hQ, ← tensorHom_id,
                          tensorHom_comp_tensorHom_assoc, Category.comp_id]
                have he : F.map (Q.map (α_ A B C₁).hom) ≫
                    e.hom.app (A ⊗ (B ⊗ C₁)) =
                    e.hom.app ((A ⊗ B) ⊗ C₁) ≫ G.map (α_ A B C₁).hom :=
                  e.hom.naturality (α_ A B C₁).hom
                simp only [φX3, φXY3, iX3, iXY3, iYZ, iXY, tensorIso_hom,
                  Functor.Monoidal.μIso_hom, Iso.trans_hom]
                simp only [← Functor.map_comp_assoc]
                rw [hD]
                simp only [Functor.map_comp_assoc, Category.assoc, he]
              haveI : IsIso φX := by
                show IsIso (F.map iA.symm.hom ≫ e.hom.app A)
                infer_instance
              haveI : IsIso φY := by
                show IsIso (F.map iB.symm.hom ≫ e.hom.app B)
                infer_instance
              haveI : IsIso φZ := by
                show IsIso (F.map iC.symm.hom ≫ e.hom.app C₁)
                infer_instance
              show (δF.app (X ⊗ Y)).app Z ≫ ((δF.app X).app Y ▷ F.obj Z) ≫
                  (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom =
                F.map (α_ X Y Z).hom ≫ (δF.app X).app (Y ⊗ Z) ≫
                  (F.obj X ◁ (δF.app Y).app Z)
              refine (cancel_mono (φX ⊗ₘ (φY ⊗ₘ φZ))).mp ?_
              calc ((δF.app (X ⊗ Y)).app Z ≫ ((δF.app X).app Y ▷ F.obj Z) ≫
                    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom) ≫ (φX ⊗ₘ (φY ⊗ₘ φZ))
                  = φXY3 ≫ Functor.OplaxMonoidal.δ G (A ⊗ B) C₁ ≫
                      (Functor.OplaxMonoidal.δ G A B ▷ G.obj C₁) ≫
                      (α_ (G.obj A) (G.obj B) (G.obj C₁)).hom := by
                    have ht1 : ((δF.app X).app Y ▷ F.obj Z) ≫
                        ((φX ⊗ₘ φY) ⊗ₘ φZ) ≫ (α_ (G.obj A) (G.obj B) (G.obj C₁)).hom =
                        ((φXY ≫ Functor.OplaxMonoidal.δ G A B) ⊗ₘ φZ) ≫
                          (α_ (G.obj A) (G.obj B) (G.obj C₁)).hom := by
                      rw [tensorHom_def_assoc]
                      simp only [← comp_whiskerRight_assoc, hXY, comp_whiskerRight,
                        ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
                        Category.id_comp, Category.comp_id]
                    calc ((δF.app (X ⊗ Y)).app Z ≫ ((δF.app X).app Y ▷ F.obj Z) ≫
                          (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom) ≫ (φX ⊗ₘ (φY ⊗ₘ φZ))
                        = (δF.app (X ⊗ Y)).app Z ≫
                            (((φXY ≫ Functor.OplaxMonoidal.δ G A B) ⊗ₘ φZ) ≫
                              (α_ (G.obj A) (G.obj B) (G.obj C₁)).hom) := by
                          simp only [Category.assoc,
                            ← MonoidalCategory.associator_naturality, ht1]
                      _ = φXY3 ≫ Functor.OplaxMonoidal.δ G (A ⊗ B) C₁ ≫
                            (Functor.OplaxMonoidal.δ G A B ▷ G.obj C₁) ≫
                            (α_ (G.obj A) (G.obj B) (G.obj C₁)).hom := by
                          have ht2 : ((φXY ≫ Functor.OplaxMonoidal.δ G A B) ⊗ₘ φZ) =
                              (φXY ⊗ₘ φZ) ≫ (Functor.OplaxMonoidal.δ G A B ▷ G.obj C₁) := by
                            simp only [← tensorHom_id, tensorHom_comp_tensorHom,
                              Category.comp_id]
                          simp only [Category.assoc, ht2, reassoc_of% hXY3]
                _ = φXY3 ≫ G.map (α_ A B C₁).hom ≫
                      Functor.OplaxMonoidal.δ G A (B ⊗ C₁) ≫
                      (G.obj A ◁ Functor.OplaxMonoidal.δ G B C₁) := by
                    rw [Functor.OplaxMonoidal.associativity]
                _ = (F.map (α_ X Y Z).hom ≫ (δF.app X).app (Y ⊗ Z) ≫
                      (F.obj X ◁ (δF.app Y).app Z)) ≫ (φX ⊗ₘ (φY ⊗ₘ φZ)) := by
                    have ht3 : (F.obj X ◁ (δF.app Y).app Z) ≫ (φX ⊗ₘ (φY ⊗ₘ φZ)) =
                        (φX ⊗ₘ φYZ) ≫ (G.obj A ◁ Functor.OplaxMonoidal.δ G B C₁) := by
                      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
                        Category.comp_id, hYZ]
                    simp only [Category.assoc, ht3, reassoc_of% hX3, reassoc_of% hΦ]
            oplax_left_unitality := by
              intro X
              obtain ⟨A, ⟨iA⟩⟩ := Functor.EssSurj.mem_essImage Q X
              let φX : F.obj X ⟶ G.obj A := F.map iA.symm.hom ≫ e.hom.app A
              let u : (𝟙_ D) ≅ Q.obj (𝟙_ C) := Functor.Monoidal.εIso Q
              let φunit : F.obj (𝟙_ D) ⟶ G.obj (𝟙_ C) := F.map u.hom ≫ e.hom.app (𝟙_ C)
              have hkey1 : (δF.app (𝟙_ D)).app X ≫ (φunit ⊗ₘ φX) =
                  F.map ((u.hom ⊗ₘ iA.symm.hom) ≫ Functor.LaxMonoidal.μ Q (𝟙_ C) A) ≫
                    e.hom.app (𝟙_ C ⊗ A) ≫ Functor.OplaxMonoidal.δ G (𝟙_ C) A :=
                hkey u iA.symm
              have hQinv : (λ_ (Q.obj A)).inv ≫
                  (Functor.LaxMonoidal.ε Q ▷ Q.obj A) ≫
                    Functor.LaxMonoidal.μ Q (𝟙_ C) A = Q.map (λ_ A).inv := by
                have hQ := Functor.LaxMonoidal.left_unitality Q A
                apply (cancel_mono (Q.map (λ_ A).hom)).mp
                simp only [Category.assoc, ← hQ, Iso.inv_hom_id, ← Functor.map_comp,
                  Category.comp_id]
                exact (Q.map_id A).symm
              have hD : (λ_ X).inv ≫ ((u.hom ⊗ₘ iA.symm.hom) ≫
                    Functor.LaxMonoidal.μ Q (𝟙_ C) A) =
                  iA.symm.hom ≫ Q.map (λ_ A).inv := by
                simp only [u, Functor.Monoidal.εIso_hom]
                calc (λ_ X).inv ≫ ((Functor.LaxMonoidal.ε Q ⊗ₘ iA.symm.hom) ≫
                      Functor.LaxMonoidal.μ Q (𝟙_ C) A)
                    = (λ_ X).inv ≫ (Functor.LaxMonoidal.ε Q ▷ X) ≫
                        ((Q.obj (𝟙_ C)) ◁ iA.symm.hom) ≫
                        Functor.LaxMonoidal.μ Q (𝟙_ C) A := by
                      simp only [tensorHom_def_assoc, Category.assoc]
                  _ = iA.symm.hom ≫ Q.map (λ_ A).inv := by
                      simp only [Category.assoc, ← MonoidalCategory.whisker_exchange_assoc,
                        ← MonoidalCategory.leftUnitor_inv_naturality_assoc, hQinv]
              have hΦ : F.map (λ_ X).inv ≫
                  F.map ((u.hom ⊗ₘ iA.symm.hom) ≫ Functor.LaxMonoidal.μ Q (𝟙_ C) A) ≫
                    e.hom.app (𝟙_ C ⊗ A) =
                  φX ≫ G.map (λ_ A).inv := by
                have he : F.map (Q.map (λ_ A).inv) ≫ e.hom.app (𝟙_ C ⊗ A) =
                    e.hom.app A ≫ G.map (λ_ A).inv :=
                  e.hom.naturality (λ_ A).inv
                simp only [← Functor.map_comp_assoc]
                rw [hD]
                simp only [φX, Functor.map_comp_assoc, he, Category.assoc]
              have hη : ((F.map (Functor.LaxMonoidal.ε Q) ≫ e.hom.app (𝟙_ C) ≫
                    Functor.OplaxMonoidal.η G) ▷ F.obj X) ≫ (𝟙_ E ◁ φX) =
                  (φunit ⊗ₘ φX) ≫ (Functor.OplaxMonoidal.η G ▷ G.obj A) := by
                simp only [φunit, u, Functor.Monoidal.εIso_hom, ← tensorHom_id,
                  ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
                  Category.comp_id, Category.assoc]
              haveI : IsIso φX := by
                show IsIso (F.map iA.symm.hom ≫ e.hom.app A)
                infer_instance
              show (λ_ (F.obj X)).inv =
                F.map (λ_ X).inv ≫ (δF.app (𝟙_ D)).app X ≫
                  ((F.map (Functor.LaxMonoidal.ε Q) ≫ e.hom.app (𝟙_ C) ≫
                    Functor.OplaxMonoidal.η G) ▷ F.obj X)
              refine (cancel_mono ((𝟙_ E ◁ φX) ≫ (λ_ (G.obj A)).hom)).mp ?_
              calc (λ_ (F.obj X)).inv ≫ ((𝟙_ E ◁ φX) ≫ (λ_ (G.obj A)).hom)
                  = φX := by
                    simp only [Category.assoc,
                      ← MonoidalCategory.leftUnitor_inv_naturality_assoc, Iso.inv_hom_id,
                      Category.comp_id]
                _ = (F.map (λ_ X).inv ≫ (δF.app (𝟙_ D)).app X ≫
                      ((F.map (Functor.LaxMonoidal.ε Q) ≫ e.hom.app (𝟙_ C) ≫
                        Functor.OplaxMonoidal.η G) ▷ F.obj X)) ≫
                      ((𝟙_ E ◁ φX) ≫ (λ_ (G.obj A)).hom) := by
                    simp only [Category.assoc, reassoc_of% hη, reassoc_of% hkey1,
                      reassoc_of% hΦ, Functor.OplaxMonoidal.left_unitality_hom,
                      ← Functor.map_comp, Iso.inv_hom_id, G.map_id, Category.comp_id]
            oplax_right_unitality := by
              intro X
              obtain ⟨A, ⟨iA⟩⟩ := Functor.EssSurj.mem_essImage Q X
              let φX : F.obj X ⟶ G.obj A := F.map iA.symm.hom ≫ e.hom.app A
              let u : (𝟙_ D) ≅ Q.obj (𝟙_ C) := Functor.Monoidal.εIso Q
              let φunit : F.obj (𝟙_ D) ⟶ G.obj (𝟙_ C) := F.map u.hom ≫ e.hom.app (𝟙_ C)
              have hkey1 : (δF.app X).app (𝟙_ D) ≫ (φX ⊗ₘ φunit) =
                  F.map ((iA.symm.hom ⊗ₘ u.hom) ≫ Functor.LaxMonoidal.μ Q A (𝟙_ C)) ≫
                    e.hom.app (A ⊗ 𝟙_ C) ≫ Functor.OplaxMonoidal.δ G A (𝟙_ C) :=
                hkey iA.symm u
              have hQinv : (ρ_ (Q.obj A)).inv ≫
                  (Q.obj A ◁ Functor.LaxMonoidal.ε Q) ≫
                    Functor.LaxMonoidal.μ Q A (𝟙_ C) = Q.map (ρ_ A).inv := by
                have hQ := Functor.LaxMonoidal.right_unitality Q A
                apply (cancel_mono (Q.map (ρ_ A).hom)).mp
                simp only [Category.assoc, ← hQ, Iso.inv_hom_id, ← Functor.map_comp,
                  Category.comp_id]
                exact (Q.map_id A).symm
              have hD : (ρ_ X).inv ≫ ((iA.symm.hom ⊗ₘ u.hom) ≫
                    Functor.LaxMonoidal.μ Q A (𝟙_ C)) =
                  iA.symm.hom ≫ Q.map (ρ_ A).inv := by
                simp only [u, Functor.Monoidal.εIso_hom]
                calc (ρ_ X).inv ≫ ((iA.symm.hom ⊗ₘ Functor.LaxMonoidal.ε Q) ≫
                      Functor.LaxMonoidal.μ Q A (𝟙_ C))
                    = (ρ_ X).inv ≫ (X ◁ Functor.LaxMonoidal.ε Q) ≫
                        (iA.symm.hom ▷ Q.obj (𝟙_ C)) ≫
                        Functor.LaxMonoidal.μ Q A (𝟙_ C) := by
                      simp only [tensorHom_def'_assoc, Category.assoc]
                  _ = iA.symm.hom ≫ Q.map (ρ_ A).inv := by
                      simp only [Category.assoc, MonoidalCategory.whisker_exchange_assoc,
                        ← MonoidalCategory.rightUnitor_inv_naturality_assoc, hQinv]
              have hΦ : F.map (ρ_ X).inv ≫
                  F.map ((iA.symm.hom ⊗ₘ u.hom) ≫ Functor.LaxMonoidal.μ Q A (𝟙_ C)) ≫
                    e.hom.app (A ⊗ 𝟙_ C) =
                  φX ≫ G.map (ρ_ A).inv := by
                have he : F.map (Q.map (ρ_ A).inv) ≫ e.hom.app (A ⊗ 𝟙_ C) =
                    e.hom.app A ≫ G.map (ρ_ A).inv :=
                  e.hom.naturality (ρ_ A).inv
                simp only [← Functor.map_comp_assoc]
                rw [hD]
                simp only [φX, Functor.map_comp_assoc, he, Category.assoc]
              have hη : (F.obj X ◁ (F.map (Functor.LaxMonoidal.ε Q) ≫ e.hom.app (𝟙_ C) ≫
                    Functor.OplaxMonoidal.η G)) ≫ (φX ▷ (𝟙_ E)) =
                  (φX ⊗ₘ φunit) ≫ (G.obj A ◁ Functor.OplaxMonoidal.η G) := by
                simp only [φunit, u, Functor.Monoidal.εIso_hom, ← id_tensorHom,
                  ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
                  Category.comp_id, Category.assoc]
              haveI : IsIso φX := by
                show IsIso (F.map iA.symm.hom ≫ e.hom.app A)
                infer_instance
              show (ρ_ (F.obj X)).inv =
                F.map (ρ_ X).inv ≫ (δF.app X).app (𝟙_ D) ≫
                  (F.obj X ◁ (F.map (Functor.LaxMonoidal.ε Q) ≫ e.hom.app (𝟙_ C) ≫
                    Functor.OplaxMonoidal.η G))
              refine (cancel_mono ((φX ▷ (𝟙_ E)) ≫ (ρ_ (G.obj A)).hom)).mp ?_
              calc (ρ_ (F.obj X)).inv ≫ ((φX ▷ (𝟙_ E)) ≫ (ρ_ (G.obj A)).hom)
                  = φX := by
                    simp only [Category.assoc,
                      ← MonoidalCategory.rightUnitor_inv_naturality_assoc, Iso.inv_hom_id,
                      Category.comp_id]
                _ = (F.map (ρ_ X).inv ≫ (δF.app X).app (𝟙_ D) ≫
                      (F.obj X ◁ (F.map (Functor.LaxMonoidal.ε Q) ≫ e.hom.app (𝟙_ C) ≫
                        Functor.OplaxMonoidal.η G))) ≫
                      ((φX ▷ (𝟙_ E)) ≫ (ρ_ (G.obj A)).hom) := by
                    simp only [Category.assoc, reassoc_of% hη, reassoc_of% hkey1,
                      reassoc_of% hΦ, Functor.OplaxMonoidal.right_unitality_hom,
                      ← Functor.map_comp, Iso.inv_hom_id, G.map_id, Category.comp_id] }, ?_, ?_⟩
  · intro X Y
    simp only [Functor.OplaxMonoidal.comp_δ]
    rw [hδF X Y]
    simp [← Functor.map_comp, Functor.Monoidal.δ_μ]
  · simp only [Functor.OplaxMonoidal.comp_η]
    simp [← Functor.map_comp, Functor.Monoidal.η_ε]

@[blueprint "scheme_derived_pullback_oplax_descent"]
theorem schemeDerivedPullbackOplaxDescent {X Y : Scheme.{u}} (f : X ⟶ Y) :
    let AY := SheafOfModules.{u} (ringCatSheaf Y.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf X.sheaf)
    let F : AY ⥤ AX := Scheme.Modules.pullback f
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
    letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
    let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
    let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
    letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure Y.sheaf
    letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure X.sheaf
    letI : MonoidalCategory (CochainComplex AY ℤ) :=
      HomologicalComplex.monoidalCategory AY (ComplexShape.up ℤ)
    letI : MonoidalCategory (CochainComplex AX ℤ) :=
      HomologicalComplex.monoidalCategory AX (ComplexShape.up ℤ)
    ∀ (CY : ObjectProperty (CochainComplex AY ℤ)), [CY.IsMonoidal] →
      ∀ (CX : ObjectProperty (CochainComplex AX ℤ)), [CX.IsMonoidal] →
      let QY := CY.ι ⋙ HomotopyCategory.quotient AY (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh
      let QX := CX.ι ⋙ HomotopyCategory.quotient AX (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh
      ∀ [QY.Monoidal] [QX.Monoidal] [QY.IsLocalization (W.inverseImage CY.ι)],
        ∀ (h : ∀ K : CY.FullSubcategory, CX (P.obj K.obj)),
          let G := CX.lift (CY.ι ⋙ P) h
          ∀ (g : G.OplaxMonoidal),
        letI := g
        letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal f
        let c := fun K : CY.FullSubcategory =>
          L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
            a.app K.obj ≫
              (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
        (∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
          F.map (ιTensorObj K.obj M.obj p q n hpq) ≫
              (Functor.OplaxMonoidal.δ G K M).hom.f n =
            Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
              ιTensorObj (G.obj K).obj (G.obj M).obj p q n hpq) →
        ((Functor.OplaxMonoidal.η G).hom.f 0 ≫
            (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AX)).hom =
          F.map
              (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AY)).hom ≫
            Functor.OplaxMonoidal.η F) →
        (∀ K : CY.FullSubcategory, IsIso (c K)) →
        ∃ (m : L.OplaxMonoidal),
          letI := m
          (∀ K M : CY.FullSubcategory,
            Functor.OplaxMonoidal.δ (QY ⋙ L) K M ≫ (c K ⊗ₘ c M) =
              c (K ⊗ M) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) K M) ∧
          (Functor.OplaxMonoidal.η (QY ⋙ L) =
            c (𝟙_ CY.FullSubcategory) ≫ Functor.OplaxMonoidal.η (G ⋙ QX)) := by
  intro AY AX F P W L a CY instCY CX instCX QY QX instQYMon instQXMon instLoc hPres G g c
    hTensor hUnit hc
  letI instMonDAY : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure Y.sheaf
  letI instMonDAX : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure X.sheaf
  letI instMonCAY : MonoidalCategory (CochainComplex AY ℤ) :=
    HomologicalComplex.monoidalCategory AY (ComplexShape.up ℤ)
  letI instMonCAX : MonoidalCategory (CochainComplex AX ℤ) :=
    HomologicalComplex.monoidalCategory AX (ComplexShape.up ℤ)
  letI instCYMon : CY.IsMonoidal := instCY
  letI instCXMon : CX.IsMonoidal := instCX
  letI instQYMon' : QY.Monoidal := instQYMon
  letI instQXMon' : QX.Monoidal := instQXMon
  letI instLoc' : QY.IsLocalization (W.inverseImage CY.ι) := instLoc
  letI instGOplax : G.OplaxMonoidal := g
  letI insthc : ∀ K : CY.FullSubcategory, IsIso (c K) := hc
  let e : QY ⋙ L ≅ G ⋙ QX :=
    NatIso.ofComponents (fun K => asIso (c K)) (by
      intro K M u
      have h1' : L.map ((HomotopyCategory.quotient AY (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).map u.hom) ≫
          L.map ((DerivedCategory.quotientCompQhIso AY).hom.app M.obj) =
          L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
            L.map (DerivedCategory.Q.map u.hom) := by
        rw [← L.map_comp, ← L.map_comp]
        exact congrArg L.map ((DerivedCategory.quotientCompQhIso AY).hom.naturality u.hom)
      have h2 : L.map (DerivedCategory.Q.map u.hom) ≫ a.app M.obj =
          a.app K.obj ≫ DerivedCategory.Q.map (P.map u.hom) :=
        a.naturality u.hom
      have h3 : DerivedCategory.Q.map (P.map u.hom) ≫
            (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj M.obj) =
          (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj) ≫
            ((HomotopyCategory.quotient AX (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh).map (P.map u.hom)) :=
        (DerivedCategory.quotientCompQhIso AX).inv.naturality (P.map u.hom)
      change L.map ((HomotopyCategory.quotient AY (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).map u.hom) ≫ c M =
          c K ≫ ((HomotopyCategory.quotient AX (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).map (P.map u.hom))
      show L.map ((HomotopyCategory.quotient AY (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).map u.hom) ≫
          (L.map ((DerivedCategory.quotientCompQhIso AY).hom.app M.obj) ≫ a.app M.obj ≫
            (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj M.obj)) =
          (L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫ a.app K.obj ≫
            (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)) ≫
            ((HomotopyCategory.quotient AX (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh).map (P.map u.hom))
      rw [← Category.assoc
          (L.map ((HomotopyCategory.quotient AY (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).map u.hom))
          (L.map ((DerivedCategory.quotientCompQhIso AY).hom.app M.obj))
          (a.app M.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj M.obj)), h1',
        Category.assoc, ← Category.assoc (L.map (DerivedCategory.Q.map u.hom)) (a.app M.obj)
          ((DerivedCategory.quotientCompQhIso AX).inv.app (P.obj M.obj)), h2, Category.assoc,
        h3, Category.assoc, Category.assoc])
  exact exists_oplax_of_localization (Q := QY) (W := W.inverseImage CY.ι) (F := L)
    (G := G ⋙ QX) e

end HodgeAtoms
