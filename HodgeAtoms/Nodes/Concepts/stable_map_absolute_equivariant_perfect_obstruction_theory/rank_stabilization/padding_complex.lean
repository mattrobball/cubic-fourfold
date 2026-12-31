module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Adding an identity summand `𝟙 F` to a two-term complex does not change it up to homotopy: the
projection onto the first summands is a homotopy equivalence. -/
theorem exists_homotopyEquiv_double_biprod_id
    {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    {A B : C} (d : A ⟶ B) (F : C) :
    ∃ e : HomotopyEquiv
        ((cochainDoubleFunctor C (-1)).obj (Arrow.mk (biprod.map d (𝟙 F))))
        ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)),
      e.hom = (cochainDoubleFunctor C (-1)).map
        (Arrow.homMk (f := Arrow.mk (biprod.map d (𝟙 F))) (g := Arrow.mk d) biprod.fst biprod.fst
          (biprod.map_fst d (𝟙 F)).symm) := by
  let d' : A ⊞ F ⟶ B ⊞ F := biprod.map d (𝟙 F)
  let step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let distinct : (-1 : ℤ) ≠ 0 := by decide
  let K : CochainComplex C ℤ := double d step
  let K' : CochainComplex C ℤ := double d' step
  let x₀ : K.X (-1) ≅ A := doubleXIso₀ d step
  let x₁ : K.X 0 ≅ B := doubleXIso₁ d step distinct
  let y₀ : K'.X (-1) ≅ A ⊞ F := doubleXIso₀ d' step
  let y₁ : K'.X 0 ≅ B ⊞ F := doubleXIso₁ d' step distinct
  let πArr : Arrow.mk d' ⟶ Arrow.mk d :=
    Arrow.homMk biprod.fst biprod.fst (biprod.map_fst d (𝟙 F)).symm
  let ιArr : Arrow.mk d ⟶ Arrow.mk d' :=
    Arrow.homMk biprod.inl biprod.inl (biprod.inl_map d (𝟙 F))
  let π : K' ⟶ K := (cochainDoubleFunctor C (-1)).map πArr
  let ι : K ⟶ K' := (cochainDoubleFunctor C (-1)).map ιArr
  have π₀ : π.f (-1) = y₀.hom ≫ biprod.fst ≫ x₀.inv := cochainDoubleFunctor_map_f0 (-1) πArr
  have π₁ : π.f 0 = y₁.hom ≫ biprod.fst ≫ x₁.inv := cochainDoubleFunctor_map_f1 (-1) πArr
  have ι₀ : ι.f (-1) = x₀.hom ≫ biprod.inl ≫ y₀.inv := cochainDoubleFunctor_map_f0 (-1) ιArr
  have ι₁ : ι.f 0 = x₁.hom ≫ biprod.inl ≫ y₁.inv := cochainDoubleFunctor_map_f1 (-1) ιArr
  have hcomp : ι ≫ π = 𝟙 K := by
    have hArr : ιArr ≫ πArr = 𝟙 (Arrow.mk d) := by
      ext
      · exact biprod.inl_fst
      · exact biprod.inl_fst
    exact ((cochainDoubleFunctor C (-1)).map_comp ιArr πArr).symm.trans
      ((congrArg (cochainDoubleFunctor C (-1)).map hArr).trans
        ((cochainDoubleFunctor C (-1)).map_id _))
  let h0 : K'.X 0 ⟶ K'.X (-1) := y₁.hom ≫ biprod.snd ≫ biprod.inr ≫ y₀.inv
  let hom : ∀ i j : ℤ, K'.X i ⟶ K'.X j := fun i j =>
    if h : i = 0 ∧ j = -1 then
      eqToHom (congrArg K'.X h.1) ≫ h0 ≫ eqToHom (congrArg K'.X h.2.symm)
    else 0
  have h0val : hom 0 (-1) = h0 := by simp [hom]
  have hd : K'.d (-1) 0 = y₀.hom ≫ d' ≫ y₁.inv := double_d d' step distinct
  have hsum : ∀ {Y Z : C} (y : Y ≅ Z ⊞ F), 𝟙 Y =
      y.hom ≫ biprod.snd ≫ biprod.inr ≫ y.inv + y.hom ≫ biprod.fst ≫ biprod.inl ≫ y.inv := by
    intro Y Z y
    calc 𝟙 Y = y.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ y.inv := by
          rw [biprod.total, Category.id_comp, y.hom_inv_id]
      _ = _ := by
          rw [Preadditive.add_comp, Preadditive.comp_add, add_comm, Category.assoc, Category.assoc]
  have hhom : Homotopy (𝟙 K') (π ≫ ι) :=
    { hom := hom
      zero := fun i j hij => by
        dsimp only [hom]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          exact absurd step hij
        · rfl
      comm := fun i => by
        by_cases hi : i = -1
        · subst hi
          have h1 : dNext (-1) hom = y₀.hom ≫ biprod.snd ≫ biprod.inr ≫ y₀.inv := by
            rw [dNext_eq hom step, h0val, hd]
            dsimp only [h0, d']
            simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.map_snd_assoc,
              Category.id_comp]
          have h2 : prevD (-1) hom = 0 := by
            rw [prevD_eq hom (show (ComplexShape.up ℤ).Rel (-2) (-1) by decide)]
            have h0z : hom (-1) (-2) = 0 := by simp [hom]
            rw [h0z, zero_comp]
          have h3 : (π ≫ ι).f (-1) = y₀.hom ≫ biprod.fst ≫ biprod.inl ≫ y₀.inv := by
            rw [HomologicalComplex.comp_f, π₀, ι₀]
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [h1, h2, add_zero, h3]
          exact hsum y₀
        · by_cases hi0 : i = 0
          · subst hi0
            have h1 : dNext 0 hom = 0 := by
              rw [dNext_eq hom (show (ComplexShape.up ℤ).Rel 0 1 by decide)]
              have h0z : hom 1 0 = 0 := by simp [hom]
              rw [h0z, comp_zero]
            have h2 : prevD 0 hom = y₁.hom ≫ biprod.snd ≫ biprod.inr ≫ y₁.inv := by
              rw [prevD_eq hom step, h0val, hd]
              dsimp only [h0, d']
              simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_map_assoc,
                Category.id_comp]
            have h3 : (π ≫ ι).f 0 = y₁.hom ≫ biprod.fst ≫ biprod.inl ≫ y₁.inv := by
              rw [HomologicalComplex.comp_f, π₁, ι₁]
              simp only [Category.assoc, Iso.inv_hom_id_assoc]
            rw [h1, h2, zero_add, h3]
            exact hsum y₁
          · exact (isZero_double_X d' step i hi hi0).eq_of_src _ _ }
  exact ⟨{ hom := π
           inv := ι
           homotopyHomInvId := hhom.symm
           homotopyInvHomId := Homotopy.ofEq hcomp }, rfl⟩

/-- The comparison of a two-term complex with its image under a functor is natural. -/
theorem doubleToMapHomologicalComplex_natural
    {C D : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (G : C ⥤ D) [G.PreservesZeroMorphisms]
    {a b : Arrow C} (s : a ⟶ b) (step : (ComplexShape.up ℤ).Rel (-1) 0) (distinct : (-1 : ℤ) ≠ 0) :
    (cochainDoubleFunctor D (-1)).map (G.mapArrow.map s) ≫
        HomologicalComplex.doubleToMapHomologicalComplex G b.hom step distinct =
      HomologicalComplex.doubleToMapHomologicalComplex G a.hom step distinct ≫
        (G.mapHomologicalComplex (ComplexShape.up ℤ)).map ((cochainDoubleFunctor C (-1)).map s) := by
  have key : ∀ {X₁ X₂ : D} {Y₁ Y₂ Z₁ Z₂ : C} (u₁ : X₁ ≅ G.obj Y₁) (u₂ : X₂ ≅ G.obj Y₂)
      (v₁ : Z₁ ≅ Y₁) (v₂ : Z₂ ≅ Y₂) (t : Y₁ ⟶ Y₂),
      (u₁.hom ≫ G.map t ≫ u₂.inv) ≫ u₂.hom ≫ G.map v₂.inv =
        (u₁.hom ≫ G.map v₁.inv) ≫ G.map (v₁.hom ≫ t ≫ v₂.inv) := by
    intro X₁ X₂ Y₁ Y₂ Z₁ Z₂ u₁ u₂ v₁ v₂ t
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← G.map_comp]
  apply HomologicalComplex.from_double_hom_ext
  · exact (congrArg₂ (· ≫ ·) (cochainDoubleFunctor_map_f0 (-1) (G.mapArrow.map s))
      (HomologicalComplex.doubleToMapHomologicalComplex_f₀ G b.hom step distinct)).trans
      ((key (doubleXIso₀ (G.map a.hom) step) (doubleXIso₀ (G.map b.hom) step)
        (doubleXIso₀ a.hom step) (doubleXIso₀ b.hom step) s.left).trans
      (congrArg₂ (· ≫ ·)
        (HomologicalComplex.doubleToMapHomologicalComplex_f₀ G a.hom step distinct)
        (congrArg G.map (cochainDoubleFunctor_map_f0 (-1) s))).symm)
  · exact (congrArg₂ (· ≫ ·) (cochainDoubleFunctor_map_f1 (-1) (G.mapArrow.map s))
      (HomologicalComplex.doubleToMapHomologicalComplex_f₁ G b.hom step distinct)).trans
      ((key (doubleXIso₁ (G.map a.hom) step distinct) (doubleXIso₁ (G.map b.hom) step distinct)
        (doubleXIso₁ a.hom step distinct) (doubleXIso₁ b.hom step distinct) s.right).trans
      (congrArg₂ (· ≫ ·)
        (HomologicalComplex.doubleToMapHomologicalComplex_f₁ G a.hom step distinct)
        (congrArg G.map (cochainDoubleFunctor_map_f1 (-1) s))).symm)

end HodgeAtoms
