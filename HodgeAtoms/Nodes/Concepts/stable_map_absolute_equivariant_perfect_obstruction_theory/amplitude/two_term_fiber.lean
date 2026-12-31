module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import StacksFrontier.Algebra.Homology.DoubleMappingCone
public import StacksFrontier.Homology.DoubleExtend
import StacksFrontier.Algebra.Homology.DoubleMappingConeNaturality
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
import StacksFrontier.Deformation.RingedSpaceThickening.ExtensionClassIdealMap
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.two_term_retract

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Limits ZeroObject

namespace HodgeAtoms

universe v u w

/-- Any extension class `α : [A] ⟶ [B]⟦1⟧` in a derived category is annihilated on the left
by the image of an epimorphism `g : Z ⟶ A` in the abelian category. -/
theorem exists_epi_annihilating_ext1 {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] {A B : C}
    (α : (DerivedCategory.singleFunctor C 0).obj A ⟶
      ((DerivedCategory.singleFunctor C 0).obj B)⟦(1 : ℤ)⟧) :
    ∃ (Z : C) (g : Z ⟶ A), Epi g ∧ (DerivedCategory.singleFunctor C 0).map g ≫ α = 0 := by
  obtain ⟨Zobj, f, h, hT⟩ := distinguished_cocone_triangle₂ α
  have hSingle : ∀ (k : ℤ), k ≠ 0 → ∀ (X : C),
      IsZero ((DerivedCategory.homologyFunctor C k).obj
        ((DerivedCategory.singleFunctor C 0).obj X)) := by
    intro k hk X
    let e := (DerivedCategory.homologyFunctorFactors C k).app
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj X)
    exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 X k hk).of_iso e
  have hZzero : ∀ (k : ℤ), k ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor C k).obj Zobj) := by
    intro k hk
    have hEx := DerivedCategory.HomologySequence.exact₂ (Triangle.mk f h α) hT k
    exact hEx.isZero_of_both_isZero (hSingle k hk B) (hSingle k hk A)
  obtain ⟨eZ⟩ := Stacks.DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero
    Zobj 0 hZzero
  obtain ⟨g, hg⟩ := (DerivedCategory.singleFunctor C 0).map_surjective (eZ.inv ≫ h)
  have hH0h_epi : Epi ((DerivedCategory.homologyFunctor C 0).map h) := by
    let T0 : Triangle (DerivedCategory C) := Triangle.mk f h α
    have hT0 : T0 ∈ distTriang (DerivedCategory C) := hT
    have hEx3 := DerivedCategory.HomologySequence.exact₃ T0 hT0 0 1 rfl
    have hδ0 : DerivedCategory.HomologySequence.δ T0 0 1 rfl = 0 :=
      (hSingle 1 (by decide) B).eq_of_tgt _ _
    exact hEx3.epi_f hδ0
  have hEpi_g : Epi g := by
    have : Epi ((DerivedCategory.homologyFunctor C 0).map h) := hH0h_epi
    have hnat := (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).hom.naturality g
    have h1 : Epi ((DerivedCategory.singleFunctor C 0 ⋙ DerivedCategory.homologyFunctor C 0).map g) := by
      change Epi ((DerivedCategory.homologyFunctor C 0).map
        ((DerivedCategory.singleFunctor C 0).map g))
      rw [hg, Functor.map_comp]
      infer_instance
    have h2 : Epi ((DerivedCategory.singleFunctor C 0 ⋙ DerivedCategory.homologyFunctor C 0).map g ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).hom.app A) :=
      epi_comp _ _
    rw [hnat] at h2
    exact (epi_comp_iff_of_epi
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).hom.app
        ((DerivedCategory.homologyFunctor C 0).obj Zobj)) g).mp h2
  refine ⟨(DerivedCategory.homologyFunctor C 0).obj Zobj, g, hEpi_g, ?_⟩
  have hzero : h ≫ α = 0 := comp_distTriang_mor_zero₂₃ (Triangle.mk f h α) hT
  rw [hg, Category.assoc, hzero, comp_zero]

/-- If a derived morphism `φ : Q(double p) ⟶ Q(double g)` between two-term complexes in
degrees `-1` and `0` has vanishing `Ext¹` component `[P₀] ⟶ Q(double p) ⟶ Q(double g) ⟶ [G₋₁]⟦1⟧`,
then `φ` is represented by an actual cochain map `double p ⟶ double g`. -/
theorem exists_cochainMap_of_twoTerm_ext1_zero {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C]
    {P₀ P₁ G₀ G₁ : C} (p : P₀ ⟶ P₁) (g : G₀ ⟶ G₁)
    (φ : DerivedCategory.Q.obj (HomologicalComplex.double p Stacks.ComplexShape.upIntRelNegOneZero) ⟶
      DerivedCategory.Q.obj (HomologicalComplex.double g Stacks.ComplexShape.upIntRelNegOneZero))
    (hα : Stacks.CochainComplex.doubleInclQ p Stacks.ComplexShape.upIntRelNegOneZero ≫ φ ≫
      Stacks.CochainComplex.doubleProjQ g Stacks.ComplexShape.upIntRelNegOneZero = 0) :
    ∃ Φ : HomologicalComplex.double p Stacks.ComplexShape.upIntRelNegOneZero ⟶
        HomologicalComplex.double g Stacks.ComplexShape.upIntRelNegOneZero,
      DerivedCategory.Q.map Φ = φ := by
  let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := Stacks.ComplexShape.upIntRelNegOneZero
  let hne : (-1 : ℤ) ≠ 0 := by decide
  let s0 := DerivedCategory.singleFunctor C 0
  let TP : Triangle (DerivedCategory C) :=
    Triangle.mk (s0.map p) (Stacks.CochainComplex.doubleInclQ p hRel)
      (Stacks.CochainComplex.doubleProjQ p hRel)
  let TG : Triangle (DerivedCategory C) :=
    Triangle.mk (s0.map g) (Stacks.CochainComplex.doubleInclQ g hRel)
      (Stacks.CochainComplex.doubleProjQ g hRel)
  have hTP : TP ∈ distTriang (DerivedCategory C) :=
    Stacks.CochainComplex.doubleTriangleQ_distinguished p hRel
  have hTG : TG ∈ distTriang (DerivedCategory C) :=
    Stacks.CochainComplex.doubleTriangleQ_distinguished g hRel
  -- Step 1: lift `doubleInclQ p ≫ φ` to `f₁ : [P₁] ⟶ [G₁]`.
  obtain ⟨f₁, hf₁⟩ := TG.coyoneda_exact₃ hTG (Stacks.CochainComplex.doubleInclQ p hRel ≫ φ)
    (by simpa [TG, Category.assoc] using hα)
  -- Step 2: complete `(f₁, φ)` to a triangle morphism `(f₀, f₁, φ) : TP ⟶ TG`.
  obtain ⟨f₀, hf₀_comm, hf₀_proj⟩ :=
    Pretriangulated.complete_distinguished_triangle_morphism₁ TP TG hTP hTG f₁ φ hf₁
  dsimp [TP, TG] at hf₁ hf₀_comm hf₀_proj
  -- Step 3: pull back `f₀, f₁` along the fully faithful `singleFunctor C 0`.
  obtain ⟨Φ₀, hΦ₀⟩ := s0.map_surjective f₀
  obtain ⟨Φ₁, hΦ₁⟩ := s0.map_surjective f₁
  have hΦ_comm : p ≫ Φ₁ = Φ₀ ≫ g := by
    apply s0.map_injective
    rw [Functor.map_comp, Functor.map_comp, hΦ₀, hΦ₁]
    exact hf₀_comm
  let mkDoubleHom : ∀ {A₀ A₁ B₀ B₁ : C} (da : A₀ ⟶ A₁) (db : B₀ ⟶ B₁)
      (u₀ : A₀ ⟶ B₀) (u₁ : A₁ ⟶ B₁) (_ : da ≫ u₁ = u₀ ≫ db),
      HomologicalComplex.double da hRel ⟶ HomologicalComplex.double db hRel :=
    fun da db u₀ u₁ hcomm =>
      HomologicalComplex.mkHomFromDouble hRel hne
        (u₀ ≫ (HomologicalComplex.doubleXIso₀ db hRel).inv)
        (u₁ ≫ (HomologicalComplex.doubleXIso₁ db hRel hne).inv)
        (by
          rw [HomologicalComplex.double_d db hRel hne]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [reassoc_of% hcomm])
        (fun k hk => by
          have hk1 : k = 1 := by simp at hk; omega
          subst hk1
          exact (HomologicalComplex.isZero_double_X db hRel 1 (by decide) (by decide)).eq_of_tgt _ _)
  have hdoubleInclQ_nat : ∀ {A₀ A₁ B₀ B₁ : C} (da : A₀ ⟶ A₁) (db : B₀ ⟶ B₁)
      (u₀ : A₀ ⟶ B₀) (u₁ : A₁ ⟶ B₁) (hcomm : da ≫ u₁ = u₀ ≫ db),
      Stacks.CochainComplex.doubleInclQ da hRel ≫
          DerivedCategory.Q.map (mkDoubleHom da db u₀ u₁ hcomm) =
        s0.map u₁ ≫ Stacks.CochainComplex.doubleInclQ db hRel := by
    intro A₀ A₁ B₀ B₁ da db u₀ u₁ hcomm
    let ψ := mkDoubleHom da db u₀ u₁ hcomm
    have hψ₀ : ψ.f (-1) = (HomologicalComplex.doubleXIso₀ da hRel).hom ≫ u₀ ≫
        (HomologicalComplex.doubleXIso₀ db hRel).inv := by
      simp [ψ, mkDoubleHom, HomologicalComplex.mkHomFromDouble_f₀]
    have hψ₁ : ψ.f 0 = (HomologicalComplex.doubleXIso₁ da hRel hne).hom ≫ u₁ ≫
        (HomologicalComplex.doubleXIso₁ db hRel hne).inv := by
      simp [ψ, mkDoubleHom, HomologicalComplex.mkHomFromDouble_f₁]
    have hcommS : (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map da ≫
        (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₁ =
        (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₀ ≫
        (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map db := by
      rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
    have hnatCone := Stacks.CochainComplex.doubleToMappingCone_naturality da db hRel hne
      u₀ u₁ hcommS ψ hψ₀ hψ₁
    have hsqQ : DerivedCategory.Q.map (Stacks.CochainComplex.doubleToMappingCone da hRel) ≫
        DerivedCategory.Q.map (CochainComplex.mappingCone.map
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map da)
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map db)
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₀)
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₁) hcommS) =
        DerivedCategory.Q.map ψ ≫
          DerivedCategory.Q.map (Stacks.CochainComplex.doubleToMappingCone db hRel) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hnatCone]
    have htri := ((DerivedCategory.Q.mapTriangle.map
      (CochainComplex.mappingCone.triangleMap
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map da)
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map db)
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₀)
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₁) hcommS)).comm₂).symm
    have hiso : DerivedCategory.Q.map (CochainComplex.mappingCone.map
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map da)
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map db)
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₀)
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₁) hcommS) ≫
        (DerivedCategory.Q.mapIso (Stacks.CochainComplex.doubleIsoMappingCone db hRel)).inv =
        (DerivedCategory.Q.mapIso (Stacks.CochainComplex.doubleIsoMappingCone da hRel)).inv ≫
          DerivedCategory.Q.map ψ := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact hsqQ
    calc Stacks.CochainComplex.doubleInclQ da hRel ≫ DerivedCategory.Q.map ψ
        = (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle
            ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map da))).mor₂ ≫
          (DerivedCategory.Q.mapIso (Stacks.CochainComplex.doubleIsoMappingCone da hRel)).inv ≫
          DerivedCategory.Q.map ψ := by
            simp [Stacks.CochainComplex.doubleInclQ, Category.assoc]
      _ = (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle
            ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map da))).mor₂ ≫
          DerivedCategory.Q.map (CochainComplex.mappingCone.map
            ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map da)
            ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map db)
            ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₀)
            ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₁) hcommS) ≫
          (DerivedCategory.Q.mapIso (Stacks.CochainComplex.doubleIsoMappingCone db hRel)).inv := by
            rw [← hiso]
      _ = s0.map u₁ ≫
          (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle
            ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map db))).mor₂ ≫
          (DerivedCategory.Q.mapIso (Stacks.CochainComplex.doubleIsoMappingCone db hRel)).inv := by
            rw [← Category.assoc]
            change ((DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle
              ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map da))).mor₂ ≫
              (DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap
                ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map da)
                ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map db)
                ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₀)
                ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map u₁) hcommS)).hom₃) ≫ _ = _
            rw [← htri, Category.assoc]
            rfl
      _ = s0.map u₁ ≫ Stacks.CochainComplex.doubleInclQ db hRel := by
            simp [Stacks.CochainComplex.doubleInclQ]
  -- Step 4: compare `φ` with `Q.map Φ` where `Φ` has components `(Φ₀, Φ₁)`.
  let Φ := mkDoubleHom p g Φ₀ Φ₁ hΦ_comm
  have hΦ_f₀ : Φ.f (-1) = (HomologicalComplex.doubleXIso₀ p hRel).hom ≫ Φ₀ ≫
      (HomologicalComplex.doubleXIso₀ g hRel).inv := by
    simp [Φ, mkDoubleHom, HomologicalComplex.mkHomFromDouble_f₀]
  have hΦ_f₁ : Φ.f 0 = (HomologicalComplex.doubleXIso₁ p hRel hne).hom ≫ Φ₁ ≫
      (HomologicalComplex.doubleXIso₁ g hRel hne).inv := by
    simp [Φ, mkDoubleHom, HomologicalComplex.mkHomFromDouble_f₁]
  let d := φ - DerivedCategory.Q.map Φ
  have hd_left : Stacks.CochainComplex.doubleInclQ p hRel ≫ d = 0 := by
    dsimp [d]
    rw [Preadditive.comp_sub, hdoubleInclQ_nat p g Φ₀ Φ₁ hΦ_comm, hΦ₁, ← hf₁, sub_self]
  have hd_right : d ≫ Stacks.CochainComplex.doubleProjQ g hRel = 0 := by
    dsimp [d]
    rw [Preadditive.sub_comp,
      Stacks.CochainComplex.doubleProjQ_naturality p g hRel hne Φ₀ Φ₁ Φ hΦ_f₀ hΦ_f₁,
      hΦ₀, ← hf₀_proj, sub_self]
  -- Step 5: factor `d = doubleProjQ p ≫ β`, then identify `γ := β ≫ doubleProjQ g`.
  obtain ⟨β0, hβ0⟩ := TP.yoneda_exact₃ hTP d hd_left
  let β : (s0.obj P₀)⟦(1 : ℤ)⟧ ⟶ DerivedCategory.Q.obj (HomologicalComplex.double g hRel) := β0
  have hβ : d = Stacks.CochainComplex.doubleProjQ p hRel ≫ β := hβ0
  let γ : (s0.obj P₀)⟦(1 : ℤ)⟧ ⟶ (s0.obj G₀)⟦(1 : ℤ)⟧ :=
    β ≫ Stacks.CochainComplex.doubleProjQ g hRel
  have hγ_left : Stacks.CochainComplex.doubleProjQ p hRel ≫ γ = 0 := by
    dsimp [γ]
    rw [← Category.assoc, ← hβ, hd_right]
  have hTPr : TP.rotate ∈ distTriang (DerivedCategory C) := rot_of_distTriang TP hTP
  obtain ⟨h', hh'⟩ := TP.rotate.yoneda_exact₃ hTPr γ hγ_left
  obtain ⟨h0, hh0⟩ := (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_surjective h'
  obtain ⟨h, hh⟩ := s0.map_surjective h0
  let a : P₀ ⟶ G₀ := p ≫ h
  have hγ_eq : γ = -(s0.map a)⟦(1 : ℤ)⟧' := by
    rw [hh']
    change (-(s0.map p)⟦(1 : ℤ)⟧') ≫ h' = _
    rw [← hh0, ← hh, Preadditive.neg_comp, ← Functor.map_comp, ← Functor.map_comp]
  have ha_g : a ≫ g = 0 := by
    have h1 : γ ≫ (-(s0.map g)⟦(1 : ℤ)⟧') = 0 := by
      dsimp [γ]
      rw [Category.assoc]
      have hTGr : TG.rotate ∈ distTriang (DerivedCategory C) := rot_of_distTriang TG hTG
      have hz := comp_distTriang_mor_zero₂₃ TG.rotate hTGr
      change β ≫ TG.rotate.mor₂ ≫ TG.rotate.mor₃ = 0
      rw [hz, comp_zero]
    rw [hγ_eq, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, ← Functor.map_comp,
      ← Functor.map_comp] at h1
    apply s0.map_injective
    apply (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_injective
    simpa using h1
  -- Step 6: build `β_c` from `singleNegOneToDouble g a ha_g` and show `β = β_c`.
  let β_c : (s0.obj P₀)⟦(1 : ℤ)⟧ ⟶ DerivedCategory.Q.obj (HomologicalComplex.double g hRel) :=
    (Stacks.CochainComplex.singleZeroShiftOneIso P₀).hom ≫
      DerivedCategory.Q.map (Stacks.CochainComplex.singleNegOneToDouble g a ha_g)
  have hβc_proj : β_c ≫ Stacks.CochainComplex.doubleProjQ g hRel = γ := by
    dsimp [β_c]
    rw [Category.assoc,
      Stacks.CochainComplex.singleZeroShiftOneIso_hom_comp_singleNegOneToDouble_comp_doubleProjQ
        g a ha_g, ← hγ_eq]
  have hβ_eq : β = β_c := by
    have hdiff_proj : (β - β_c) ≫ Stacks.CochainComplex.doubleProjQ g hRel = 0 := by
      rw [Preadditive.sub_comp, hβc_proj, sub_self]
    obtain ⟨η, hη⟩ := TG.coyoneda_exact₃ hTG (β - β_c) hdiff_proj
    have hIsoShift : (s0.obj P₀)⟦(1 : ℤ)⟧ ≅ (DerivedCategory.singleFunctor C (-1)).obj P₀ :=
      ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by norm_num)).app P₀
    have hLE : ((s0.obj P₀)⟦(1 : ℤ)⟧).IsLE 0 := by
      rw [DerivedCategory.isLE_iff]
      intro i hi
      have h0 : IsZero ((DerivedCategory.homologyFunctor C i).obj
          ((DerivedCategory.singleFunctor C (-1)).obj P₀)) := by
        let e := (DerivedCategory.homologyFunctorFactors C i).app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj P₀)
        exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) (-1) P₀ i
          (by omega)).of_iso e
      exact h0.of_iso ((DerivedCategory.homologyFunctor C i).mapIso hIsoShift)
    have hH0zero : IsZero ((DerivedCategory.homologyFunctor C 0).obj ((s0.obj P₀)⟦(1 : ℤ)⟧)) := by
      have h0 : IsZero ((DerivedCategory.homologyFunctor C 0).obj
          ((DerivedCategory.singleFunctor C (-1)).obj P₀)) := by
        let e := (DerivedCategory.homologyFunctorFactors C 0).app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj P₀)
        exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) (-1) P₀ 0
          (by decide)).of_iso e
      exact h0.of_iso ((DerivedCategory.homologyFunctor C 0).mapIso hIsoShift)
    have hη0 : η = 0 := by
      have := hLE
      apply DerivedCategory.hom_ext_of_isLE (q := 0)
      exact hH0zero.eq_of_src _ _
    have hsub0 : β - β_c = 0 := by rw [hη, hη0, zero_comp]
    exact sub_eq_zero.mp hsub0
  -- Step 7: express `doubleProjQ p ≫ β_c` as `Q.map Ψ` for a cochain map `Ψ : double p ⟶ double g`.
  let π_c : HomologicalComplex.double p hRel ⟶
      (HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj P₀ :=
    HomologicalComplex.mkHomFromDouble hRel hne
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) P₀).inv
      0
      (by simp)
      (fun k hk => by
        have hk1 : k = 1 := by simp at hk; omega
        subst hk1
        exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) P₀ 1
          (by decide)).eq_of_tgt _ _)
  let z0 : P₀ ⟶ (0 : C) := 0
  let ι₀ : (HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj P₀ ⟶
      HomologicalComplex.double z0 hRel :=
    Stacks.CochainComplex.singleNegOneToDouble z0 (𝟙 P₀) (by simp [z0])
  have hι₀ : DerivedCategory.Q.map ι₀ ≫ Stacks.CochainComplex.doubleProjQ z0 hRel =
      -(Stacks.CochainComplex.singleZeroShiftOneIso P₀).inv := by
    have h1 := Stacks.CochainComplex.singleZeroShiftOneIso_hom_comp_singleNegOneToDouble_comp_doubleProjQ
      z0 (𝟙 P₀) (by simp [z0])
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h1
    have h2 := congrArg ((Stacks.CochainComplex.singleZeroShiftOneIso P₀).inv ≫ ·) h1
    simp only [Iso.inv_hom_id_assoc, Preadditive.comp_neg, Category.comp_id] at h2
    exact h2
  have hπ_ι : (π_c ≫ ι₀).f (-1) = (HomologicalComplex.doubleXIso₀ p hRel).hom ≫ 𝟙 P₀ ≫
      (HomologicalComplex.doubleXIso₀ z0 hRel).inv := by
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromDouble_f₀]
    dsimp [ι₀]
    rw [Stacks.CochainComplex.singleNegOneToDouble_f]
    simp [Category.assoc]
  have hπ_ι₁ : (π_c ≫ ι₀).f 0 = (HomologicalComplex.doubleXIso₁ p hRel hne).hom ≫ (0 : P₁ ⟶ (0 : C)) ≫
      (HomologicalComplex.doubleXIso₁ z0 hRel hne).inv := by
    exact ((isZero_zero C).of_iso (HomologicalComplex.doubleXIso₁ z0 hRel hne)).eq_of_tgt _ _
  have hproj_π : Stacks.CochainComplex.doubleProjQ p hRel ≫
      (Stacks.CochainComplex.singleZeroShiftOneIso P₀).hom = -(DerivedCategory.Q.map π_c) := by
    have hnat := Stacks.CochainComplex.doubleProjQ_naturality p z0 hRel hne (𝟙 P₀) (0 : P₁ ⟶ (0 : C))
      (π_c ≫ ι₀) hπ_ι hπ_ι₁
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Functor.map_comp, Category.assoc, hι₀, Preadditive.comp_neg] at hnat
    have h2 := congrArg (· ≫ (Stacks.CochainComplex.singleZeroShiftOneIso P₀).hom) hnat
    simp only [Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
    exact h2.symm
  let Ψ : HomologicalComplex.double p hRel ⟶ HomologicalComplex.double g hRel :=
    -(π_c ≫ Stacks.CochainComplex.singleNegOneToDouble g a ha_g)
  have hd_eq : d = DerivedCategory.Q.map Ψ := by
    rw [hβ, hβ_eq]
    dsimp [β_c, Ψ]
    rw [← Category.assoc, hproj_π, Preadditive.neg_comp, ← Functor.map_comp, Functor.map_neg]
  refine ⟨Φ + Ψ, ?_⟩
  rw [Functor.map_add, ← hd_eq]
  dsimp [d]
  abel

/-- The mapping cocone of a cochain map `Φ : P ⟶ G` between complexes concentrated in degrees
`-1` and `0`, whose derived map is an epimorphism on `H⁰`, models the homotopy fibre `K`, is
concentrated in degrees `-1, 0, 1` with explicit terms, and has epimorphic top differential
`d 0 1`. -/
theorem mappingCocone_fiber_data {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C]
    {P G : CochainComplex C ℤ}
    (hPz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (hGz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (G.X n))
    (Φ : P ⟶ G) {K : DerivedCategory C}
    {i : K ⟶ DerivedCategory.Q.obj P} {out : DerivedCategory.Q.obj G ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i (DerivedCategory.Q.map Φ) out ∈ distTriang (DerivedCategory C))
    (hEpi : Epi ((DerivedCategory.homologyFunctor C 0).map (DerivedCategory.Q.map Φ))) :
    let M := CochainComplex.mappingCocone Φ
    Nonempty (K ≅ DerivedCategory.Q.obj M) ∧
    Epi (M.d 0 1) ∧
    (∀ n : ℤ, n ≠ -1 → n ≠ 0 → n ≠ 1 → IsZero (M.X n)) ∧
    Nonempty (M.X (-1) ≅ P.X (-1)) ∧
    Nonempty (M.X 0 ≅ P.X 0 ⊞ G.X (-1)) ∧
    Nonempty (M.X 1 ≅ G.X 0) := by
  intro M
  let isoX : ∀ (p q : ℤ) (hpq : p + -1 = q), M.X p ≅ P.X p ⊞ G.X q := fun p q hpq =>
    { hom := biprod.lift ((CochainComplex.mappingCocone.fst Φ).f p)
        ((CochainComplex.mappingCocone.snd Φ).v p q hpq)
      inv := biprod.desc ((CochainComplex.mappingCocone.inl Φ).v p p (add_zero p))
        ((CochainComplex.mappingCocone.inr Φ).val.v q p (by omega))
      hom_inv_id := by
        rw [biprod.lift_desc]
        exact CochainComplex.mappingCocone.id_X Φ p q hpq
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp }
  have hTriM : DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle Φ) ∈
      distTriang (DerivedCategory C) := by
    have hCone := DerivedCategory.mappingCone_triangle_distinguished Φ
    have hRotIso : (DerivedCategory.Q.mapTriangle.obj
        (CochainComplex.mappingCocone.triangle Φ)).rotate ≅
        DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle Φ) :=
      (DerivedCategory.Q.mapTriangleRotateIso.app (CochainComplex.mappingCocone.triangle Φ)) ≪≫
        DerivedCategory.Q.mapTriangle.mapIso (CochainComplex.mappingCocone.rotateTriangleIso Φ)
    exact (rotate_distinguished_triangle _).2 (isomorphic_distinguished _ hCone _ hRotIso)
  let T1 : Triangle (DerivedCategory C) := Triangle.mk i (DerivedCategory.Q.map Φ) out
  let T2 : Triangle (DerivedCategory C) :=
    DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle Φ)
  have hT1r : T1.rotate ∈ distTriang (DerivedCategory C) := rot_of_distTriang T1 hT
  have hT2r : T2.rotate ∈ distTriang (DerivedCategory C) := rot_of_distTriang T2 hTriM
  have hcomm : T1.rotate.mor₁ ≫ (Iso.refl (DerivedCategory.Q.obj G)).hom =
      (Iso.refl (DerivedCategory.Q.obj P)).hom ≫ T2.rotate.mor₁ := by
    simp [T1, T2]
  let isoRot : T1.rotate ≅ T2.rotate :=
    Pretriangulated.isoTriangleOfIso₁₂ T1.rotate T2.rotate hT1r hT2r
      (Iso.refl (DerivedCategory.Q.obj P)) (Iso.refl (DerivedCategory.Q.obj G)) hcomm
  let isoKShift : K⟦(1 : ℤ)⟧ ≅ (DerivedCategory.Q.obj M)⟦(1 : ℤ)⟧ :=
    Triangle.π₃.mapIso isoRot
  let isoK : K ≅ DerivedCategory.Q.obj M :=
    (shiftFunctor (DerivedCategory C) (1 : ℤ)).preimageIso isoKShift
  have hMz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → n ≠ 1 → IsZero (M.X n) := by
    intro n hn1 hn0 hn2
    have hP : IsZero (P.X n) := hPz n hn1 hn0
    have hG : IsZero (G.X (n + -1)) := hGz (n + -1) (by omega) (by omega)
    have hBG : IsZero (P.X n ⊞ G.X (n + -1)) :=
      (IsZero.iff_id_eq_zero _).mpr (by
        apply biprod.hom_ext
        · exact hP.eq_of_tgt _ _
        · exact hG.eq_of_tgt _ _)
    exact hBG.of_iso (isoX n (n + -1) rfl)
  have hH1M : IsZero (M.homology 1) := by
    have hH1K : IsZero ((DerivedCategory.homologyFunctor C 1).obj K) := by
      have hEx3 := DerivedCategory.HomologySequence.exact₃ T1 hT 0 1 rfl
      have hδ0 : DerivedCategory.HomologySequence.δ T1 0 1 rfl = 0 :=
        (ShortComplex.Exact.epi_f_iff hEx3).mp hEpi
      have hEx1 := DerivedCategory.HomologySequence.exact₁ T1 hT 0 1 rfl
      have hP1 : IsZero ((DerivedCategory.homologyFunctor C 1).obj (DerivedCategory.Q.obj P)) :=
        ((HomologicalComplex.exactAt_iff_isZero_homology P 1).mp
          (HomologicalComplex.ExactAt.of_isZero (hPz 1 (by decide) (by decide)))).of_iso
          ((DerivedCategory.homologyFunctorFactors C 1).app P)
      exact hEx1.isZero_X₂ hδ0 (hP1.eq_of_tgt _ _)
    have hH1QM : IsZero ((DerivedCategory.homologyFunctor C 1).obj (DerivedCategory.Q.obj M)) :=
      hH1K.of_iso ((DerivedCategory.homologyFunctor C 1).mapIso isoK.symm)
    exact hH1QM.of_iso ((DerivedCategory.homologyFunctorFactors C 1).app M).symm
  have hEpi_d : Epi (M.d 0 1) := by
    have hExact1 : M.ExactAt 1 :=
      (HomologicalComplex.exactAt_iff_isZero_homology M 1).mpr hH1M
    have hS : (M.sc' 0 1 2).Exact :=
      (HomologicalComplex.exactAt_iff' M 0 1 2 (by simp) (by simp)).mp hExact1
    have hg0 : (M.sc' 0 1 2).g = 0 :=
      (hMz 2 (by decide) (by decide) (by decide)).eq_of_tgt _ _
    exact hS.epi_f hg0
  have hMneg1 : Nonempty (M.X (-1) ≅ P.X (-1)) := by
    have hGz2 : IsZero (G.X (-2)) := hGz (-2) (by decide) (by decide)
    refine ⟨isoX (-1) (-2) (by decide) ≪≫
      { hom := biprod.fst
        inv := biprod.inl
        hom_inv_id := by
          apply biprod.hom_ext
          · simp
          · exact hGz2.eq_of_tgt _ _
        inv_hom_id := biprod.inl_fst }⟩
  have hM0 : Nonempty (M.X 0 ≅ P.X 0 ⊞ G.X (-1)) :=
    ⟨isoX 0 (-1) (by decide)⟩
  have hM1 : Nonempty (M.X 1 ≅ G.X 0) := by
    have hPz1 : IsZero (P.X 1) := hPz 1 (by decide) (by decide)
    refine ⟨isoX 1 0 (by decide) ≪≫
      { hom := biprod.snd
        inv := biprod.inr
        hom_inv_id := by
          apply biprod.hom_ext
          · exact hPz1.eq_of_tgt _ _
          · simp
        inv_hom_id := biprod.inr_snd }⟩
  exact ⟨⟨isoK⟩, hEpi_d, hMz, hMneg1, hM0, hM1⟩

/-- Truncating a complex `M` concentrated in degrees `-1, 0, 1` with epimorphic differential
`M.d 0 1` yields a quasi-isomorphic two-term complex `N` in degrees `-1, 0` with `N^{-1} ≅ M^{-1}`
and `N^0 ≅ kernel (M.d 0 1)`. -/
theorem exists_twoTerm_of_threeTerm_epi {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C]
    (M : CochainComplex C ℤ)
    (hMz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → n ≠ 1 → IsZero (M.X n))
    (hEpi : Epi (M.d 0 1)) :
    ∃ N : CochainComplex C ℤ,
      (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (N.X n)) ∧
      Nonempty (N.X (-1) ≅ M.X (-1)) ∧
      Nonempty (N.X 0 ≅ kernel (M.d 0 1)) ∧
      Nonempty (DerivedCategory.Q.obj M ≅ DerivedCategory.Q.obj N) := by
  let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := Stacks.ComplexShape.upIntRelNegOneZero
  let hne : (-1 : ℤ) ≠ 0 := by decide
  let dN : M.X (-1) ⟶ kernel (M.d 0 1) := kernel.lift (M.d 0 1) (M.d (-1) 0) (M.d_comp_d (-1) 0 1)
  let N : CochainComplex C ℤ := HomologicalComplex.double dN hRel
  let ι : N ⟶ M :=
    HomologicalComplex.mkHomFromDouble hRel hne (𝟙 (M.X (-1))) (kernel.ι (M.d 0 1))
      (by simp [dN])
      (fun k hk => by
        have hk1 : k = 1 := by simp at hk; omega
        subst hk1
        exact kernel.condition (M.d 0 1))
  have hι_neg1 : ι.f (-1) = (HomologicalComplex.doubleXIso₀ dN hRel).hom := by
    simp [ι, HomologicalComplex.mkHomFromDouble_f₀]
  have hι_0 : ι.f 0 = (HomologicalComplex.doubleXIso₁ dN hRel hne).hom ≫ kernel.ι (M.d 0 1) := by
    simp [ι, HomologicalComplex.mkHomFromDouble_f₁]
  have hQuasi : QuasiIso ι := by
    rw [quasiIso_iff]
    intro n
    by_cases hn1 : n = -1
    · subst hn1
      let S₁ := N.sc' (-2) (-1) 0
      let S₂ := M.sc' (-2) (-1) 0
      let φS : S₁ ⟶ S₂ :=
        (HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ) (-2) (-1) 0).map ι
      have hS₁_f : S₁.f = 0 :=
        (HomologicalComplex.isZero_double_X dN hRel (-2) (by decide) (by decide)).eq_of_src _ _
      have hS₂_f : S₂.f = 0 :=
        (hMz (-2) (by decide) (by decide) (by decide)).eq_of_src _ _
      have hτ₁ : IsIso φS.τ₂ := by
        change IsIso (ι.f (-1))
        rw [hι_neg1]
        infer_instance
      have hτ₂ : Mono φS.τ₃ := by
        change Mono (ι.f 0)
        rw [hι_0]
        infer_instance
      have hCycIso : IsIso (ShortComplex.cyclesMap φS) := by
        refine ⟨ShortComplex.liftCycles S₁ (S₂.iCycles ≫ inv φS.τ₂) ?_, ?_, ?_⟩
        · rw [← cancel_mono φS.τ₃, Category.assoc, Category.assoc, ← φS.comm₂₃,
            IsIso.inv_hom_id_assoc, S₂.iCycles_g, zero_comp]
        · rw [← cancel_mono S₁.iCycles, Category.assoc, ShortComplex.liftCycles_i,
            ← Category.assoc, ShortComplex.cyclesMap_i, Category.assoc, IsIso.hom_inv_id,
            Category.comp_id, Category.id_comp]
        · rw [← cancel_mono S₂.iCycles, Category.assoc, ShortComplex.cyclesMap_i,
            ShortComplex.liftCycles_i_assoc, Category.assoc, IsIso.inv_hom_id,
            Category.comp_id, Category.id_comp]
      have hπ1 : IsIso S₁.homologyπ := by
        refine ⟨S₁.descHomology (𝟙 S₁.cycles) (by
          rw [← cancel_mono S₁.iCycles, Category.assoc, Category.id_comp, S₁.toCycles_i,
            hS₁_f, zero_comp]), S₁.π_descHomology _ _, ?_⟩
        rw [← cancel_epi S₁.homologyπ, S₁.π_descHomology_assoc, Category.id_comp, Category.comp_id]
      have hπ2 : IsIso S₂.homologyπ := by
        refine ⟨S₂.descHomology (𝟙 S₂.cycles) (by
          rw [← cancel_mono S₂.iCycles, Category.assoc, Category.id_comp, S₂.toCycles_i,
            hS₂_f, zero_comp]), S₂.π_descHomology _ _, ?_⟩
        rw [← cancel_epi S₂.homologyπ, S₂.π_descHomology_assoc, Category.id_comp, Category.comp_id]
      have hcommH : S₁.homologyπ ≫ ShortComplex.homologyMap φS =
          ShortComplex.cyclesMap φS ≫ S₂.homologyπ := ShortComplex.homologyπ_naturality φS
      have hHomIso : IsIso (ShortComplex.homologyMap φS) := by
        have h1 : IsIso (S₁.homologyπ ≫ ShortComplex.homologyMap φS) := by
          rw [hcommH]; infer_instance
        exact IsIso.of_isIso_comp_left S₁.homologyπ (ShortComplex.homologyMap φS)
      exact (quasiIsoAt_iff' ι (-2) (-1) 0 (by simp) (by simp)).mpr ⟨hHomIso⟩
    · by_cases hn0 : n = 0
      · subst hn0
        let S₁ := N.sc' (-1) 0 1
        let S₂ := M.sc' (-1) 0 1
        let φS : S₁ ⟶ S₂ :=
          (HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ) (-1) 0 1).map ι
        have hS₁_g : S₁.g = 0 :=
          (HomologicalComplex.isZero_double_X dN hRel 1 (by decide) (by decide)).eq_of_tgt _ _
        have hτ₁ : IsIso φS.τ₁ := by
          change IsIso (ι.f (-1))
          rw [hι_neg1]
          infer_instance
        have hCycIso : IsIso (ShortComplex.cyclesMap φS) := by
          have hiCyc : IsIso S₁.iCycles := by
            refine ⟨S₁.liftCycles (𝟙 S₁.X₂) (by rw [Category.id_comp, hS₁_g]), ?_,
              S₁.liftCycles_i _ _⟩
            rw [← cancel_mono S₁.iCycles, Category.assoc, S₁.liftCycles_i, Category.comp_id,
              Category.id_comp]
          let eK := S₂.isoCyclesOfIsLimit (kernelIsKernel S₂.g)
          have heK_i : eK.hom ≫ S₂.iCycles = kernel.ι (M.d 0 1) :=
            S₂.isoCyclesOfIsLimit_hom_iCycles (kernelIsKernel S₂.g)
          have hfac : ShortComplex.cyclesMap φS =
              S₁.iCycles ≫ (HomologicalComplex.doubleXIso₁ dN hRel hne).hom ≫ eK.hom := by
            rw [← cancel_mono S₂.iCycles, ShortComplex.cyclesMap_i, Category.assoc, Category.assoc,
              heK_i]
            exact congrArg (S₁.iCycles ≫ ·) hι_0
          rw [hfac]
          infer_instance
        have hHomIso : IsIso (ShortComplex.homologyMap φS) := by
          refine ⟨S₂.descHomology (inv (ShortComplex.cyclesMap φS) ≫ S₁.homologyπ) ?_, ?_, ?_⟩
          · have h1 : φS.τ₁ ≫ S₂.toCycles = S₁.toCycles ≫ ShortComplex.cyclesMap φS :=
              (ShortComplex.toCycles_naturality φS).symm
            rw [← cancel_epi φS.τ₁, comp_zero, ← Category.assoc, ← Category.assoc, h1,
              Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, S₁.toCycles_comp_homologyπ]
          · rw [← cancel_epi S₁.homologyπ, ShortComplex.homologyπ_naturality_assoc,
              S₂.π_descHomology, IsIso.hom_inv_id_assoc, Category.comp_id]
          · rw [← cancel_epi S₂.homologyπ, S₂.π_descHomology_assoc, Category.assoc,
              ShortComplex.homologyπ_naturality, IsIso.inv_hom_id_assoc, Category.comp_id]
        exact (quasiIsoAt_iff' ι (-1) 0 1 (by simp) (by simp)).mpr ⟨hHomIso⟩
      · by_cases hn2 : n = 1
        · subst hn2
          have hN1 : IsZero (N.homology 1) :=
            (HomologicalComplex.exactAt_iff_isZero_homology N 1).mp
              (HomologicalComplex.ExactAt.of_isZero
                (HomologicalComplex.isZero_double_X dN hRel 1 (by decide) (by decide)))
          have hM1 : IsZero (M.homology 1) := by
            rw [← HomologicalComplex.exactAt_iff_isZero_homology]
            rw [HomologicalComplex.exactAt_iff' M 0 1 2 (by simp) (by simp)]
            have hg0 : (M.sc' 0 1 2).g = 0 :=
              (hMz 2 (by decide) (by decide) (by decide)).eq_of_tgt _ _
            exact (ShortComplex.exact_iff_epi (M.sc' 0 1 2) hg0).mpr hEpi
          rw [quasiIsoAt_iff_isIso_homologyMap]
          have heq : HomologicalComplex.homologyMap ι 1 = (hN1.iso hM1).hom := hN1.eq_of_src _ _
          rw [heq]
          infer_instance
        · have hNn : IsZero (N.homology n) :=
            (HomologicalComplex.exactAt_iff_isZero_homology N n).mp
              (HomologicalComplex.ExactAt.of_isZero
                (HomologicalComplex.isZero_double_X dN hRel n hn1 hn0))
          have hMn : IsZero (M.homology n) :=
            (HomologicalComplex.exactAt_iff_isZero_homology M n).mp
              (HomologicalComplex.ExactAt.of_isZero (hMz n hn1 hn0 hn2))
          rw [quasiIsoAt_iff_isIso_homologyMap]
          have heq : HomologicalComplex.homologyMap ι n = (hNn.iso hMn).hom := hNn.eq_of_src _ _
          rw [heq]
          infer_instance
  have : IsIso (DerivedCategory.Q.map ι) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) ι hQuasi
  refine ⟨N, fun n hn1 hn0 => HomologicalComplex.isZero_double_X dN hRel n hn1 hn0,
    ⟨HomologicalComplex.doubleXIso₀ dN hRel⟩,
    ⟨HomologicalComplex.doubleXIso₁ dN hRel hne⟩,
    ⟨(asIso (DerivedCategory.Q.map ι)).symm⟩⟩

end HodgeAtoms
