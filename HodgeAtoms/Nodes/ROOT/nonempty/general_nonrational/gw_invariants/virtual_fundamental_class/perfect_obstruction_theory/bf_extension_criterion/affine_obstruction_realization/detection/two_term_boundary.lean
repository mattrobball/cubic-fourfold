module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Single
public import StacksFrontier.Homology.DoubleExtend
import StacksFrontier.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import StacksFrontier.Deformation.Artin.Obstruction.CotangentClass.ClauseOne

open CategoryTheory Pretriangulated

namespace HodgeAtoms.Stack

universe u v w

public section

/-- The connecting morphism of a short exact sequence in an abelian category, read on a
two-term complex. Let `0 → X₁ → X₂ → X₃ → 0` be short exact and let `t : X₁' ⟶ X₀'` be a
two-term complex mapping to it by `a : X₁' ⟶ X₁` and `b : X₀' ⟶ X₂` with
`a ≫ f + t ≫ b = 0`. Then the projection `(X₁' ⟶ X₀') ⟶ X₃[0]` induced by `b ≫ g`
followed by the connecting morphism `X₃[0] ⟶ X₁[0]⟦1⟧` is the projection of the two-term
complex onto `X₁'[-1]` followed by `a` and the inverse shift isomorphism. -/
theorem affineObstruction_twoTerm_boundary
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {X₁ X₀ : C} (t : X₁ ⟶ X₀) {Sq : ShortComplex C} (hSq : Sq.ShortExact)
    (a : X₁ ⟶ Sq.X₁) (b : X₀ ⟶ Sq.X₂)
    (hab : a ≫ Sq.f + t ≫ b = 0) :
    DerivedCategory.Q.map
        (HomologicalComplex.mkHomFromDouble
          (f := t) (hi₀₁ := Stacks.ComplexShape.upIntRelNegOneZero)
          (by omega : (-1 : ℤ) ≠ 0)
          (0 : X₁ ⟶ ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj Sq.X₃).X (-1))
          ((b ≫ Sq.g) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Sq.X₃).inv)
          (by
            rw [Limits.zero_comp, ← Category.assoc]
            have hh := congrArg (fun f => f ≫ Sq.g) hab
            simp only [Preadditive.add_comp, Category.assoc, Sq.zero, Limits.comp_zero,
              Limits.zero_comp, zero_add] at hh
            rw [hh, Limits.zero_comp])
          (fun k _ => by
            rw [HomologicalComplex.single_obj_d, Limits.comp_zero]))
      ≫ hSq.singleδ =
    DerivedCategory.Q.map
        (HomologicalComplex.mkHomToSingle
          (K := HomologicalComplex.double t Stacks.ComplexShape.upIntRelNegOneZero)
          (j := (-1 : ℤ))
          (HomologicalComplex.doubleXIso₀ t Stacks.ComplexShape.upIntRelNegOneZero).hom
          (fun i _ => by
            rw [HomologicalComplex.double_d_eq_zero₁ t Stacks.ComplexShape.upIntRelNegOneZero i (-1)
              (by omega), Limits.zero_comp]))
      ≫ (DerivedCategory.singleFunctor C (-1)).map a
      ≫ ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).inv.app Sq.X₁ := by
  have hdg : t ≫ (b ≫ Sq.g) = 0 := by
    have hh := congrArg (fun f => f ≫ Sq.g) hab
    simp only [Preadditive.add_comp, Category.assoc, Sq.zero, Limits.comp_zero,
      Limits.zero_comp, zero_add] at hh
    exact hh
  let K := HomologicalComplex.double t Stacks.ComplexShape.upIntRelNegOneZero
  let proj : K ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj X₁ :=
    HomologicalComplex.mkHomToSingle
      (K := K) (j := (-1 : ℤ))
      (HomologicalComplex.doubleXIso₀ t Stacks.ComplexShape.upIntRelNegOneZero).hom
      (fun i _ => by
        rw [HomologicalComplex.double_d_eq_zero₁ t Stacks.ComplexShape.upIntRelNegOneZero i (-1)
          (by omega), Limits.zero_comp])
  let toS : K ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj Sq.X₃ :=
    HomologicalComplex.mkHomFromDouble
      (f := t) (hi₀₁ := Stacks.ComplexShape.upIntRelNegOneZero)
      (by omega : (-1 : ℤ) ≠ 0) 0
      ((b ≫ Sq.g) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Sq.X₃).inv)
      (by rw [Limits.zero_comp, ← Category.assoc, hdg, Limits.zero_comp])
      (fun k _ => by rw [HomologicalComplex.single_obj_d, Limits.comp_zero])
  change DerivedCategory.Q.map toS ≫ hSq.singleδ =
    DerivedCategory.Q.map proj ≫ (DerivedCategory.singleFunctor C (-1)).map a ≫
      ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).inv.app Sq.X₁
  set Z₁ := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj Sq.X₁ with hZ₁
  let ψ : (HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj X₁ ⟶ Z₁⟦(1 : ℤ)⟧ :=
    (CochainComplex.singleFunctor C (-1)).map a ≫
      ((CochainComplex.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).inv.app Sq.X₁
  let φ : K ⟶ Z₁⟦(1 : ℤ)⟧ := proj ≫ ψ
  have hS₁ : (Stacks.CochainComplex.twistShortComplex φ).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _
      fun n => (Stacks.CochainComplex.twistSplitting φ n).shortExact
  have hS₂ : (Sq.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).ShortExact :=
    hSq.map_of_exact (HomologicalComplex.single C (ComplexShape.up ℤ) 0)
  set φ₀ : (Stacks.CochainComplex.twist φ).X 0 ⟶ Sq.X₂ :=
    Limits.biprod.desc
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Sq.X₁).hom ≫ Sq.f)
      ((HomologicalComplex.doubleXIso₁ t Stacks.ComplexShape.upIntRelNegOneZero
        (by omega : (-1 : ℤ) ≠ 0)).hom ≫ b) with hφ₀
  have hdd : (Stacks.CochainComplex.twist φ).d (-1) 0 =
      Limits.biprod.lift
        (Limits.biprod.fst ≫ Z₁.d (-1) 0 + Limits.biprod.snd ≫ φ.f (-1))
        (Limits.biprod.snd ≫ K.d (-1) 0) :=
    Stacks.CochainComplex.twist_d φ (-1)
  have hφneg : φ.f (-1) =
      (HomologicalComplex.doubleXIso₀ t Stacks.ComplexShape.upIntRelNegOneZero).hom ≫ a ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Sq.X₁).inv := by
    dsimp only [φ]
    rw [HomologicalComplex.comp_f]
    dsimp only [proj]
    rw [HomologicalComplex.mkHomToSingle_f]
    dsimp only [ψ]
    rw [HomologicalComplex.comp_f]
    simp [CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
      HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
    change 𝟙 X₁ ≫ a ≫ 𝟙 Sq.X₁ ≫ 𝟙 Sq.X₁ = a ≫ 𝟙 Sq.X₁
    simp only [Category.id_comp, Category.comp_id]
  have hd : ∀ k : ℤ, (ComplexShape.up ℤ).Rel k 0 →
      (Stacks.CochainComplex.twist φ).d k 0 ≫ φ₀ = 0 := by
    intro k hk
    obtain rfl : k = -1 := by
      have h' : k + 1 = 0 := hk
      omega
    rw [hdd, hφ₀, Limits.biprod.lift_desc,
      show Z₁.d (-1) 0 = 0 from HomologicalComplex.single_obj_d ..,
      Limits.comp_zero, zero_add, hφneg,
      HomologicalComplex.double_d t Stacks.ComplexShape.upIntRelNegOneZero
        (by omega : (-1 : ℤ) ≠ 0)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Preadditive.comp_add]
    rw [hab, Limits.comp_zero, Limits.comp_zero]
  set F : Stacks.CochainComplex.twistShortComplex φ ⟶
      Sq.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0) :=
    { τ₁ := 𝟙 _
      τ₂ := HomologicalComplex.mkHomToSingle φ₀ hd
      τ₃ := toS
      comm₁₂ := by
        apply HomologicalComplex.to_single_hom_ext
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          HomologicalComplex.mkHomToSingle_f, Stacks.CochainComplex.twistι_f, hφ₀]
        simp [HomologicalComplex.single_map_f_self]
      comm₂₃ := by
        apply HomologicalComplex.to_single_hom_ext
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          HomologicalComplex.mkHomToSingle_f, Stacks.CochainComplex.twistπ_f]
        dsimp only [toS]
        rw [HomologicalComplex.mkHomFromDouble_f₁, hφ₀,
          show (Sq.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).g =
            (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map Sq.g from rfl,
          HomologicalComplex.single_map_f_self]
        refine Limits.biprod.hom_ext' _ _ ?_ ?_
        · simp
        · simp } with hF
  have hδ₁ := Stacks.Deformation.Artin.triangleOfSESδ_eq_of_factorization
    (S := Stacks.CochainComplex.twistShortComplex φ)
    (σ := Stacks.CochainComplex.twistSplitting φ) hS₁ proj ψ
    (Stacks.CochainComplex.homOfDegreewiseSplit_twistSplitting φ)
  have hnat := DerivedCategory.triangleOfSESδ_naturality hS₁ hS₂ F
  rw [hF] at hnat
  rw [show hSq.singleδ = DerivedCategory.triangleOfSESδ hS₂ from rfl, ← hnat, hδ₁]
  dsimp only [ψ]
  have hQshift :
      DerivedCategory.Q.map
        ((CochainComplex.singleFunctor C (-1)).map a ≫
          ((CochainComplex.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).inv.app Sq.X₁) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj Sq.X₁) =
      (DerivedCategory.singleFunctor C (-1)).map a ≫
        ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).inv.app Sq.X₁ := by
    rw [Functor.map_comp, Category.assoc]
    dsimp only [DerivedCategory.singleFunctors]
    rw [SingleFunctors.postcomp_shiftIso_inv_app]
    rfl
  rw [Category.assoc, hQshift]
  simp

end

end HodgeAtoms.Stack
