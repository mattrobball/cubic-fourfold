module

public import StacksFrontier.AlgebraicGeometry.WeilCohomology.FirstChernClassData
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.isomorphism_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.tensor_additivity
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.AffineBase
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

public noncomputable section

open CategoryTheory AlgebraicGeometry DirectSum MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme

namespace HodgeAtoms.BettiWeil

/-- The complex points of a smooth projective complex scheme as a `TopCat.{0}` object. -/
abbrev bettiSpace (X : (SmoothProjectiveScheme ℂ).FullSubcategory) : TopCat.{0} :=
  TopCat.of (ComplexPoint X.obj)

/-- The continuous map on complex points induced by a morphism of smooth projective `ℂ`-schemes. -/
abbrev bettiMap {X Y : (SmoothProjectiveScheme ℂ).FullSubcategory} (f : X ⟶ Y) :
    bettiSpace X ⟶ bettiSpace Y :=
  TopCat.ofHom (Point.continuousMap f.hom)

theorem bettiMap_id (X : (SmoothProjectiveScheme ℂ).FullSubcategory) :
    bettiMap (𝟙 X) = 𝟙 (bettiSpace X) := by
  ext x
  exact Category.comp_id x.left

theorem bettiMap_comp {X Y Z : (SmoothProjectiveScheme ℂ).FullSubcategory}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    bettiMap (f ≫ g) = bettiMap f ≫ bettiMap g := by
  ext x
  exact (Category.assoc x.left f.hom.left g.hom.left).symm

/-- Every `SmoothProjectiveScheme ℂ` is projective in the HodgeConjecture sense (`ℙ^n_ℂ`). -/
theorem bettiIsProjective (X : (SmoothProjectiveScheme ℂ).FullSubcategory) :
    AlgebraicGeometry.IsProjective X.obj.hom := by
  obtain ⟨n, i, hi, hcomp⟩ :=
    Stacks.AlgebraicGeometry.isProjectiveMorphism_of_isProjective_of_isAffine X.obj.hom X.property.2
  exact ⟨⟨{ ambientDimension := n, immersion := i, isClosedImmersion := hi, immersion_toBase := hcomp }⟩⟩

/-- The rational singular cohomology piece `Hⁿ(X(ℂ), ℚ)` in natural degree `n`. -/
abbrev bettiNatPiece (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (n : ℕ) : Type 0 :=
  ((bettiSpace X).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n : Type 0)

/-- The total rational Betti cohomology ring `⨁_{n : ℕ} Hⁿ(X(ℂ), ℚ)`. -/
abbrev bettiCohomology (X : (SmoothProjectiveScheme ℂ).FullSubcategory) : Type 0 :=
  ⨁ n : ℕ, bettiNatPiece X n

/-- The `ℤ`-grading on `bettiCohomology X`, concentrated in non-negative degrees. -/
def bettiGrade (X : (SmoothProjectiveScheme ℂ).FullSubcategory) :
    ℤ → Submodule ℚ (bettiCohomology X)
  | Int.ofNat n => LinearMap.range (DirectSum.lof ℚ ℕ (bettiNatPiece X) n)
  | Int.negSucc _ => ⊥

theorem of_mem_bettiGrade (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (n : ℕ)
    (x : bettiNatPiece X n) :
    DirectSum.of (bettiNatPiece X) n x ∈ bettiGrade X (n : ℤ) :=
  ⟨x, rfl⟩

/-- `bettiCohomology X` is a `ℤ`-graded `ℚ`-algebra under `bettiGrade X`. -/
instance bettiGradedAlgebra (X : (SmoothProjectiveScheme ℂ).FullSubcategory) :
    _root_.GradedAlgebra (bettiGrade X) where
  decompose' :=
    DirectSum.toAddMonoid (ι := ℕ) fun n : ℕ =>
      { toFun := fun x =>
          DirectSum.of (fun z : ℤ => bettiGrade X z) (n : ℤ)
            ⟨DirectSum.of (bettiNatPiece X) n x, of_mem_bettiGrade X n x⟩
        map_zero' := by
          have : (⟨DirectSum.of (bettiNatPiece X) n 0, of_mem_bettiGrade X n 0⟩ :
              bettiGrade X (n : ℤ)) = 0 := Subtype.ext (map_zero _)
          rw [this, map_zero]
        map_add' := fun x y => by
          have : (⟨DirectSum.of (bettiNatPiece X) n (x + y), of_mem_bettiGrade X n (x + y)⟩ :
              bettiGrade X (n : ℤ)) =
              ⟨DirectSum.of (bettiNatPiece X) n x, of_mem_bettiGrade X n x⟩ +
              ⟨DirectSum.of (bettiNatPiece X) n y, of_mem_bettiGrade X n y⟩ :=
            Subtype.ext (map_add _ x y)
          rw [this, map_add] }
  left_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      simp only [DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        DirectSum.coeAddMonoidHom_of]
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb]
  right_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of z x =>
      cases z with
      | ofNat n =>
        rcases x with ⟨v, hv⟩
        obtain ⟨y, rfl⟩ := hv
        simp only [DirectSum.coeAddMonoidHom_of, DirectSum.lof_eq_of, DirectSum.toAddMonoid_of,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rfl
      | negSucc n =>
        rcases x with ⟨v, hv⟩
        have hv0 : v = 0 := (Submodule.mem_bot ℚ).mp hv
        subst hv0
        simp only [DirectSum.coeAddMonoidHom_of]
        exact (map_zero (DirectSum.of (fun z : ℤ => bettiGrade X z) (Int.negSucc n))).symm
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb]
  one_mem := by
    rw [TopCat.one_singularCohomology]
    exact of_mem_bettiGrade X 0 _
  mul_mem i j a b ha hb := by
    cases i with
    | negSucc m =>
      have : a = 0 := (Submodule.mem_bot ℚ).mp ha
      rw [this, zero_mul]
      exact Submodule.zero_mem _
    | ofNat p =>
      cases j with
      | negSucc m =>
        have : b = 0 := (Submodule.mem_bot ℚ).mp hb
        rw [this, mul_zero]
        exact Submodule.zero_mem _
      | ofNat q =>
        obtain ⟨x, rfl⟩ := ha
        obtain ⟨y, rfl⟩ := hb
        rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, TopCat.of_mul_of_singularCohomology]
        exact of_mem_bettiGrade X (p + q) _

/-- The cup product on `bettiCohomology X` is graded commutative. -/
theorem bettiGradedComm (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (i j : ℤ)
    (a b : bettiCohomology X) (ha : a ∈ bettiGrade X i) (hb : b ∈ bettiGrade X j) :
    a * b = (Int.negOnePow (i * j) : ℤ) • (b * a) := by
  cases i with
  | negSucc m =>
    have : a = 0 := (Submodule.mem_bot ℚ).mp ha
    simp [this]
  | ofNat p =>
    cases j with
    | negSucc m =>
      have : b = 0 := (Submodule.mem_bot ℚ).mp hb
      simp [this]
    | ofNat q =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        TopCat.of_mul_of_singularCohomology, TopCat.of_mul_of_singularCohomology]
      have hcomm := (bettiSpace X).singularCup_gradedComm_tensorUnit ℚ
        (μ := (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (by simp [unitors_inv_equal])
        (p := q) (q := p) (n := q + p) rfl y x
      have hsign : (Int.negOnePow ((Int.ofNat p) * (Int.ofNat q)) : ℤ) = (-1 : ℤ) ^ (q * p) := by
        rw [Nat.mul_comm q p]
        change (Int.negOnePow ((p * q : ℕ) : ℤ) : ℤ) = (-1 : ℤ) ^ (p * q)
        rw [Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
        rfl
      rw [hsign, ← map_zsmul]
      have hswap : ∀ (m : ℕ) (hm : p + q = m),
          DirectSum.of (bettiNatPiece X) (p + q)
            ((bettiSpace X).singularCup ℚ (λ_ _).inv (λ_ _).hom p q (p + q) rfl x y) =
          DirectSum.of (bettiNatPiece X) m
            ((bettiSpace X).singularCup ℚ (λ_ _).inv (λ_ _).hom p q m hm x y) := by
        rintro _ rfl; rfl
      rw [hswap (q + p) (Nat.add_comm p q), hcomm]

/-- Pullback `f^* : H^*(Y(ℂ), ℚ) →ₐ[ℚ] H^*(X(ℂ), ℚ)` on rational Betti cohomology rings. -/
def bettiPull {X Y : (SmoothProjectiveScheme ℂ).FullSubcategory} (f : X ⟶ Y) :
    bettiCohomology Y →ₐ[ℚ] bettiCohomology X :=
  TopCat.singularCohomologyAlgHom (bettiMap f)

theorem bettiPull_of {X Y : (SmoothProjectiveScheme ℂ).FullSubcategory} (f : X ⟶ Y)
    (n : ℕ) (x : bettiNatPiece Y n) :
    bettiPull f (DirectSum.of (bettiNatPiece Y) n x) =
      DirectSum.of (bettiNatPiece X) n ((TopCat.singularCohomologyMap (bettiMap f) n).hom x) := by
  rw [bettiPull, TopCat.singularCohomologyAlgHom_of]

theorem bettiPull_id (X : (SmoothProjectiveScheme ℂ).FullSubcategory) :
    bettiPull (𝟙 X) = AlgHom.id ℚ (bettiCohomology X) := by
  rw [bettiPull, bettiMap_id, TopCat.singularCohomologyAlgHom_id]

theorem bettiPull_comp {X Y Z : (SmoothProjectiveScheme ℂ).FullSubcategory}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    bettiPull (f ≫ g) = (bettiPull f).comp (bettiPull g) := by
  rw [bettiPull, bettiMap_comp, TopCat.singularCohomologyAlgHom_comp]
  rfl

theorem bettiPull_grade {X Y : (SmoothProjectiveScheme ℂ).FullSubcategory} (f : X ⟶ Y)
    (n : ℤ) (a : bettiCohomology Y) (ha : a ∈ bettiGrade Y n) :
    bettiPull f a ∈ bettiGrade X n := by
  cases n with
  | negSucc m =>
    have : a = 0 := (Submodule.mem_bot ℚ).mp ha
    rw [this, map_zero]
    exact Submodule.zero_mem _
  | ofNat p =>
    obtain ⟨x, rfl⟩ := ha
    rw [DirectSum.lof_eq_of, bettiPull, TopCat.singularCohomologyAlgHom_of]
    exact of_mem_bettiGrade X p _

/-- Convert a Stacks invertible `𝒪_X`-module into a TauCeti `InvertibleSheaf`. -/
def toTauCetiInvertible {X : Scheme.{0}} (L : X.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
  ⟨L, by
    have : Stacks.Ample.IsInvertibleModule X L :=
      (Stacks.InvertibleRankOneScheme.isInvertibleModule_iff_isLocallyTrivial X L).2
        ((Stacks.InvertibleRankOneScheme.stacksIsInvertible_iff_isLocallyTrivial X L).1 hL)
    have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
        Nonempty (L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :=
      fun x => Stacks.InvertibleRankOneScheme.exists_mem_isoUnit_over X L x
    choose V hxV he using hloc
    let τ : TauCeti.SheafOfModules.LocalTrivializations.{0, 0, 0} L :=
      TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofForallMem X V hxV
        (fun x => (Classical.choice (he x)).symm)
    exact τ.isInvertible⟩

theorem toTauCetiInvertible_obj {X : Scheme.{0}} (L : X.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L) :
    (toTauCetiInvertible L hL).obj = L := by
  rfl

/-- The rational Betti first Chern class of a Stacks invertible sheaf on a smooth projective
complex scheme. -/
def bettiC1OfSheaf (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (L : X.obj.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf X.obj.left.ringCatSheaf.property L) :
    bettiNatPiece X 2 :=
  haveI : Smooth X.obj.hom := X.property.1
  haveI : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  haveI : IsSeparated X.obj.hom := inferInstance
  have hSep : X.obj.left.IsSeparated :=
    ⟨by rw [show Limits.terminal.from X.obj.left = X.obj.hom ≫ Limits.terminal.from _ from
      Limits.terminal.hom_ext _ _]; infer_instance⟩
  rationalAlgebraicLineBundleFirstChernClass X.obj hSep (toTauCetiInvertible L hL)

theorem bettiC1OfSheaf_eq (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (L : X.obj.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf X.obj.left.ringCatSheaf.property L)
    (hSep : X.obj.left.IsSeparated) :
    haveI : Smooth X.obj.hom := X.property.1
    haveI : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
    bettiC1OfSheaf X L hL =
      rationalAlgebraicLineBundleFirstChernClass X.obj hSep (toTauCetiInvertible L hL) := by
  rfl

theorem bettiC1OfSheaf_iso (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (L M : X.obj.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf X.obj.left.ringCatSheaf.property L)
    (hM : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf X.obj.left.ringCatSheaf.property M)
    (e : L ≅ M) :
    bettiC1OfSheaf X L hL = bettiC1OfSheaf X M hM := by
  have : Smooth X.obj.hom := X.property.1
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : IsSeparated X.obj.hom := inferInstance
  have hSep : X.obj.left.IsSeparated :=
    ⟨by rw [show Limits.terminal.from X.obj.left = X.obj.hom ≫ Limits.terminal.from _ from
      Limits.terminal.hom_ext _ _]; infer_instance⟩
  have : T2Space (ComplexPoint X.obj) := AlgebraicGeometry.IsProjective.complexPoint_t2Space
  have : SecondCountableTopology (ComplexPoint X.obj) :=
    generalAnalyticLineBundle_finite_type_second_countable X.obj
  exact rationalAlgebraicLineBundleFirstChernClass_isomorphism_invariance X.obj hSep
    (toTauCetiInvertible L hL) (toTauCetiInvertible M hM) (ObjectProperty.isoMk _ e)

theorem bettiC1OfSheaf_tensor (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (L M : X.obj.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf X.obj.left.ringCatSheaf.property L)
    (hM : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf X.obj.left.ringCatSheaf.property M)
    (hLM : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf X.obj.left.ringCatSheaf.property
      (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.obj.left.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.obj.left.presheaf
          (forget₂ CommRingCat RingCat) X.obj.left.ringCatSheaf.property⟩).obj L).obj M)) :
    bettiC1OfSheaf X _ hLM = bettiC1OfSheaf X L hL + bettiC1OfSheaf X M hM := by
  have : Smooth X.obj.hom := X.property.1
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : IsSeparated X.obj.hom := inferInstance
  have hSep : X.obj.left.IsSeparated :=
    ⟨by rw [show Limits.terminal.from X.obj.left = X.obj.hom ≫ Limits.terminal.from _ from
      Limits.terminal.hom_ext _ _]; infer_instance⟩
  have : T2Space (ComplexPoint X.obj) := AlgebraicGeometry.IsProjective.complexPoint_t2Space
  have : SecondCountableTopology (ComplexPoint X.obj) :=
    generalAnalyticLineBundle_finite_type_second_countable X.obj
  let e : (toTauCetiInvertible _ hLM).obj ≅
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        (toTauCetiInvertible L hL) (toTauCetiInvertible M hM)).obj :=
    Stacks.SheafOfModules.Tensor.sheafTensorObjIso _ L M ≪≫
      (TauCeti.SheafOfModules.tensorProductIso X.obj.left.sheaf L M).symm ≪≫
      eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj
        (toTauCetiInvertible L hL) (toTauCetiInvertible M hM)).symm
  have hiso := rationalAlgebraicLineBundleFirstChernClass_isomorphism_invariance X.obj hSep
    (toTauCetiInvertible _ hLM)
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
      (toTauCetiInvertible L hL) (toTauCetiInvertible M hM))
    (ObjectProperty.isoMk _ e)
  exact hiso.trans (rationalAlgebraicLineBundleFirstChernClass_tensor_additivity X.obj hSep
    (toTauCetiInvertible L hL) (toTauCetiInvertible M hM))

/-- The Betti first Chern class `c₁ : Pic(X) →+ H²(X(ℂ), ℚ)` in degree `2`. -/
def bettiC1Piece (X : (SmoothProjectiveScheme ℂ).FullSubcategory) :
    Stacks.AlgebraicGeometry.Scheme.picardGroup ((toScheme ℂ).obj X) →+ bettiNatPiece X 2 :=
  AddMonoidHom.mk'
    (fun x =>
      let h := Stacks.SheafOfModules.exists_picardClass_eq X.obj.left.presheaf
        X.obj.left.ringCatSheaf.property x
      bettiC1OfSheaf X h.choose h.choose_spec.choose)
    (fun x y => by
      obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.obj.left.presheaf
        X.obj.left.ringCatSheaf.property x
      obtain ⟨M, hM, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.obj.left.presheaf
        X.obj.left.ringCatSheaf.property y
      have : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf
          X.obj.left.ringCatSheaf.property L := hL
      have : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf
          X.obj.left.ringCatSheaf.property M := hM
      have hLM : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf
          X.obj.left.ringCatSheaf.property
          (((Stacks.SheafOfModules.Tensor.sheafTensor
            ⟨X.obj.left.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.obj.left.presheaf
              (forget₂ CommRingCat RingCat) X.obj.left.ringCatSheaf.property⟩).obj L).obj M) :=
        Stacks.SheafOfModules.isInvertible_tensorSheaf X.obj.left.presheaf
          X.obj.left.ringCatSheaf.property L M
      have h1 : ∀ (N : X.obj.left.Modules) (hN : Stacks.SheafOfModules.IsInvertible
            X.obj.left.presheaf X.obj.left.ringCatSheaf.property N),
          (let h := Stacks.SheafOfModules.exists_picardClass_eq X.obj.left.presheaf
            X.obj.left.ringCatSheaf.property (Stacks.SheafOfModules.picardClass _ _ N hN)
           bettiC1OfSheaf X h.choose h.choose_spec.choose) = bettiC1OfSheaf X N hN := by
        intro N hN
        dsimp only
        have hrep := (Stacks.SheafOfModules.exists_picardClass_eq X.obj.left.presheaf
          X.obj.left.ringCatSheaf.property
          (Stacks.SheafOfModules.picardClass _ _ N hN)).choose_spec.choose_spec
        obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).1 hrep
        exact bettiC1OfSheaf_iso X _ N _ hN e
      rw [Stacks.SheafOfModules.picardClass_tensorSheaf _ _ L M hL hM hLM,
        h1 _ hLM, h1 L hL, h1 M hM]
      exact bettiC1OfSheaf_tensor X L M hL hM hLM)

theorem bettiC1Piece_picardClass (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (L : X.obj.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf X.obj.left.ringCatSheaf.property L) :
    bettiC1Piece X (Stacks.SheafOfModules.picardClass _ _ L hL) = bettiC1OfSheaf X L hL := by
  dsimp only [bettiC1Piece, AddMonoidHom.mk'_apply]
  have hrep := (Stacks.SheafOfModules.exists_picardClass_eq X.obj.left.presheaf
    X.obj.left.ringCatSheaf.property
    (Stacks.SheafOfModules.picardClass _ _ L hL)).choose_spec.choose_spec
  obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).1 hrep
  exact bettiC1OfSheaf_iso X _ L _ hL e

/-- Canonical trivialization of the Tate twist by the trivial line `ℚ`. -/
def bettiUntwist (V : Type 0) [AddCommGroup V] [Module ℚ V] (n : ℤ) :
    tateTwist ℚ ℚ V n ≃ₗ[ℚ] V :=
  tateTwistCoordinates (LinearEquiv.refl ℚ ℚ) n

theorem bettiUntwist_tateTwistMap {V W : Type 0} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W) (n : ℤ) (x : tateTwist ℚ ℚ V n) :
    bettiUntwist W n (tateTwistMap (L := ℚ) f n x) = f (bettiUntwist V n x) := by
  rw [bettiUntwist, tateTwistCoordinates_map, ← bettiUntwist]

/-- The Betti first Chern class `c₁ : Pic(X) →+ H^*(X(ℂ), ℚ)(1)`. -/
def bettiC1 (X : (SmoothProjectiveScheme ℂ).FullSubcategory) :
    Stacks.AlgebraicGeometry.Scheme.picardGroup ((toScheme ℂ).obj X) →+
      tateTwist ℚ ℚ (bettiCohomology X) 1 :=
  ((bettiUntwist (bettiCohomology X) 1).symm.toLinearMap.toAddMonoidHom).comp
    ((DirectSum.of (bettiNatPiece X) 2).comp (bettiC1Piece X))

theorem bettiUntwist_bettiC1 (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (x : Stacks.AlgebraicGeometry.Scheme.picardGroup ((toScheme ℂ).obj X)) :
    bettiUntwist (bettiCohomology X) 1 (bettiC1 X x) =
      DirectSum.of (bettiNatPiece X) 2 (bettiC1Piece X x) := by
  exact (bettiUntwist (bettiCohomology X) 1).apply_symm_apply _

theorem bettiC1_mem (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (L : Stacks.AlgebraicGeometry.Scheme.picardGroup ((toScheme ℂ).obj X)) :
    bettiC1 X L ∈ LinearMap.range (tateTwistMap (L := ℚ) (bettiGrade X 2).subtype 1) := by
  refine ⟨(bettiUntwist (bettiGrade X 2) 1).symm
    ⟨_, of_mem_bettiGrade X 2 (bettiC1Piece X L)⟩, ?_⟩
  apply (bettiUntwist (bettiCohomology X) 1).injective
  rw [bettiUntwist, tateTwistCoordinates_map, ← bettiUntwist, LinearEquiv.apply_symm_apply]
  exact ((bettiUntwist (bettiCohomology X) 1).apply_symm_apply _).symm

/-- The data `(D0), (D1), (D2')` of rational Betti cohomology on smooth projective `ℂ`-schemes. -/
abbrev bettiFirstChernClassData : FirstChernClassData ℂ ℚ where
  tate := ℚ
  finrank_tate := Module.finrank_self ℚ
  H := bettiCohomology
  grade := bettiGrade
  graded_comm := bettiGradedComm
  pull := bettiPull
  pull_id := bettiPull_id
  pull_comp := bettiPull_comp
  pull_grade := bettiPull_grade
  c₁ := bettiC1
  c₁_mem := bettiC1_mem

end HodgeAtoms.BettiWeil
