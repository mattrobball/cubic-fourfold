module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth
import Hironaka.Scheme.BlowUp.Composite.Transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.lift_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_scalar_mul

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- (JOB 4b) The scaling action of the rank-one split torus on the affine
line over `Y`: `(λ, (y, c)) ↦ (y, λ * c)`. It preserves the centre ideal
`J + (t)` for every ideal sheaf `J` on `Y`, and the pullback of the
coordinate along the action is the weight-one character of the first
factor times the pullback along the second projection. -/
theorem exists_scalingAction_affineSpace {Y : Scheme.{0}} (y : Y ⟶ 𝐒) :
    ∃ act : ModObj 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)),
      (letI := act;
        (∀ (J : Y.IdealSheafData),
          (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
              ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
                (AffineSpace.toSpecMvPoly PUnit Y))).comap (γ[𝐆, (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]).left) =
            (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
              ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
                (AffineSpace.toSpecMvPoly PUnit Y))).comap
              (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left)) ∧
        (γ[𝐆, (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]).left.appTop (AffineSpace.coord Y PUnit.unit) =
          (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
              (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
            (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
              (AffineSpace.coord Y PUnit.unit) ∧
        (γ[𝐆, (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]).left ≫
            (AffineSpace PUnit Y ↘ Y) =
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
            (AffineSpace PUnit Y ↘ Y)) := by
  set yA : AffineSpace PUnit Y ⟶ 𝐒 := (AffineSpace PUnit Y ↘ Y) ≫ y with hyAdef
  have htopid : ∀ {V : Scheme} (x : Γ(V, ⊤)),
      V.presheaf.map ((⊤ : V.Opens).leTop.op) x = x := by
    intro V x
    rw [show ((⊤ : V.Opens).leTop.op) = 𝟙 (Opposite.op (⊤ : V.Opens)) from rfl]
    simp
  have hχeq : rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 =
      (TauCeti.DiagonalizableGroup.groupScheme_X_left K
        (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra K (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
          (MonoidAlgebra.single
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ))) 1) := by
    unfold rankOneTorusCharacterOnOpen
    simp only [Scheme.Hom.id_appTop, CategoryTheory.hom_id, RingHom.id_apply]
    rw [htopid]
    try rfl
  have hχprod : rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 *
      rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1) = 1 := by
    have h := rankOneTorusCharacterOnOpen_add (𝟙 𝐆.left) ⊤ (1 : ℤ) (-1 : ℤ)
    rw [show (1 : ℤ) + (-1) = 0 from by norm_num,
      rankOneTorusCharacterOnOpen_zero] at h
    exact h.symm
  have hχone : (η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) = 1 := by
    have hηη : η[𝐆] * η[𝐆] = η[𝐆] := by
      have hη1 : η[𝐆] = (1 : 𝟙_ (Over 𝐒) ⟶ 𝐆) := by
        rw [CategoryTheory.Hom.one_def]
        have htoUnit : CartesianMonoidalCategory.toUnit (𝟙_ (Over 𝐒)) = 𝟙 _ :=
          Subsingleton.elim _ _
        rw [htoUnit, Category.id_comp]
      rw [hη1, mul_one]
    have hxx : (η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) =
        (η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) := by
      have h := normalizedAffineScalarMul (TauCeti.SplitTorus.characterGroup (Fin 1))
        η[𝐆] η[𝐆] (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ))) (W := ⊤)
      rw [hηη, htopid, ← hχeq] at h
      exact h.symm
    have hxy : (η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1)) = 1 := by
      rw [← map_mul, hχprod, map_one]
    have h3 : (η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        ((η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1))) =
        (η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (η[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1)) := by
      rw [← mul_assoc, hxx]
    rw [hxy, mul_one] at h3
    exact h3
  have hχmul : (μ[𝐆]).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) =
      (fst 𝐆 𝐆).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (snd 𝐆 𝐆).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) := by
    have hfst_snd : fst 𝐆 𝐆 * snd 𝐆 𝐆 = μ[𝐆] := by
      have hlift : CartesianMonoidalCategory.lift (fst 𝐆 𝐆) (snd 𝐆 𝐆) = 𝟙 (𝐆 ⊗ 𝐆) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [CartesianMonoidalCategory.lift_fst, Category.id_comp]
        · rw [CartesianMonoidalCategory.lift_snd, Category.id_comp]
      rw [CategoryTheory.Hom.mul_def, hlift, Category.id_comp]
    have h := normalizedAffineScalarMul (TauCeti.SplitTorus.characterGroup (Fin 1))
      (fst 𝐆 𝐆) (snd 𝐆 𝐆) (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ)))
      (W := ⊤)
    rw [hfst_snd, htopid, htopid, htopid, ← hχeq] at h
    exact h
  set aLeft : (𝐆 ⊗ Over.mk yA).left ⟶ AffineSpace PUnit Y :=
    AffineSpace.homOfVector ((snd 𝐆 (Over.mk yA)).left ≫ (AffineSpace PUnit Y ↘ Y))
      (fun _ => (fst 𝐆 (Over.mk yA)).left.appTop
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (snd 𝐆 (Over.mk yA)).left.appTop
          (AffineSpace.coord Y PUnit.unit)) with haLeftdef
  have haLeft_over : aLeft ≫ (AffineSpace PUnit Y ↘ Y) =
      (snd 𝐆 (Over.mk yA)).left ≫ (AffineSpace PUnit Y ↘ Y) :=
    AffineSpace.homOfVector_over _ _
  have haLeft_coord : ∀ i : PUnit,
      aLeft.appTop (AffineSpace.coord Y i) =
        (fst 𝐆 (Over.mk yA)).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk yA)).left.appTop (AffineSpace.coord Y i) :=
    fun i => AffineSpace.homOfVector_appTop_coord _ _ i
  set a : 𝐆 ⊗ Over.mk yA ⟶ Over.mk yA :=
    Over.homMk aLeft (by
      show aLeft ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = (𝐆 ⊗ Over.mk yA).hom
      rw [← Category.assoc, haLeft_over, Category.assoc]
      exact (snd 𝐆 (Over.mk yA)).w) with hadef
  have haLeft_eq : a.left = aLeft := rfl
  have h1 : lift (toUnit (Over.mk yA) ≫ η[𝐆]) (𝟙 (Over.mk yA)) ≫ a = 𝟙 (Over.mk yA) := by
    have hfst : (lift (toUnit (Over.mk yA) ≫ η[𝐆]) (𝟙 (Over.mk yA))).left ≫
        (fst 𝐆 (Over.mk yA)).left =
        ((toUnit (Over.mk yA) ≫ η[𝐆])).left :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst _ _)
    have hsnd : (lift (toUnit (Over.mk yA) ≫ η[𝐆]) (𝟙 (Over.mk yA))).left ≫
        (snd 𝐆 (Over.mk yA)).left = Over.Hom.left (𝟙 (Over.mk yA)) :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd _ _)
    have key1 : (lift (toUnit (Over.mk yA) ≫ η[𝐆]) (𝟙 (Over.mk yA))).left.appTop
        ((fst 𝐆 (Over.mk yA)).left.appTop
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)) = 1 := by
      show ((lift (toUnit (Over.mk yA) ≫ η[𝐆]) (𝟙 (Over.mk yA))).left ≫
        (fst 𝐆 (Over.mk yA)).left).appTop
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) = 1
      rw [hfst]
      simp only [Over.comp_left, Scheme.Hom.comp_appTop,
        CategoryTheory.ConcreteCategory.comp_apply, hχone, map_one]
    have key2 : ∀ s : Γ(AffineSpace PUnit Y, ⊤),
        (lift (toUnit (Over.mk yA) ≫ η[𝐆]) (𝟙 (Over.mk yA))).left.appTop
          ((snd 𝐆 (Over.mk yA)).left.appTop s) =
          (Over.Hom.left (𝟙 (Over.mk yA))).appTop s := by
      intro s
      show ((lift (toUnit (Over.mk yA) ≫ η[𝐆]) (𝟙 (Over.mk yA))).left ≫
        (snd 𝐆 (Over.mk yA)).left).appTop s = _
      rw [hsnd]
    apply Over.OverMorphism.ext
    show (lift (toUnit (Over.mk yA) ≫ η[𝐆]) (𝟙 (Over.mk yA))).left ≫ aLeft =
      Over.Hom.left (𝟙 (Over.mk yA))
    apply AffineSpace.hom_ext
    · rw [Category.assoc, haLeft_over, ← Category.assoc, hsnd]
    · intro i
      simp only [Over.comp_left, Scheme.Hom.comp_appTop, CategoryTheory.ConcreteCategory.comp_apply, haLeft_coord, map_mul, key1, key2,
        one_mul, Over.id_left, Scheme.Hom.id_appTop, CategoryTheory.id_apply]
      rfl
  have h2 : (𝐆 ◁ a) ≫ a =
      (α_ 𝐆 𝐆 (Over.mk yA)).inv ≫ (μ[𝐆] ▷ Over.mk yA) ≫ a := by
    have hw_fst' : ((𝐆 ◁ a).left) ≫ (fst 𝐆 (Over.mk yA)).left =
        (fst 𝐆 (𝐆 ⊗ Over.mk yA)).left :=
      congrArg Over.Hom.left (whiskerLeft_fst ..)
    have hw_snd' : ((𝐆 ◁ a).left) ≫ (snd 𝐆 (Over.mk yA)).left =
        ((snd 𝐆 (𝐆 ⊗ Over.mk yA)) ≫ a).left :=
      congrArg Over.Hom.left (whiskerLeft_snd ..)
    have hwR_fst' : ((μ[𝐆] ▷ Over.mk yA).left) ≫ (fst 𝐆 (Over.mk yA)).left =
        (((fst (𝐆 ⊗ 𝐆) (Over.mk yA)) ≫ μ[𝐆])).left :=
      congrArg Over.Hom.left (whiskerRight_fst ..)
    have hwR_snd' : ((μ[𝐆] ▷ Over.mk yA).left) ≫ (snd 𝐆 (Over.mk yA)).left =
        (snd (𝐆 ⊗ 𝐆) (Over.mk yA)).left :=
      congrArg Over.Hom.left (whiskerRight_snd ..)
    have hα_fstfst' : ((α_ 𝐆 𝐆 (Over.mk yA)).inv).left ≫
        (fst (𝐆 ⊗ 𝐆) (Over.mk yA)).left ≫ (fst 𝐆 𝐆).left =
        (fst 𝐆 (𝐆 ⊗ Over.mk yA)).left :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.associator_inv_fst_fst ..)
    have hα_fstsnd' : ((α_ 𝐆 𝐆 (Over.mk yA)).inv).left ≫
        (fst (𝐆 ⊗ 𝐆) (Over.mk yA)).left ≫ (snd 𝐆 𝐆).left =
        ((snd 𝐆 (𝐆 ⊗ Over.mk yA)) ≫ (fst 𝐆 (Over.mk yA))).left :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.associator_inv_fst_snd ..)
    have hα_snd' : ((α_ 𝐆 𝐆 (Over.mk yA)).inv).left ≫
        (snd (𝐆 ⊗ 𝐆) (Over.mk yA)).left =
        ((snd 𝐆 (𝐆 ⊗ Over.mk yA)) ≫ (snd 𝐆 (Over.mk yA))).left :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.associator_inv_snd ..)
    have kfst : ∀ s : Γ(𝐆.left, ⊤),
        ((𝐆 ◁ a).left).appTop ((fst 𝐆 (Over.mk yA)).left.appTop s) =
          (fst 𝐆 (𝐆 ⊗ Over.mk yA)).left.appTop s := by
      intro s
      show (((𝐆 ◁ a).left) ≫ (fst 𝐆 (Over.mk yA)).left).appTop s = _
      rw [hw_fst']
    have ksnd : ∀ s : Γ(AffineSpace PUnit Y, ⊤),
        ((𝐆 ◁ a).left).appTop ((snd 𝐆 (Over.mk yA)).left.appTop s) =
          (snd 𝐆 (𝐆 ⊗ Over.mk yA)).left.appTop (aLeft.appTop s) := by
      intro s
      show (((𝐆 ◁ a).left) ≫ (snd 𝐆 (Over.mk yA)).left).appTop s = _
      rw [hw_snd']
      rfl
    have kμfst : ∀ s : Γ(𝐆.left, ⊤),
        ((μ[𝐆] ▷ Over.mk yA).left).appTop ((fst 𝐆 (Over.mk yA)).left.appTop s) =
          (((fst (𝐆 ⊗ 𝐆) (Over.mk yA)) ≫ μ[𝐆]).left).appTop s := by
      intro s
      show (((μ[𝐆] ▷ Over.mk yA).left) ≫ (fst 𝐆 (Over.mk yA)).left).appTop s = _
      rw [hwR_fst']
    have kμsnd : ∀ s : Γ(AffineSpace PUnit Y, ⊤),
        ((μ[𝐆] ▷ Over.mk yA).left).appTop ((snd 𝐆 (Over.mk yA)).left.appTop s) =
          (snd (𝐆 ⊗ 𝐆) (Over.mk yA)).left.appTop s := by
      intro s
      show (((μ[𝐆] ▷ Over.mk yA).left) ≫ (snd 𝐆 (Over.mk yA)).left).appTop s = _
      rw [hwR_snd']
    have kαfst : ∀ s : Γ(𝐆.left, ⊤),
        ((α_ 𝐆 𝐆 (Over.mk yA)).inv).left.appTop
          (((fst (𝐆 ⊗ 𝐆) (Over.mk yA)).left).appTop ((fst 𝐆 𝐆).left.appTop s)) =
          (fst 𝐆 (𝐆 ⊗ Over.mk yA)).left.appTop s := by
      intro s
      show (((α_ 𝐆 𝐆 (Over.mk yA)).inv).left ≫ (fst (𝐆 ⊗ 𝐆) (Over.mk yA)).left ≫
        (fst 𝐆 𝐆).left).appTop s = _
      rw [hα_fstfst']
    have kαsnd : ∀ s : Γ(𝐆.left, ⊤),
        ((α_ 𝐆 𝐆 (Over.mk yA)).inv).left.appTop
          (((fst (𝐆 ⊗ 𝐆) (Over.mk yA)).left).appTop ((snd 𝐆 𝐆).left.appTop s)) =
          ((snd 𝐆 (𝐆 ⊗ Over.mk yA)) ≫ (fst 𝐆 (Over.mk yA))).left.appTop s := by
      intro s
      show (((α_ 𝐆 𝐆 (Over.mk yA)).inv).left ≫ (fst (𝐆 ⊗ 𝐆) (Over.mk yA)).left ≫
        (snd 𝐆 𝐆).left).appTop s = _
      rw [hα_fstsnd']
    have kαsnd2 : ∀ s : Γ(AffineSpace PUnit Y, ⊤),
        ((α_ 𝐆 𝐆 (Over.mk yA)).inv).left.appTop
          ((snd (𝐆 ⊗ 𝐆) (Over.mk yA)).left.appTop s) =
          ((snd 𝐆 (𝐆 ⊗ Over.mk yA)) ≫ (snd 𝐆 (Over.mk yA))).left.appTop s := by
      intro s
      show (((α_ 𝐆 𝐆 (Over.mk yA)).inv).left ≫
        (snd (𝐆 ⊗ 𝐆) (Over.mk yA)).left).appTop s = _
      rw [hα_snd']
    apply Over.OverMorphism.ext
    show ((𝐆 ◁ a) ≫ a).left = (((α_ 𝐆 𝐆 (Over.mk yA)).inv ≫ (μ[𝐆] ▷ Over.mk yA)) ≫ a).left
    apply AffineSpace.hom_ext
    · simp only [Over.comp_left, haLeft_eq, Category.assoc, haLeft_over,
        reassoc_of% hw_snd', reassoc_of% hwR_snd', reassoc_of% hα_snd']
    · intro i
      simp only [haLeft_eq, Over.comp_left, Scheme.Hom.comp_appTop, CategoryTheory.ConcreteCategory.comp_apply, haLeft_coord,
        map_mul, kfst, ksnd, kμfst, kμsnd, kαfst, kαsnd, kαsnd2, hχmul, mul_assoc]
  have hinv : ∀ J : Y.IdealSheafData,
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap aLeft) =
        (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap
          (snd 𝐆 (Over.mk yA)).left) := by
    intro J
    rw [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_sup]
    congr 1
    · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, haLeft_over]
    · have key : ∀ φ : (𝐆 ⊗ Over.mk yA).left ⟶ AffineSpace PUnit Y,
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
              (AffineSpace.toSpecMvPoly PUnit Y)).comap φ =
          (specIdealSheaf (Ideal.span {φ.appTop (AffineSpace.coord Y PUnit.unit)})).comap
              (𝐆 ⊗ Over.mk yA).left.toSpecΓ := by
        intro φ
        have hφ : φ = AffineSpace.homOfVector (φ ≫ (AffineSpace PUnit Y ↘ Y))
            (fun i => φ.appTop (AffineSpace.coord Y i)) := by
          apply AffineSpace.hom_ext
          · simp [AffineSpace.homOfVector_over]
          · intro i
            simp [AffineSpace.homOfVector_appTop_coord]
        rw [← Scheme.IdealSheafData.comap_comp, hφ, AffineSpace.homOfVector_toSpecMvPoly,
          AffineSpace.homOfVector_appTop_coord]
        show (specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            ((𝐆 ⊗ Over.mk yA).left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom
                ((algebraMap ℤ Γ((𝐆 ⊗ Over.mk yA).left, ⊤)).comp
                  ULift.ringEquiv.toRingHom)
                (fun i => φ.appTop (AffineSpace.coord Y i))))) =
          (specIdealSheaf (Ideal.span {φ.appTop (AffineSpace.coord Y PUnit.unit)})).comap
            (𝐆 ⊗ Over.mk yA).left.toSpecΓ
        rw [Scheme.IdealSheafData.comap_comp, AlgebraicGeometry.comap_specIdealSheaf_Spec_map]
        congr 2
        rw [Ideal.map_span, Set.image_singleton]
        congr 1
        simp
      rw [key aLeft, key (snd 𝐆 (Over.mk yA)).left, haLeft_coord]
      have hu : IsUnit ((fst 𝐆 (Over.mk yA)).left.appTop
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)) :=
        ⟨⟨_, (fst 𝐆 (Over.mk yA)).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1)),
          by rw [← map_mul, hχprod, map_one],
          by rw [← map_mul, mul_comm, hχprod, map_one]⟩, rfl⟩
      obtain ⟨u, hu⟩ := hu
      congr 2
      rw [← hu, ← Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_eq_top.mpr (Units.isUnit u), Ideal.top_mul]
  refine ⟨ModObj.mk a ?_ ?_, ?_⟩
  · change (η[𝐆] ▷ Over.mk yA) ≫ a = (λ_ (Over.mk yA)).hom
    have h3 : η[𝐆] ▷ Over.mk yA =
        (λ_ (Over.mk yA)).hom ≫ lift (toUnit (Over.mk yA) ≫ η[𝐆]) (𝟙 (Over.mk yA)) := by
      ext
      · rw [whiskerRight_fst, Category.assoc, lift_fst, ← Category.assoc]
        exact congrArg Over.Hom.left (congrArg (· ≫ η[𝐆]) (toUnit_unique _ _))
      · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id, leftUnitor_hom]
    rw [h3, Category.assoc, h1, Category.comp_id]
  · change (μ[𝐆] ▷ Over.mk yA) ≫ a =
      (α_ 𝐆 𝐆 (Over.mk yA)).hom ≫ (𝐆 ◁ a) ≫ a
    rw [h2, Iso.hom_inv_id_assoc]
  · exact ⟨fun J => hinv J, haLeft_coord PUnit.unit, haLeft_over⟩

/-- (JOB 4b) The scaling action lifts to the blow-up of
`J + (t)` on `Y × A¹`, making the blow-up morphism equivariant; the
statement includes the invariance of the centre and the coordinate
pullback formula for the action on `Y × A¹`. -/
theorem exists_scalingAction_blowUp {Y W : Scheme.{0}} (y : Y ⟶ 𝐒)
    (J : Y.IdealSheafData) (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w) :
    ∃ (actY : ModObj 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)))
      (actW : ModObj 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))),
      (letI := actY;
        (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
            ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
              (AffineSpace.toSpecMvPoly PUnit Y))).comap (γ[𝐆, (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]).left) =
          (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
            ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
              (AffineSpace.toSpecMvPoly PUnit Y))).comap
            (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left) ∧
        (γ[𝐆, (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]).left.appTop (AffineSpace.coord Y PUnit.unit) =
          (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
              (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
            (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
              (AffineSpace.coord Y PUnit.unit) ∧
        (γ[𝐆, (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]).left ≫
            (AffineSpace PUnit Y ↘ Y) =
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
            (AffineSpace PUnit Y ↘ Y)) ∧
      (letI := actW;
        (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)] ≫
            (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) =
          (𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))) ≫
            (letI := actY; γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]))) := by
  obtain ⟨actY, hinvY, hcoordY, hoverY⟩ := exists_scalingAction_affineSpace y
  letI := actY
  have hsm : Smooth 𝐆.hom := by
    refine (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff K (ringExpChar K) _).mpr ?_
    intro g hg
    have hp : ringExpChar K ≠ 0 := by
      rcases expChar_is_prime_or_one (R := K) (q := ringExpChar K) with h | h
      · exact h.pos.ne'
      · rw [h]; norm_num
    obtain ⟨f, rfl⟩ : ∃ f : (Fin 1) →₀ ℤ, Multiplicative.ofAdd f = g :=
      ⟨Multiplicative.toAdd g, by simp⟩
    have hg' : (Multiplicative.ofAdd f : Multiplicative ((Fin 1) →₀ ℤ)) ^
        (ringExpChar K) = 1 := hg
    have hf : (ringExpChar K) • f = 0 := by
      have h := congrArg Multiplicative.toAdd hg'
      simpa using h
    have h0 : f = 0 := by
      refine Finsupp.ext fun i => ?_
      have hi := Finsupp.ext_iff.mp hf i
      simp only [Finsupp.smul_apply, Finsupp.zero_apply, nsmul_eq_mul] at hi
      rw [Finsupp.zero_apply]
      exact (mul_eq_zero.mp hi).resolve_left (fun h => hp (Int.natCast_eq_zero.mp h))
    show Multiplicative.ofAdd f = Multiplicative.ofAdd (0 : (Fin 1) →₀ ℤ)
    rw [h0]
  have hflat : Flat 𝐆.hom := inferInstance
  have hinv : (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap
      (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left) =
    (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap
      (pullback.snd 𝐆.hom ((AffineSpace PUnit Y ↘ Y) ≫ y))) := by
    have h := hinvY J
    rw [Over.snd_left] at h
    exact h
  have hunit : lift (toUnit (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ η[𝐆])
        (𝟙 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))) ≫
      γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)] =
      𝟙 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) := by
    have h0 : (η[𝐆] ▷ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) ≫
        γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)] =
        (λ_ (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).hom :=
      ModObj.one_smul (M := 𝐆) (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))
    have h1 : lift (toUnit (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ η[𝐆])
          (𝟙 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))) =
        (λ_ (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).inv ≫
          (η[𝐆] ▷ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) := by ext <;> simp
    rw [h1, Category.assoc, h0, Iso.inv_hom_id]
  have hassoc : (𝐆 ◁ γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]) ≫
        γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)] =
      (α_ 𝐆 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).inv ≫
        (μ[𝐆] ▷ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) ≫
          γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)] := by
    have h0 : (μ[𝐆] ▷ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) ≫
        γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)] =
        (α_ 𝐆 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫
          (𝐆 ◁ γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]) ≫
            γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)] :=
      ModObj.mul_smul (M := 𝐆) (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))
    rw [h0, Iso.inv_hom_id_assoc]
  obtain ⟨σ, hσ, hσ1, hσm, -⟩ := exists_blowUp_action_lift
    ((AffineSpace PUnit Y ↘ Y) ≫ y) (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) 𝐆.hom
    ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
      ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
        (AffineSpace.toSpecMvPoly PUnit Y))) w hw rfl
    γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)] η[𝐆] μ[𝐆] hunit hassoc hinv
  have hunitW : (η[𝐆] ▷ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ σ =
      (λ_ (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom := by
    have h1 : lift (toUnit (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ η[𝐆])
          (𝟙 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) =
        (λ_ (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).inv ≫
          (η[𝐆] ▷ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) := by ext <;> simp
    have h3 : η[𝐆] ▷ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) =
        (λ_ (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫
          lift (toUnit (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ η[𝐆])
            (𝟙 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) := by
      simp only [h1, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [h3, Category.assoc, hσ1, Category.comp_id]
  have hassocW : (μ[𝐆] ▷ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ σ =
      (α_ 𝐆 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ (𝐆 ◁ σ) ≫ σ := by
    have hσm' : (𝐆 ◁ σ) ≫ σ =
        (α_ 𝐆 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).inv ≫
          (μ[𝐆] ▷ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ σ := hσm
    rw [hσm', Iso.hom_inv_id_assoc]
  let actW : ModObj 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) :=
    ModObj.mk σ hunitW hassocW
  refine ⟨actY, actW, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact hinvY J
  · exact hcoordY
  · exact hoverY
  · exact hσ

end HodgeAtoms
