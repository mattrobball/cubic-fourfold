module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.Tower
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.Map
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.TowerChow
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.IteratedChernCap
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.ProjectiveBundleRelation
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.ChowSteps
public import StacksFrontier.AlgebraicGeometry.Chow.BoundedDeltaDimension
public import StacksFrontier.AlgebraicGeometry.WeilDeRham.ProjectiveSpacePointClass
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistDegreeOne
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.SelfProdUnderlying
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.TautologicalRankTwo
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.proj_model_tower
import StacksFrontier.AlgebraicGeometry.WeilDeRham.ProjectiveSpacePointClass
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import StacksFrontier.CategoryTheory.Sites.SliceTopos.OverFunctorIso

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Bicategory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u v

/-- The polynomial model of `n`-dimensional projective space over a field, with coordinates
indexed by `ULift (Fin (n + 1))`, as an object over `Spec K`. -/
abbrev P_std (K : Type u) [Field K] (n : ℕ) :
    Over (AlgebraicGeometry.Spec (CommRingCat.of K)) :=
  Over.mk (AlgebraicGeometry.Proj.toSpecZero
      (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K) ≫
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom
      ((ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin (n + 1))) K).symm.toRingHom)))

/-- The `r`-fold self-product of the standard projective space over `Spec K`. -/
abbrev productProjOver (K : Type u) [Field K] (n r : ℕ) :
    Over (AlgebraicGeometry.Spec (CommRingCat.of K)) :=
  ∏ᶜ (fun _ : ULift.{u} (Fin r) => P_std K n)

/-- The underlying scheme of the `r`-fold product of standard projective spaces. -/
abbrev X_r (K : Type u) [Field K] (n r : ℕ) : Scheme.{u} :=
  (productProjOver K n r).left

/-- The structure morphism of the `r`-fold product to `Spec K`. -/
abbrev sX_r (K : Type u) [Field K] (n r : ℕ) :
    X_r K n r ⟶ AlgebraicGeometry.Spec (CommRingCat.of K) :=
  (productProjOver K n r).hom

/-- Reindexing a constant product along an equivalence of index types. -/
def piCongrIso {α β : Type*} (e : α ≃ β) {C : Type u} [Category.{v} C] (A : C)
    [HasProduct (fun _ : α => A)] [HasProduct (fun _ : β => A)] :
    (∏ᶜ fun _ : α => A) ≅ (∏ᶜ fun _ : β => A) where
  hom := Pi.lift fun b => Pi.π (fun _ : α => A) (e.symm b)
  inv := Pi.lift fun a => Pi.π (fun _ : β => A) (e a)
  hom_inv_id := by
    apply Pi.hom_ext
    intro a
    rw [Category.assoc]
    rw [Pi.lift_comp_π]
    rw [Pi.lift_comp_π]
    simp
  inv_hom_id := by
    apply Pi.hom_ext
    intro b
    rw [Category.assoc]
    rw [Pi.lift_comp_π]
    rw [Pi.lift_comp_π]
    simp

theorem piCongrIso_hom_π {α β : Type*} (e : α ≃ β) {C : Type u} [Category.{v} C] (A : C)
    [HasProduct (fun _ : α => A)] [HasProduct (fun _ : β => A)] (b : β) :
    (piCongrIso e A).hom ≫ Pi.π (fun _ : β => A) b =
      Pi.π (fun _ : α => A) (e.symm b) :=
  Pi.lift_comp_π _ b

theorem piCongrIso_inv_π {α β : Type*} (e : α ≃ β) {C : Type u} [Category.{v} C] (A : C)
    [HasProduct (fun _ : α => A)] [HasProduct (fun _ : β => A)] (a : α) :
    (piCongrIso e A).inv ≫ Pi.π (fun _ : α => A) a =
      Pi.π (fun _ : β => A) (e a) :=
  Pi.lift_comp_π _ a

/-- A `Fin (r + 1)`-fold constant product peels off its zeroth factor. -/
def finSuccProdIso {C : Type u} [Category.{v} C] (A : C) (r : ℕ)
    [HasProduct (fun _ : Fin (r + 1) => A)] [HasProduct (fun _ : Fin r => A)]
    [HasBinaryProduct A (∏ᶜ fun _ : Fin r => A)] :
    (∏ᶜ fun _ : Fin (r + 1) => A) ≅ A ⨯ (∏ᶜ fun _ : Fin r => A) where
  hom := prod.lift (Pi.π (fun _ : Fin (r + 1) => A) 0)
      (Pi.lift fun i : Fin r => Pi.π (fun _ : Fin (r + 1) => A) i.succ)
  inv := Pi.lift fun j : Fin (r + 1) =>
      Fin.cases (prod.fst (X := A) (Y := ∏ᶜ fun _ : Fin r => A))
        (fun i => prod.snd ≫ Pi.π (fun _ : Fin r => A) i) j
  hom_inv_id := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc]
    rw [Pi.lift_comp_π]
    refine Fin.cases ?_ ?_ j
    · simp [prod.lift_fst]
    · intro i
      simp [prod.lift_snd, Pi.lift_comp_π]
  inv_hom_id := by
    apply prod.hom_ext
    · simp [Pi.lift_comp_π, prod.lift_fst]
    · apply Pi.hom_ext
      intro i
      simp [Pi.lift_comp_π, prod.lift_snd]

theorem finSuccProdIso_hom_fst {C : Type u} [Category.{v} C] (A : C) (r : ℕ)
    [HasProduct (fun _ : Fin (r + 1) => A)] [HasProduct (fun _ : Fin r => A)]
    [HasBinaryProduct A (∏ᶜ fun _ : Fin r => A)] :
    (finSuccProdIso A r).hom ≫ prod.fst = Pi.π (fun _ : Fin (r + 1) => A) 0 := by
  simp [finSuccProdIso]

theorem finSuccProdIso_hom_snd {C : Type u} [Category.{v} C] (A : C) (r : ℕ)
    [HasProduct (fun _ : Fin (r + 1) => A)] [HasProduct (fun _ : Fin r => A)]
    [HasBinaryProduct A (∏ᶜ fun _ : Fin r => A)] :
    (finSuccProdIso A r).hom ≫ prod.snd =
      Pi.lift fun i : Fin r => Pi.π (fun _ : Fin (r + 1) => A) i.succ := by
  simp [finSuccProdIso]

theorem finSuccProdIso_hom_snd_π {C : Type u} [Category.{v} C] (A : C) (r : ℕ)
    [HasProduct (fun _ : Fin (r + 1) => A)] [HasProduct (fun _ : Fin r => A)]
    [HasBinaryProduct A (∏ᶜ fun _ : Fin r => A)] (i : Fin r) :
    (finSuccProdIso A r).hom ≫ prod.snd ≫ Pi.π (fun _ : Fin r => A) i =
      Pi.π (fun _ : Fin (r + 1) => A) i.succ := by
  rw [← Category.assoc, finSuccProdIso_hom_snd, Pi.lift_comp_π]

/-- Peeling the zeroth projective factor off the `(r + 1)`-fold product. -/
def productProjStepOverIso (K : Type u) [Field K] (n r : ℕ) :
    productProjOver K n (r + 1) ≅
      P_std K n ⨯ productProjOver K n r :=
  (piCongrIso (Equiv.ulift : ULift.{u} (Fin (r + 1)) ≃ Fin (r + 1))
      (P_std K n)) ≪≫
    (finSuccProdIso (P_std K n) r) ≪≫
    (prod.mapIso (Iso.refl (P_std K n))
      (piCongrIso (Equiv.ulift : ULift.{u} (Fin r) ≃ Fin r) (P_std K n)).symm)

theorem productProjStepOverIso_hom_fst (K : Type u) [Field K] (n r : ℕ) :
    (productProjStepOverIso K n r).hom ≫ prod.fst =
      Pi.π (fun _ : ULift.{u} (Fin (r + 1)) => P_std K n) (ULift.up 0) := by
  simp [productProjStepOverIso, piCongrIso_hom_π, finSuccProdIso_hom_fst,
    prod.mapIso_hom, prod.map_fst]

theorem productProjStepOverIso_hom_snd_π (K : Type u) [Field K] (n r : ℕ) (i : Fin r) :
    (productProjStepOverIso K n r).hom ≫ prod.snd ≫
        Pi.π (fun _ : ULift.{u} (Fin r) => P_std K n) (ULift.up i) =
      Pi.π (fun _ : ULift.{u} (Fin (r + 1)) => P_std K n) (ULift.up i.succ) := by
  simp [productProjStepOverIso, piCongrIso_hom_π, piCongrIso_inv_π,
    finSuccProdIso_hom_snd_π, prod.mapIso_hom, prod.map_snd, Pi.lift_comp_π]

/-- Projection from the `(r + 1)`-fold product to the first `r` factors. -/
def productProjPr₁ (K : Type u) [Field K] (n r : ℕ) :
    X_r K n (r + 1) ⟶ X_r K n r :=
  (productProjStepOverIso K n r).hom.left ≫
    (prod.snd (X := P_std K n) (Y := productProjOver K n r)).left

/-- Projection from the `(r + 1)`-fold product to the zeroth projective factor. -/
def productProjPr₂ (K : Type u) [Field K] (n r : ℕ) :
    X_r K n (r + 1) ⟶ (P_std K n).left :=
  (productProjStepOverIso K n r).hom.left ≫
    (prod.fst (X := P_std K n) (Y := productProjOver K n r)).left

/-- The `j`-th projection from the `r`-fold product to the standard projective space. -/
def productProjPi (K : Type u) [Field K] (n r : ℕ) (j : Fin r) :
    X_r K n r ⟶ (P_std K n).left :=
  (Pi.π (fun _ : ULift.{u} (Fin r) => P_std K n) (ULift.up j)).left

theorem productProjPr₁_comp_sX (K : Type u) [Field K] (n r : ℕ) :
    productProjPr₁ K n r ≫ sX_r K n r = sX_r K n (r + 1) := by
  have hstep := (productProjStepOverIso K n r).hom.w
  have hsnd := (prod.snd (X := P_std K n) (Y := productProjOver K n r)).w
  simp only [productProjPr₁, Category.assoc]
  rw [hsnd]
  exact hstep

theorem productProjPr₂_comp_hom (K : Type u) [Field K] (n r : ℕ) :
    productProjPr₂ K n r ≫ (P_std K n).hom = sX_r K n (r + 1) := by
  have hstep := (productProjStepOverIso K n r).hom.w
  have hfst := (prod.fst (X := P_std K n) (Y := productProjOver K n r)).w
  simp only [productProjPr₂, Category.assoc]
  rw [hfst]
  exact hstep

theorem productProjPr₂_eq_pi_zero (K : Type u) [Field K] (n r : ℕ) :
    productProjPr₂ K n r = productProjPi K n (r + 1) 0 := by
  have h := productProjStepOverIso_hom_fst K n r
  simpa [productProjPr₂, productProjPi] using congrArg Over.Hom.left h

theorem productProjPr₁_comp_pi (K : Type u) [Field K] (n r : ℕ) (i : Fin r) :
    productProjPr₁ K n r ≫ productProjPi K n r i =
      productProjPi K n (r + 1) i.succ := by
  have h := productProjStepOverIso_hom_snd_π K n r i
  simpa [productProjPr₁, productProjPi, Category.assoc] using congrArg Over.Hom.left h

theorem productProjPr_isPullback (K : Type u) [Field K] (n r : ℕ) :
    IsPullback (productProjPr₂ K n r) (productProjPr₁ K n r)
      (P_std K n).hom (sX_r K n r) := by
  let B := productProjOver K n r
  let A := P_std K n
  have hbase : IsPullback (prod.fst (X := A) (Y := B)).left
      (prod.snd (X := A) (Y := B)).left A.hom B.hom :=
    Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (prod.fst (X := A) (Y := B)) (prod.snd (X := A) (Y := B)))
      (prodIsProd A B)
  let eTop : X_r K n (r + 1) ≅ (A ⨯ B).left :=
    (Over.forget _).mapIso (productProjStepOverIso K n r)
  refine IsPullback.of_iso' hbase eTop (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl

/-- The twisting sheaf pulled back from the `j`-th projective factor. -/
def productProjLine (K : Type u) [Field K] (n r : ℕ) (j : Fin r) :
    (X_r K n r).Modules :=
  (Scheme.Modules.pullback (productProjPi K n r j)).obj
    (AlgebraicGeometry.Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K) 1)

theorem productProjLine_eq (K : Type u) [Field K] (n r : ℕ) (j : Fin r) :
    productProjLine K n r j =
      (Scheme.Modules.pullback (productProjPi K n r j)).obj
        (AlgebraicGeometry.Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K) 1) := by
  unfold productProjLine
  rfl

/-- The pullback of the twisting sheaf from a projective factor is invertible. -/
instance productProjLine_isInvertible (K : Type u) [Field K] (n r : ℕ) (j : Fin r) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      (X_r K n r).sheaf.obj (X_r K n r).ringCatSheaf.property (productProjLine K n r j) := by
  classical
  let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K
  have hgen : Algebra.adjoin (A 0) (A 1 : Set (MvPolynomial (ULift.{u} (Fin (n + 1))) K)) = ⊤ :=
    Stacks.MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (ULift.{u} (Fin (n + 1))) K
  have hInvStacks : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj A).sheaf.obj (AlgebraicGeometry.Proj A).ringCatSheaf.property
      (Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf A 1) :=
    Stacks.AlgebraicGeometry.ProjDegreeOne.isInvertible_twistingSheaf A hgen 1
  obtain ⟨eIso⟩ := stacksTwistingSheaf_nonempty_iso_tauCeti
    (S := MvPolynomial (ULift.{u} (Fin (n + 1))) K)
    (σ := Submodule K (MvPolynomial (ULift.{u} (Fin (n + 1))) K)) A 1
  have hInvTau : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj A).sheaf.obj (AlgebraicGeometry.Proj A).ringCatSheaf.property
      (AlgebraicGeometry.Proj.twistingSheaf A 1) :=
    Stacks.UFDExtensionGlobal.isInvertible_of_iso eIso hInvStacks
  exact Stacks.RelativeProj.isInvertible_pullback_obj (productProjPi K n r j)
    (AlgebraicGeometry.Proj.twistingSheaf A 1) hInvTau

/-- The standard projective factor is locally of finite type over `Spec K`. -/
theorem locallyOfFiniteType_P_std (K : Type u) [Field K] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (P_std K n).hom := by
  obtain ⟨hLft, _, _⟩ :=
    Stacks.WeilDeRham.locallyOfFiniteType_flat_relativeDimension_of_isProjectiveTower
      (isProjectiveTower_projMvPolynomial K n)
  exact hLft

/-- The projection forgetting the zeroth projective factor is locally of finite type. -/
theorem locallyOfFiniteType_productProjPr₁ (K : Type u) [Field K] (n r : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (productProjPr₁ K n r) :=
  AlgebraicGeometry.locallyOfFiniteType_isStableUnderBaseChange.of_isPullback
    (productProjPr_isPullback K n r) (locallyOfFiniteType_P_std K n)

theorem locallyOfFiniteType_sX_r_aux (K : Type u) [Field K] (n : ℕ) :
    ∀ r, AlgebraicGeometry.LocallyOfFiniteType (sX_r K n r)
  | 0 => by
      have hterm : IsTerminal (productProjOver K n 0) := by
        let F : Discrete (ULift.{u} (Fin 0)) ⥤
            Over (AlgebraicGeometry.Spec (CommRingCat.of K)) :=
          Discrete.functor (fun _ : ULift.{u} (Fin 0) => P_std K n)
        exact (CategoryTheory.Limits.isLimitEquivIsTerminalOfIsEmpty
          (C := Over (AlgebraicGeometry.Spec (CommRingCat.of K)))
          (F := F)
          (Fan.mk (∏ᶜ fun _ : ULift.{u} (Fin 0) => P_std K n)
            (Pi.π (fun _ : ULift.{u} (Fin 0) => P_std K n)))).toFun
          (productIsProduct (fun _ : ULift.{u} (Fin 0) => P_std K n))
      haveI : IsIso (sX_r K n 0) := Stacks.CategoryTheory.Over.isIso_hom_of_isTerminal hterm
      infer_instance
  | r + 1 => by
      haveI : AlgebraicGeometry.LocallyOfFiniteType (productProjPr₁ K n r) :=
        locallyOfFiniteType_productProjPr₁ K n r
      haveI : AlgebraicGeometry.LocallyOfFiniteType (sX_r K n r) :=
        locallyOfFiniteType_sX_r_aux K n r
      rw [← productProjPr₁_comp_sX K n r]
      infer_instance

instance locallyOfFiniteType_sX_r (K : Type u) [Field K] (n r : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (sX_r K n r) :=
  locallyOfFiniteType_sX_r_aux K n r

/-- Auxiliary iterated cap product over a list of factors. -/
def monomialCapAux (K : Type u) [Field K] (n r : ℕ) (α : Fin r → ℕ) :
    (l : List (Fin r)) → (d : ℤ) →
      Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r) d →+
        Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
          (d - (l.map (fun j => (α j : ℤ))).sum)
  | [], d =>
      (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
        (by simp)).toAddMonoidHom
  | j :: l, d =>
      (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
        (by
          rw [List.map_cons, List.sum_cons]
          ring)).toAddMonoidHom.comp
        ((Stacks.Chow.capPow (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
            (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
              (productProjLine K n r j)) (α j) (d - (l.map (fun i => (α i : ℤ))).sum)
            ((d - (l.map (fun i => (α i : ℤ))).sum) - (α j : ℤ)) (by ring)).comp
          (monomialCapAux K n r α l d))

/-- Cap a class with the monomial indicated by the exponents `α` in the character-line Chern
classes of all projective factors. -/
def monomialCap (K : Type u) [Field K] (n : ℕ) : (r : ℕ) → (α : Fin r → ℕ) →
    Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
        ((r * n : ℕ) : ℤ) →+
      Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
        (((r * n : ℕ) : ℤ) - ∑ j : Fin r, (α j : ℤ))
  | 0, α =>
      (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n 0)
        (by simp)).toAddMonoidHom
  | r + 1, α =>
      (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
        (by
          rw [Fin.sum_univ_def, List.finRange_succ])).toAddMonoidHom.comp
        (monomialCapAux K n (r + 1) α (0 :: (List.finRange r).map Fin.succ)
          (((r + 1) * n : ℕ) : ℤ))

theorem monomialCapAux_nil (K : Type u) [Field K] (n r : ℕ) (α : Fin r → ℕ) (d : ℤ) :
    monomialCapAux K n r α [] d =
      (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
        (by simp)).toAddMonoidHom := by
  unfold monomialCapAux
  rfl

theorem monomialCapAux_cons (K : Type u) [Field K] (n r : ℕ) (α : Fin r → ℕ)
    (j : Fin r) (l : List (Fin r)) (d : ℤ) :
    monomialCapAux K n r α (j :: l) d =
      (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
        (by
          rw [List.map_cons, List.sum_cons]
          ring)).toAddMonoidHom.comp
        ((Stacks.Chow.capPow (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
            (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
              (productProjLine K n r j)) (α j) (d - (l.map (fun i => (α i : ℤ))).sum)
            ((d - (l.map (fun i => (α i : ℤ))).sum) - (α j : ℤ)) (by ring)).comp
          (monomialCapAux K n r α l d)) := by
  simp only [monomialCapAux]

theorem monomialCap_zero_apply (K : Type u) [Field K] (n : ℕ) (α : Fin 0 → ℕ) :
    monomialCap K n 0 α =
      (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n 0)
        (by simp)).toAddMonoidHom := by
  unfold monomialCap
  rfl

theorem monomialCap_succ (K : Type u) [Field K] (n r : ℕ) (α : Fin (r + 1) → ℕ) :
    monomialCap K n (r + 1) α =
      (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
        (by
          rw [Fin.sum_univ_def, List.finRange_succ])).toAddMonoidHom.comp
        (monomialCapAux K n (r + 1) α (0 :: (List.finRange r).map Fin.succ)
          (((r + 1) * n : ℕ) : ℤ)) := by
  simp only [monomialCap]

end HodgeAtoms.Stack
