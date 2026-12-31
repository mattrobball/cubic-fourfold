module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.hfactor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
public import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import Hironaka.Scheme.BlowUp.InvertibleSheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "sliceInf" => fun (Y : Over S) =>
  CartesianMonoidalCategory.lift (𝟙 Y)
    (toUnit Y ≫ scalingActionEndpoint (B := S) (1 : Fin 2))

/-- The infinity slice is compatible with inclusion of the center times the projective line. -/
theorem sliceInfinity_comp_tensor_id (X : Over S) (I : X.left.IdealSheafData) :
    sliceInf Z[X,I] ≫
        ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline) =
      (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ≫ sliceInf X := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.id_comp, Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.comp_id]
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
      CartesianMonoidalCategory.lift_snd, Category.assoc,
      CartesianMonoidalCategory.lift_snd]
    exact congrArg (fun f => f ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
      (toUnit_unique ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ≫ toUnit X)
        (toUnit Z[X,I]))

/-- Pulling back the center ideal to the infinity slice gives the unit ideal. -/
theorem masterBlowupCentre_comap_sliceInfinity_eq_top (X : Over S) (I : X.left.IdealSheafData) :
    (masterBlowupCentre X I).comap
      (((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ≫ sliceInf X).left) = ⊤ := by
  let a : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  let e0 : 𝟙_ (Over S) ⟶ Pline := scalingActionEndpoint (B := S) (0 : Fin 2)
  let jZero : Z[X,I] ⊗ 𝟙_ (Over S) ⟶ X ⊗ Pline := a ⊗ₘ e0
  have hCker : masterBlowupCentre X I = jZero.left.ker := by
    rw [masterBlowupCentre_def]
  have hSec : IsClosedImmersion e0.left := by
    have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
    exact Scheme.Hom.isClosedImmersion_of_comp_eq_id _
      (by simpa using Over.w (scalingActionEndpoint (B := S) (0 : Fin 2)))
  have hjZeroClosed : IsClosedImmersion jZero.left := by
    have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
      (inferInstance : MorphismProperty.IsMultiplicative @IsClosedImmersion).toIsStableUnderComposition
    have e1 : (Z[X,I]).hom = I.subschemeι ≫ X.hom := rfl
    have e2 : (𝟙_ (Over S)).hom = e0.left ≫ (Pline).hom := by
      simpa [e0] using (Over.w (scalingActionEndpoint (B := S) (0 : Fin 2))).symm
    change IsClosedImmersion ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
      scalingActionEndpoint (B := S) (0 : Fin 2)).left
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @IsClosedImmersion)
      (inferInstance : IsClosedImmersion I.subschemeι) hSec e1 e2
  have hSupp : (masterBlowupCentre X I).support = Set.range jZero.left.base := by
    rw [hCker]
    exact Stacks.AffineClosedUnion.support_ker_eq_range jZero.left
  let q : (Pline).left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) :=
    pullback.snd (Limits.terminal.from S)
      (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))
  let U : (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))).Opens :=
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) (MvPolynomial.X 1)
  let f : Z[X,I] ⟶ X ⊗ Pline := a ≫ sliceInf X
  have hfsnd : f ≫ snd X Pline = toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (1 : Fin 2) := by
    change a ≫ sliceInf X ≫ snd X Pline = _
    rw [CartesianMonoidalCategory.lift_snd]
    exact congrArg (fun k => k ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
      (toUnit_unique (a ≫ toUnit X) (toUnit Z[X,I]))
  have hjsnd : jZero ≫ snd X Pline =
      toUnit (Z[X,I] ⊗ 𝟙_ (Over S)) ≫ e0 := by
    have h1 := CartesianMonoidalCategory.tensorHom_snd a e0
    rw [h1]
    exact congrArg (fun k => k ≫ e0)
      (toUnit_unique (snd Z[X,I] (𝟙_ (Over S))) (toUnit (Z[X,I] ⊗ 𝟙_ (Over S))))
  have hpre0 : ((e0.left ≫ q) ⁻¹ᵁ U) = ⊥ := by
    change ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
      pullback.snd (Limits.terminal.from S)
        (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))
      ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X 1) = ⊥
    rw [scalingActionEndpoint_preimage_basicOpen 0 1]
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Scheme.basicOpen_zero]
  have hpre1 : (((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫ q) ⁻¹ᵁ U) = ⊤ := by
    change ((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
      pullback.snd (Limits.terminal.from S)
        (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))
      ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X 1) = ⊤
    rw [scalingActionEndpoint_preimage_basicOpen 1 1]
    rw [ite_eq_left rfl, Scheme.basicOpen_one]
  let mf : Z[X,I].left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) :=
    f.left ≫ (snd X Pline).left ≫ q
  let mj : (Z[X,I] ⊗ 𝟙_ (Over S)).left ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) :=
    jZero.left ≫ (snd X Pline).left ≫ q
  have hmf : mf = (toUnit Z[X,I]).left ≫
      ((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫ q) := by
    dsimp only [mf]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun g => g ≫ q) (congrArg CommaMorphism.left hfsnd)
  have hmj : mj = (toUnit (Z[X,I] ⊗ 𝟙_ (Over S))).left ≫ (e0.left ≫ q) := by
    dsimp only [mj]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun g => g ≫ q) (congrArg CommaMorphism.left hjsnd)
  have hfpre : mf ⁻¹ᵁ U = ⊤ := by
    rw [hmf, Scheme.Hom.comp_preimage, hpre1, Scheme.Hom.preimage_top]
  have hjpre : mj ⁻¹ᵁ U = ⊥ := by
    rw [hmj, Scheme.Hom.comp_preimage, hpre0, Scheme.Hom.preimage_bot]
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_top_iff]
  ext y
  simp only [Scheme.Hom.coe_preimage, Set.mem_preimage]
  rw [TopologicalSpace.Closeds.coe_compl, Set.mem_compl_iff]
  constructor
  · intro _
    change y ∈ (⊤ : TopologicalSpace.Opens Z[X,I].left)
    exact TopologicalSpace.Opens.mem_top y
  · intro _
    rw [hSupp]
    rintro ⟨z, hz⟩
    have hy : mf y ∈ U := by
      have hmem : y ∈ mf ⁻¹ᵁ U := by rw [hfpre]; trivial
      exact (Scheme.Hom.mem_preimage (f := mf) (x := y) (U := U)).mp hmem
    have himg : mf y = mj z := by
      dsimp only [mf, mj]
      change q ((snd X Pline).left (f.left y)) =
        q ((snd X Pline).left (jZero.left z))
      rw [hz]
    have hzmem : z ∈ mj ⁻¹ᵁ U := by
      rw [Scheme.Hom.mem_preimage (f := mj) (x := z) (U := U), ← himg]
      exact hy
    rw [hjpre] at hzmem
    simp at hzmem

/-- Two lifts to the master blowup of the same map from the center, whose pullback centre
ideal is invertible, agree; in particular the infinity slice in the strict transform
agrees with the infinity component. -/
theorem sliceInfinity_comp_eq_infinityComponent
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (jW : Z[X,I] ⊗ Pline ⟶ W[X,I])
    (hjW : jW ≫ masterBlowupBlowdown X I =
      (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline) :
    sliceInf Z[X,I] ≫ jW =
      (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ≫ g.infinityComponent := by
  let a : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  let f : Z[X,I] ⟶ X ⊗ Pline := a ≫ sliceInf X
  have hInv : ((masterBlowupCentre X I).comap f.left).IsInvertible := by
    have htop := masterBlowupCentre_comap_sliceInfinity_eq_top X I
    rw [show f.left = ((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ≫ sliceInf X).left from rfl]
    rw [htop]
    exact AlgebraicGeometry.Scheme.IdealSheafData.isInvertible_top
  let C := masterBlowupCentre X I
  let L : Z[X,I].left ⟶ C.blowUp :=
    (sliceInf Z[X,I] ≫ jW).left ≫ eqToHom (masterBlowup_left X I)
  let R : Z[X,I].left ⟶ C.blowUp :=
    (a ≫ g.infinityComponent).left ≫ eqToHom (masterBlowup_left X I)
  have hL : L ≫ C.blowUpπ = f.left := by
    have hj := congrArg CommaMorphism.left hjW
    change jW.left ≫ (masterBlowupBlowdown X I).left =
      (((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline).left) at hj
    calc
      L ≫ C.blowUpπ = (sliceInf Z[X,I] ≫ jW).left ≫
          (masterBlowupBlowdown X I).left := by
        dsimp only [L]
        rw [Category.assoc, ← masterBlowupBlowdown_left X I]
      _ = (sliceInf Z[X,I]).left ≫
          (jW.left ≫ (masterBlowupBlowdown X I).left) := by
        rw [Over.comp_left, Category.assoc]
      _ = (sliceInf Z[X,I]).left ≫
          (((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline).left) := by
        rw [hj]
      _ = f.left := by
        exact congrArg CommaMorphism.left (sliceInfinity_comp_tensor_id X I)
  have hR : R ≫ C.blowUpπ = f.left := by
    have hg := congrArg CommaMorphism.left g.infinity_over
    change g.infinityComponent.left ≫ (masterBlowupBlowdown X I).left =
      (sliceInf X).left at hg
    calc
      R ≫ C.blowUpπ = (a ≫ g.infinityComponent).left ≫
          (masterBlowupBlowdown X I).left := by
        dsimp only [R]
        rw [Category.assoc, ← masterBlowupBlowdown_left X I]
      _ = a.left ≫ (g.infinityComponent.left ≫
          (masterBlowupBlowdown X I).left) := by
        rw [Over.comp_left, Category.assoc]
      _ = a.left ≫ (sliceInf X).left := by
        rw [hg]
      _ = f.left := rfl
  have hLR : L = R :=
    eq_of_comp_blowUpπ_eq_of_isInvertible_comap C f.left hInv (a := L) (b := R) hL hR
  apply Over.OverMorphism.ext
  dsimp only [L, R] at hLR
  have hLR' := congrArg (fun k => k ≫ eqToHom (masterBlowup_left X I).symm) hLR
  simpa [a, Category.assoc] using hLR'

end HodgeAtoms
