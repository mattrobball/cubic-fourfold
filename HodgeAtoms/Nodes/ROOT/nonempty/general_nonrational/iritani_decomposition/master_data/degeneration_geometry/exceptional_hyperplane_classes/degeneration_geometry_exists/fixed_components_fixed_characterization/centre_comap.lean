module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.center_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.center_comparison
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)

/-- The underlying morphism of the zero slice is the pullback lift of the identity
and the zero endpoint. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.slice_zero_left_eq"]
theorem sliceZeroLeftEq (X : Over S) :
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left =
      pullback.lift (𝟙 X.left)
        (X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
        (by
          change 𝟙 X.left ≫ X.hom =
            (X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left) ≫
              ProjectiveSpace.toBase (Fin 2) S
          have hzero : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
              ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
            (scalingActionEndpoint (B := S) (0 : Fin 2)).w
          rw [Category.id_comp, Category.assoc, hzero, Category.comp_id]) := by
  apply pullback.hom_ext
  · have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_fst (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ fst X PL = 𝟙 X)
    simp
  · have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_snd (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ snd X PL =
          toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
    simp

/-- The two slices of `X × ℙ¹` at the endpoints `0` and `∞` are the graphs of
the endpoint sections. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.slice_endpoint_fst_snd"]
theorem sliceEndpointFstSnd (X : Over S) (i : Fin 2) :
    (slice[X, scalingActionEndpoint (B := S) i]).left ≫
        pullback.fst X.hom (PL).hom = 𝟙 X.left ∧
      (slice[X, scalingActionEndpoint (B := S) i]).left ≫
        pullback.snd X.hom (PL).hom =
        X.hom ≫ (scalingActionEndpoint (B := S) i).left := by
  constructor
  · have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_fst (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) i) :
        slice[X, scalingActionEndpoint (B := S) i] ≫ fst X PL = 𝟙 X)
    simp
  · have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_snd (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) i) :
        slice[X, scalingActionEndpoint (B := S) i] ≫ snd X PL =
          toUnit X ≫ scalingActionEndpoint (B := S) i)
    simp

/-- The master blowup centre is the sum of the pullback of `Z` by the first
projection and the kernel of the zero slice. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.centre_eq_sup"]
theorem masterCentreEqSup (X : Over S) (Z : X.left.IdealSheafData) :
    Cn[X,Z] = Z.comap (pullback.fst X.hom (PL).hom) ⊔
      (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker := by
  rw [masterBlowupCentre_def, sliceZeroLeftEq]
  exact normalSummandWeightsCenterIdeal X Z

/-- The zero slice has disjoint ranges at the two endpoints. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.slice_ranges_disjoint"]
theorem sliceEndpointRangesDisjoint (X : Over S) :
    Disjoint (Set.range ⇑(slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left)
      (Set.range ⇑(slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left) := by
  obtain ⟨hfst0, hsnd0⟩ := sliceEndpointFstSnd X (0 : Fin 2)
  obtain ⟨hfst1, hsnd1⟩ := sliceEndpointFstSnd X (1 : Fin 2)
  rw [Set.disjoint_left]
  rintro y ⟨a, rfl⟩ ⟨b, hb⟩
  have hab : a = b := by
    have h := congrArg
      (fun y => (pullback.fst X.hom (PL).hom) y) hb
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hfst1, hfst0] at h
    exact h.symm
  subst hab
  have hsnd_eq : (scalingActionEndpoint (B := S) (0 : Fin 2)).left (X.hom a) =
      (scalingActionEndpoint (B := S) (1 : Fin 2)).left (X.hom a) := by
    have h := congrArg
      (fun y => (pullback.snd X.hom (PL).hom) y) hb
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hsnd1, hsnd0] at h
    exact h.symm
  have hmem1 : X.hom a ∈ ((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
      pullback.snd (terminal.from S)
        (terminal.from (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (1 : Fin 2)) := by
    rw [scalingActionEndpoint_preimage_basicOpen]
    simp [Scheme.basicOpen_one]
  have hmem0 : X.hom a ∈ ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
      pullback.snd (terminal.from S)
        (terminal.from (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (1 : Fin 2)) := by
    rw [Scheme.Hom.mem_preimage]
    have happ : (((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        pullback.snd (terminal.from S)
          (terminal.from (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) :
        S ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))) (X.hom a) =
        (((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
        pullback.snd (terminal.from S)
          (terminal.from (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) :
        S ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))) (X.hom a) :=
      congrArg (pullback.snd (terminal.from S)
        (terminal.from (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) hsnd_eq
    rw [happ]
    exact (Scheme.Hom.mem_preimage _).mp hmem1
  rw [scalingActionEndpoint_preimage_basicOpen] at hmem0
  simp at hmem0

/-- The kernel of the zero slice pulls back along the infinity slice to the
unit ideal sheaf. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.slice_zero_ker_comap_infty"]
theorem sliceZeroKerComapInfty (X : Over S) :
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.comap
      (slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left = ⊤ := by
  have hzero : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
      ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  haveI : IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left :=
    TauCeti.isClosedImmersion_section (scalingActionEndpoint (B := S) (0 : Fin 2))
  obtain ⟨eX, heX, _⟩ := HodgeAtoms.deformation_exceptional_bundle_center_comparison
    (I := (⊥ : X.left.IdealSheafData)) (fX := X.hom)
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left hzero
  set sliceL : X.left ⟶ pullback X.hom (PL).hom :=
    pullback.lift (𝟙 X.left) (X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
      (by
        change 𝟙 X.left ≫ X.hom =
          (X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left) ≫
            ProjectiveSpace.toBase (Fin 2) S
        have hzero2 : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
            ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
          (scalingActionEndpoint (B := S) (0 : Fin 2)).w
        rw [Category.id_comp, Category.assoc, hzero2, Category.comp_id]) with hsliceLdef
  have hkerEq : ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left).ker =
      sliceL.ker :=
    congrArg Scheme.Hom.ker (sliceZeroLeftEq X)
  have hrangeEq : Set.range ⇑(slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left =
      Set.range ⇑sliceL :=
    congrArg (fun f : X.left ⟶ pullback X.hom (PL).hom => Set.range ⇑f) (sliceZeroLeftEq X)
  have hslice_eq : sliceL = eX.hom ≫ (sliceL.ker).subschemeι := heX.symm
  have hmem_range : ∀ y : (X ⊗ PL).left,
      y ∈ (((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker).support :
        Set (X ⊗ PL).left) ↔
        y ∈ Set.range ⇑(slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left := by
    intro y
    rw [hkerEq, hrangeEq, ← Scheme.IdealSheafData.range_subschemeι]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨eX.inv z, ?_⟩
      have hhom : eX.hom (eX.inv z) = z := by
        rw [← Scheme.Hom.comp_apply eX.inv eX.hom z, eX.inv_hom_id]
        rfl
      rw [hslice_eq, Scheme.Hom.comp_apply, hhom]
      exact hz
    · rintro ⟨z, hz⟩
      refine ⟨eX.hom z, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← hslice_eq]
      exact hz
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  simp only [TopologicalSpace.Closeds.coe_preimage, TopologicalSpace.Closeds.coe_bot,
    Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hx
  rw [hmem_range] at hx
  exact Set.disjoint_left.mp (sliceEndpointRangesDisjoint X).symm ⟨x, rfl⟩ hx

/-- The master blowup centre pulls back along the infinity slice to the unit
ideal sheaf. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.centre_comap_infty"]
theorem masterCentreComapInfty (X : Over S) (Z : X.left.IdealSheafData) :
    Cn[X,Z].comap (slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left = ⊤ := by
  rw [masterCentreEqSup, Scheme.IdealSheafData.comap_sup,
    sliceZeroKerComapInfty]
  simp

/-- The kernel of the zero slice pulls back along itself to the bottom ideal
sheaf. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.slice_zero_ker_comap_self"]
theorem sliceZeroKerComapSelf (X : Over S) :
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.comap
      (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left = ⊥ := by
  have hzero : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
      ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  haveI : IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left :=
    TauCeti.isClosedImmersion_section (scalingActionEndpoint (B := S) (0 : Fin 2))
  obtain ⟨eX, heX, _⟩ := HodgeAtoms.deformation_exceptional_bundle_center_comparison
    (I := (⊥ : X.left.IdealSheafData)) (fX := X.hom)
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left hzero
  rw [sliceZeroLeftEq]
  set sliceL : X.left ⟶ pullback X.hom (PL).hom :=
    pullback.lift (𝟙 X.left) (X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
      (by
        change 𝟙 X.left ≫ X.hom =
          (X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left) ≫
            ProjectiveSpace.toBase (Fin 2) S
        have hzero : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
            ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
          (scalingActionEndpoint (B := S) (0 : Fin 2)).w
        rw [Category.id_comp, Category.assoc, hzero, Category.comp_id]) with hsliceLdef
  set J := sliceL.ker with hJdef
  have hslice_eq : sliceL = eX.hom ≫ J.subschemeι := heX.symm
  calc J.comap sliceL = (J.comap J.subschemeι).comap eX.hom := by
        rw [hslice_eq, Scheme.IdealSheafData.comap_comp]
    _ = (⊥ : J.subscheme.IdealSheafData).comap eX.hom := by
        rw [Scheme.IdealSheafData.comap_subschemeι_eq_bot]
    _ = ⊥ := by rw [Scheme.IdealSheafData.comap_bot]

/-- The master blowup centre pulls back along a map into the zero slice to the
pullback of `Z` along the map to `X`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.centre_comap_slice_zero_comp"]
theorem masterCentreComapSliceZeroComp (X : Over S) (Z : X.left.IdealSheafData)
    {Y : Scheme} (g : Y ⟶ X.left) :
    Cn[X,Z].comap (g ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) =
      Z.comap g := by
  obtain ⟨hfst0, -⟩ := sliceEndpointFstSnd X (0 : Fin 2)
  rw [masterCentreEqSup, Scheme.IdealSheafData.comap_sup]
  have e1 : (Z.comap (pullback.fst X.hom (PL).hom)).comap
        (g ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) =
      Z.comap g := by
    rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, hfst0, Category.comp_id]
  have e2 : ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker).comap
        (g ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) = ⊥ := by
    rw [Scheme.IdealSheafData.comap_comp, sliceZeroKerComapSelf,
      Scheme.IdealSheafData.comap_bot]
  rw [e1, e2, sup_bot_eq]

/-- The master blowup centre pulls back along the blowup of `X` followed by
the zero slice to the exceptional divisor of `Z`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.centre_comap_blowup_slice_zero"]
theorem masterCentreComapBlowUpSliceZero (X : Over S) (Z : X.left.IdealSheafData) :
    Cn[X,Z].comap (Z.blowUpπ ≫
      (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) =
      Z.exceptionalDivisor := by
  rw [masterCentreComapSliceZeroComp]
  rfl

end HodgeAtoms
