module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import StacksFrontier.AlgebraicGeometry.Morphisms.CoproductImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineInvolution
import StacksFrontier.AlgebraicGeometry.Quot.PolarizedStackDescentScheme
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import Hironaka.Scheme.BlowUp.Transform
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafResolution
import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)


/-- The three pieces of the fixed locus in the deformation blowup — the infinity
slice, the strict transform of the zero slice, and the map from `Z` onto the
intersection of the exceptional divisor with the strict transform of
`Z × ℙ¹` — have pairwise disjoint closed images, so together they form a
closed immersion from the coproduct. -/
@[blueprint "degeneration_fixed_components_closed_immersion"]
theorem degenerationFixedComponents_closedImmersion
    (X : Over S) (Z : X.left.IdealSheafData)
    (st : Z.blowUp ≅ ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.strictTransform
        (Cn[X,Z])).subscheme)
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hsp : sp.left = st.hom ≫
      ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.strictTransform
        (Cn[X,Z])).subschemeι)
    (hexc : (Cn[X,Z]).exceptionalDivisor.comap sp.left = Z.exceptionalDivisor)
    (hspφ : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
      φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])
    (inf : X ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hinfφ : inf ≫ φ[X ⊗ PL, Cn[X,Z]] =
      slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)])
    (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hccφ : cc.left ≫ (Cn[X,Z]).blowUpπ =
      Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left)
    (hccker : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor = cc.left.ker) :
    IsClosedImmersion (coprod.desc (coprod.desc inf sp) cc).left := by
  set sliceX : X.left ⟶ (X ⊗ PL).left :=
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left with hsliceXdef
  set sliceX1 : X.left ⟶ (X ⊗ PL).left :=
    (slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left with hsliceX1def
  have hslice_fst : sliceX ≫ pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
      𝟙 X.left := by
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_fst (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ fst X PL = 𝟙 X)
    simpa [hsliceXdef] using h
  have hslice1_fst : sliceX1 ≫ pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
      𝟙 X.left := by
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_fst (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)] ≫ fst X PL = 𝟙 X)
    simpa [hsliceX1def] using h
  haveI : IsSeparated (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom :=
    inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
  haveI : IsSeparated (pullback.fst X.hom
      (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) := inferInstance
  haveI hslice0CI : IsClosedImmersion sliceX :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id sliceX hslice_fst
  haveI hslice1CI : IsClosedImmersion sliceX1 :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id sliceX1 hslice1_fst
  haveI hπsep : IsSeparated (Cn[X,Z]).blowUpπ := by
    have hg : Presieve.ofArrows (fun U : (X ⊗ PL).left.affineOpens => U.1.toScheme)
        (fun U => U.1.ι) ∈ Scheme.zariskiPrecoverage.coverings (X ⊗ PL).left := by
      rw [Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨fun x ↦ ?_, fun V ↦ inferInstance⟩
      have hx : x ∈ (⊤ : (X ⊗ PL).left.Opens) := trivial
      rw [← iSup_affineOpens_eq_top] at hx
      obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      obtain ⟨y, hy⟩ : x ∈ Set.range V.val.ι.base := by
        rw [V.val.range_ι]; exact hV
      exact ⟨V, y, hy⟩
    exact Stacks.AlgebraicGeometry.MorphismProperty.IsLocalAtTarget.of_forall_isPullback hg
      (fun U => (blowUpOf.isPullback (Cn[X,Z]) (affineBlowUpNatTrans_equifibered _) U).flip)
      (fun U => inferInstance)
  haveI hspCI : IsClosedImmersion sp.left := by
    rw [hsp]
    infer_instance
  have hinfLeft : inf.left ≫ (Cn[X,Z]).blowUpπ = sliceX1 := by
    have h := congrArg CommaMorphism.left hinfφ
    simpa [hsliceX1def] using h
  haveI hinfCI : IsClosedImmersion inf.left := by
    haveI : IsClosedImmersion (inf.left ≫ (Cn[X,Z]).blowUpπ) := by
      rw [hinfLeft]
      exact hslice1CI
    exact IsClosedImmersion.of_comp inf.left (Cn[X,Z]).blowUpπ
  have hspLeft : sp.left ≫ (Cn[X,Z]).blowUpπ = Z.blowUpπ ≫ sliceX := by
    have hfstOver : (sp ≫ φ[X ⊗ PL, Cn[X,Z]]) ≫ fst X PL = φ[X,Z] := by
      rw [hspφ, Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    have hsndOver : (sp ≫ φ[X ⊗ PL, Cn[X,Z]]) ≫ snd X PL =
        φ[X,Z] ≫ (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) := by
      rw [hspφ, Category.assoc, CartesianMonoidalCategory.lift_snd]
    have hsnd : sliceX ≫ pullback.snd X.hom
        (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
        X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      have hh := congrArg CommaMorphism.left
        (CartesianMonoidalCategory.lift_snd (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
          slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ snd X PL =
            toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
      simpa [hsliceXdef] using hh
    apply pullback.hom_ext
    · have h := congrArg CommaMorphism.left hfstOver
      simp only [Over.comp_left, Over.homMk_left] at h
      rw [Category.assoc Z.blowUpπ sliceX _, hslice_fst, Category.comp_id]
      exact h
    · have h := congrArg CommaMorphism.left hsndOver
      simp only [Over.comp_left, Over.homMk_left, Over.toUnit_left] at h
      rw [Category.assoc Z.blowUpπ sliceX _, hsnd]
      exact h
  haveI hccCI : IsClosedImmersion cc.left := by
    haveI : IsClosedImmersion (cc.left ≫ (Cn[X,Z]).blowUpπ) := by
      rw [hccφ]
      infer_instance
    exact IsClosedImmersion.of_comp cc.left (Cn[X,Z]).blowUpπ
  have hsnd0 : sliceX ≫ pullback.snd X.hom
      (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
      X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    have hh := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_snd (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ snd X PL =
          toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
    simpa [hsliceXdef] using hh
  have hsnd1 : sliceX1 ≫ pullback.snd X.hom
      (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
      X.hom ≫ (scalingActionEndpoint (B := S) (1 : Fin 2)).left := by
    have hh := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_snd (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)] ≫ snd X PL =
          toUnit X ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
    simpa [hsliceX1def] using hh
  have hd01 : Disjoint (Set.range ⇑sliceX) (Set.range ⇑sliceX1) := by
    rw [Set.disjoint_left]
    rintro y ⟨a, rfl⟩ ⟨b, hb⟩
    have hab : a = b := by
      have h := congrArg
        (fun y => (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) y) hb
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hslice1_fst, hslice_fst] at h
      exact h.symm
    subst hab
    have hsnd_eq : (scalingActionEndpoint (B := S) (0 : Fin 2)).left (X.hom a) =
        (scalingActionEndpoint (B := S) (1 : Fin 2)).left (X.hom a) := by
      have h := congrArg
        (fun y => (pullback.snd X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) y) hb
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
  have hdIS : Disjoint (Set.range ⇑inf.left) (Set.range ⇑sp.left) := by
    rw [Set.disjoint_left]
    rintro y ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 : (Cn[X,Z]).blowUpπ (inf.left a) = sliceX1 a := by
      have hh : ((inf.left ≫ (Cn[X,Z]).blowUpπ) a) = sliceX1 a := by rw [hinfLeft]
      simpa only [Scheme.Hom.comp_apply] using hh
    have h2 : (Cn[X,Z]).blowUpπ (sp.left b) = sliceX (Z.blowUpπ b) := by
      have hh : ((sp.left ≫ (Cn[X,Z]).blowUpπ) b) = ((Z.blowUpπ ≫ sliceX) b) := by
        rw [hspLeft]
      simpa only [Scheme.Hom.comp_apply] using hh
    have hπ : sliceX1 a = sliceX (Z.blowUpπ b) := by rw [← h1, ← hb, h2]
    exact Set.disjoint_left.mp hd01.symm ⟨a, rfl⟩ ⟨Z.blowUpπ b, hπ.symm⟩
  have hdIC : Disjoint (Set.range ⇑inf.left) (Set.range ⇑cc.left) := by
    rw [Set.disjoint_left]
    rintro y ⟨a, rfl⟩ ⟨z, hz⟩
    have h1 : (Cn[X,Z]).blowUpπ (inf.left a) = sliceX1 a := by
      have hh : ((inf.left ≫ (Cn[X,Z]).blowUpπ) a) = sliceX1 a := by rw [hinfLeft]
      simpa only [Scheme.Hom.comp_apply] using hh
    have h2 : (Cn[X,Z]).blowUpπ (cc.left z) = sliceX (Z.subschemeι z) := by
      have hh : ((cc.left ≫ (Cn[X,Z]).blowUpπ) z) = ((Z.subschemeι ≫ sliceX) z) := by
        rw [hccφ]
      simpa only [Scheme.Hom.comp_apply] using hh
    have hπ : sliceX1 a = sliceX (Z.subschemeι z) := by rw [← h1, ← hz, h2]
    exact Set.disjoint_left.mp hd01.symm ⟨a, rfl⟩ ⟨Z.subschemeι z, hπ.symm⟩
  have hdSC : Disjoint (Set.range ⇑sp.left) (Set.range ⇑cc.left) := by
    have hgBCI : IsClosedImmersion
        ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left := by
      haveI hidPL : IsClosedImmersion (CommaMorphism.left (𝟙 PL)) :=
        inferInstanceAs (IsClosedImmersion (𝟙 (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left))
      haveI : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
        (inferInstance : MorphismProperty.IsMultiplicative @IsClosedImmersion).toIsStableUnderComposition
      rw [Over.tensorHom_left]
      exact MorphismProperty.pullbackMap (inferInstance : IsClosedImmersion Z.subschemeι)
        hidPL (by rfl) (by simp)
    have hgF : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left ≫
        pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
        pullback.fst (Zov[X,Z]).hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom ≫
          Z.subschemeι := by
      rw [Over.tensorHom_left, Stacks.CategoryTheory.Limits.pullback.map_fst]
      simp
    have hgS : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left ≫
        pullback.snd X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
        pullback.snd (Zov[X,Z]).hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom := by
      rw [Over.tensorHom_left, Stacks.CategoryTheory.Limits.pullback.map_snd]
      simp
    set P : Scheme := pullback (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
      Z.subschemeι with hPdef
    have hcondinv : pullback.snd (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
        Z.subschemeι ≫ (Zov[X,Z]).hom =
        (pullback.fst (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
          Z.subschemeι ≫ pullback.snd X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) ≫
          (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom := by
      calc pullback.snd (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
            Z.subschemeι ≫ (Zov[X,Z]).hom
          = pullback.snd (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
              Z.subschemeι ≫ Z.subschemeι ≫ X.hom := rfl
        _ = (pullback.fst (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
              Z.subschemeι ≫ pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) ≫
              X.hom := by rw [pullback.condition, Category.assoc]
        _ = pullback.fst (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
              Z.subschemeι ≫ pullback.snd X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom ≫
              (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom := by
            rw [Category.assoc, pullback.condition]
    set homP : (Zov[X,Z] ⊗ PL).left ⟶ P := pullback.lift
      ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left
      (pullback.fst (Zov[X,Z]).hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) hgF with hhomPdef
    set invP : P ⟶ (Zov[X,Z] ⊗ PL).left := pullback.lift
      (pullback.snd (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) Z.subschemeι)
      (pullback.fst (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) Z.subschemeι ≫
        pullback.snd X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) hcondinv with hinvPdef
    have hinv_gB : invP ≫ ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left =
        pullback.fst (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
          Z.subschemeι := by
      apply pullback.hom_ext
      · rw [Category.assoc, hgF, ← Category.assoc, hinvPdef, pullback.lift_fst, pullback.condition]
      · rw [Category.assoc, hgS, hinvPdef, pullback.lift_snd]
    have hinv_hom : invP ≫ homP = 𝟙 P := by
      apply pullback.hom_ext
      · rw [Category.assoc, hhomPdef, pullback.lift_fst, hinv_gB, Category.id_comp]
      · rw [Category.assoc, hhomPdef, pullback.lift_snd, hinvPdef, pullback.lift_fst,
          Category.id_comp]
    have hhom_inv : homP ≫ invP = 𝟙 (Zov[X,Z] ⊗ PL).left := by
      apply pullback.hom_ext
      · rw [Category.assoc, hinvPdef, pullback.lift_fst, hhomPdef, pullback.lift_snd,
          Category.id_comp]
      · rw [Category.assoc, hinvPdef, pullback.lift_snd, ← Category.assoc, hhomPdef,
          pullback.lift_fst, hgS, Category.id_comp]
    haveI hiso_homP : IsIso homP :=
      (⟨homP, invP, hhom_inv, hinv_hom⟩ : (Zov[X,Z] ⊗ PL).left ≅ P).isIso_hom
    haveI hiso_invP : IsIso invP :=
      (⟨homP, invP, hhom_inv, hinv_hom⟩ : (Zov[X,Z] ⊗ PL).left ≅ P).isIso_inv
    have hB0eq : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker =
        Z.comap (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) := by
      have h1 : (pullback.fst (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
          Z.subschemeι).ker =
          Z.comap (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) := by
        rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion Z.subschemeι
          (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom),
          Scheme.IdealSheafData.ker_subschemeι]
      rw [← hinv_gB, Scheme.Hom.ker_comp_of_isIso invP
        ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left] at h1
      exact h1
    have hB0comap : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
        sliceX = Z := by
      rw [hB0eq, ← Scheme.IdealSheafData.comap_comp, hslice_fst,
        Scheme.IdealSheafData.comap_id]
    have hkerCn : (Z.subschemeι ≫ sliceX).ker = Cn[X,Z] := by
      have hf : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
          pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom = Z.subschemeι := by
        simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X Z
      have hs : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
          pullback.snd X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
          Z.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
        simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X Z
      have hA : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι =
          Z.subschemeι ≫ sliceX := by
        apply pullback.hom_ext
        · simp only [Category.assoc, hf, hslice_fst, Category.comp_id]
        · simp only [Category.assoc, hs, hsnd0]
      calc (Z.subschemeι ≫ sliceX).ker
          = ((masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι).ker := by rw [hA]
        _ = (Cn[X,Z]).subschemeι.ker := Scheme.Hom.ker_comp_of_isIso _ _
        _ = Cn[X,Z] := Scheme.IdealSheafData.ker_subschemeι _
    set j0' : Z.subscheme ⟶ (Zov[X,Z] ⊗ PL).left := pullback.lift (𝟙 Z.subscheme)
      ((Zov[X,Z]).hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
      (by rw [Category.id_comp, Category.assoc, Over.w]
          show (Zov[X,Z]).hom = (Zov[X,Z]).hom ≫ 𝟙 S
          rw [Category.comp_id]) with hj0'def
    have hfact' : Z.subschemeι ≫ sliceX =
        j0' ≫ ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left := by
      apply pullback.hom_ext
      · rw [Category.assoc Z.subschemeι sliceX _, hslice_fst, Category.comp_id,
          Category.assoc j0' _ _, hgF, ← Category.assoc, hj0'def, pullback.lift_fst,
          Category.id_comp]
      · rw [Category.assoc Z.subschemeι sliceX _, hsnd0,
          Category.assoc j0' _ _, hgS, hj0'def, pullback.lift_snd, ← Category.assoc]
        exact rfl
    have hB0le : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker ≤
        Cn[X,Z] := by
      rw [← hkerCn, hfact', ← Scheme.IdealSheafData.map_ker,
        Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.map_bot]
      exact le_trans (Scheme.IdealSheafData.comap_map_le ⊥ _) bot_le
    have hIcomap : (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
        (Cn[X,Z]).blowUpπ).comap sp.left = Z.exceptionalDivisor := by
      rw [← Scheme.IdealSheafData.comap_comp, hspLeft, Scheme.IdealSheafData.comap_comp, hB0comap]
      rfl
    have hIE : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
        (Cn[X,Z]).blowUpπ ≤ (Cn[X,Z]).exceptionalDivisor :=
      Scheme.IdealSheafData.comap_mono (Cn[X,Z]).blowUpπ hB0le
    have hEinv : ((Cn[X,Z]).exceptionalDivisor).IsInvertible :=
      Scheme.IdealSheafData.blowUp.isInvertible_comap_π _
    have hZexcCart : Z.exceptionalDivisor.IsEffectiveCartier :=
      blowupExceptionalDivisor_isEffectiveCartier Z
    have htop1 : ((Scheme.IdealSheafData.colon (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
        (Cn[X,Z]).blowUpπ) (Cn[X,Z]).exceptionalDivisor)).comap sp.left ⊔
        Z.exceptionalDivisor = ⊤ := by
      apply eq_top_iff.mpr
      apply Scheme.IdealSheafData.le_of_iSup_eq_top
        (fun V : {V : (Bl[X ⊗ PL, Cn[X,Z]]).left.affineOpens //
            ∃ ξ : Γ((Bl[X ⊗ PL, Cn[X,Z]]).left, V),
            (Cn[X,Z]).exceptionalDivisor.ideal V = Ideal.span {ξ}} =>
          (⟨sp.left ⁻¹ᵁ V.1.1, IsAffineOpen.preimage V.1.2 sp.left⟩ :
            (Bl[X,Z]).left.affineOpens))
      · apply eq_top_iff.mpr
        intro x _
        obtain ⟨V, hV, ξ, -, hξ⟩ := hEinv (sp.left x)
        exact TopologicalSpace.Opens.mem_iSup.mpr
          ⟨⟨V, ξ, hξ⟩, (Scheme.Hom.mem_preimage sp.left).mpr hV⟩
      · intro V
        obtain ⟨ξ, hξ⟩ := V.2
        set U' : (Bl[X,Z]).left.affineOpens :=
          ⟨sp.left ⁻¹ᵁ V.1.1, IsAffineOpen.preimage V.1.2 sp.left⟩ with hU'def
        have hcol : ((Scheme.IdealSheafData.colon (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
            (Cn[X,Z]).blowUpπ) (Cn[X,Z]).exceptionalDivisor)).ideal V.1 =
            ((((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
              (Cn[X,Z]).blowUpπ).ideal V.1).colon {ξ} := by
          rw [Scheme.IdealSheafData.ideal_colon_of_isInvertible _ _ hEinv, hξ, Ideal.colon_span]
        have hZexcU : Z.exceptionalDivisor.ideal U' =
            Ideal.span {(sp.left.appLE V.1.1 U'.1 le_rfl).hom ξ} := by
          rw [← hexc, Stacks.AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isAffineOpen, hξ,
            Ideal.map_span, Set.image_singleton]
        have hφξreg : IsSMulRegular Γ((Bl[X,Z]).left, U')
            ((sp.left.appLE V.1.1 U'.1 le_rfl).hom ξ) :=
          hZexcCart.isSMulRegular_of_ideal_eq_span_singleton hZexcU
        have hcomapeq : (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
            (Cn[X,Z]).blowUpπ).comap sp.left =
            (Cn[X,Z]).exceptionalDivisor.comap sp.left := by rw [hIcomap, hexc]
        have hmapI : Ideal.map (sp.left.appLE V.1.1 U'.1 le_rfl).hom
            ((((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
              (Cn[X,Z]).blowUpπ).ideal V.1) =
            Ideal.span {(sp.left.appLE V.1.1 U'.1 le_rfl).hom ξ} := by
          rw [← Stacks.AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isAffineOpen, hcomapeq,
            Stacks.AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isAffineOpen, hξ, Ideal.map_span,
            Set.image_singleton]
        have hφsurj : Function.Surjective (sp.left.appLE V.1.1 U'.1 le_rfl).hom :=
          Stacks.AlgebraicGeometry.appLE_surjective_of_isClosedImmersion sp.left V.1.2 rfl le_rfl
        obtain ⟨a, haI, haφ⟩ : ∃ a ∈ (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
            (Cn[X,Z]).blowUpπ).ideal V.1,
            (sp.left.appLE V.1.1 U'.1 le_rfl).hom a =
              (sp.left.appLE V.1.1 U'.1 le_rfl).hom ξ := by
          have hmem : (sp.left.appLE V.1.1 U'.1 le_rfl).hom ξ ∈
              Ideal.map (sp.left.appLE V.1.1 U'.1 le_rfl).hom
                ((((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
                  (Cn[X,Z]).blowUpπ).ideal V.1) := by
            rw [hmapI]
            exact Ideal.mem_span_singleton_self _
          obtain ⟨a, ha, hφa⟩ := Ideal.mem_image_of_mem_map_of_surjective
            (f := (sp.left.appLE V.1.1 U'.1 le_rfl).hom) (hf := hφsurj) hmem
          exact ⟨a, ha, hφa⟩
        obtain ⟨f, hf⟩ : ξ ∣ a := by
          have haE : a ∈ Ideal.span {ξ} := by
            rw [← hξ]
            exact hIE V.1 haI
          exact Ideal.mem_span_singleton.mp haE
        have hfcolon : f ∈ ((((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
            (Cn[X,Z]).blowUpπ).ideal V.1).colon {ξ} := by
          rw [← Ideal.colon_span, Ideal.mem_colon_span_singleton, mul_comm f ξ, ← hf]
          exact haI
        have hφf : (sp.left.appLE V.1.1 U'.1 le_rfl).hom f = 1 := by
          have h0 : ((sp.left.appLE V.1.1 U'.1 le_rfl).hom ξ) •
              ((sp.left.appLE V.1.1 U'.1 le_rfl).hom f) =
              ((sp.left.appLE V.1.1 U'.1 le_rfl).hom ξ) • (1 : Γ((Bl[X,Z]).left, U')) := by
            simp only [smul_eq_mul, mul_one, ← map_mul, ← hf, haφ]
          exact hφξreg h0
        have h1mem : (1 : Γ((Bl[X,Z]).left, U')) ∈
            (((Scheme.IdealSheafData.colon (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
              (Cn[X,Z]).blowUpπ) (Cn[X,Z]).exceptionalDivisor)).comap sp.left).ideal
              U' := by
          rw [Stacks.AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isAffineOpen, hcol, ← hφf]
          exact Ideal.mem_map_of_mem _ hfcolon
        have htopU : (((Scheme.IdealSheafData.colon (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
            (Cn[X,Z]).blowUpπ) (Cn[X,Z]).exceptionalDivisor)).comap sp.left).ideal
            U' = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one
        rw [show (((Scheme.IdealSheafData.colon (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
              (Cn[X,Z]).blowUpπ) (Cn[X,Z]).exceptionalDivisor)).comap sp.left ⊔
              Z.exceptionalDivisor).ideal U' =
            (((Scheme.IdealSheafData.colon (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
              (Cn[X,Z]).blowUpπ) (Cn[X,Z]).exceptionalDivisor)).comap sp.left).ideal
              U' ⊔ Z.exceptionalDivisor.ideal U' from rfl, htopU]
        simp
    have htop : (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z])).comap sp.left ⊔ Z.exceptionalDivisor = ⊤ := by
      apply eq_top_iff.mpr
      refine le_trans htop1.ge (sup_le_sup_right ?_ _)
      apply Scheme.IdealSheafData.comap_mono
      have h := Scheme.IdealSheafData.colon_pow_le_saturate
        (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.comap
          (Cn[X,Z]).blowUpπ) (Cn[X,Z]).exceptionalDivisor 1
      rwa [pow_one] at h
    rw [Set.disjoint_left]
    rintro y ⟨w, rfl⟩ ⟨z, hz⟩
    have hmem : sp.left w ∈ ((((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z])) ⊔ (Cn[X,Z]).exceptionalDivisor).support := by
      rw [hccker]
      exact Scheme.Hom.range_subset_ker_support cc.left ⟨z, hz⟩
    obtain ⟨hmemJ, hmemE⟩ : sp.left w ∈ ((((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z])).support) ∧
        sp.left w ∈ ((Cn[X,Z]).exceptionalDivisor.support) := by
      rw [Scheme.IdealSheafData.support_sup] at hmem
      exact hmem
    have hxJ : w ∈ (((((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z])).comap sp.left).support) := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hmemJ
    have hxE : w ∈ (Z.exceptionalDivisor.support) := by
      rw [← hexc, Scheme.IdealSheafData.support_comap]
      exact hmemE
    have hmem2 : w ∈ (((((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z])).comap sp.left ⊔ Z.exceptionalDivisor).support) := by
      rw [Scheme.IdealSheafData.support_sup]
      exact ⟨hxJ, hxE⟩
    rw [htop] at hmem2
    rw [Scheme.IdealSheafData.support_top] at hmem2
    exact hmem2
  have hdDesc : Disjoint (Set.range ⇑(coprod.desc inf.left sp.left))
      (Set.range ⇑cc.left) := by
    have hl : ∀ x : X.left, (coprod.desc inf.left sp.left).base
        ((coprod.inl : X.left ⟶ X.left ⨿ (Bl[X,Z]).left).base x) = inf.left.base x :=
      fun x => congrArg (fun k : X.left ⟶ (Bl[X ⊗ PL, Cn[X,Z]]).left => k.base x)
        (coprod.inl_desc inf.left sp.left)
    have hr : ∀ x : (Bl[X,Z]).left, (coprod.desc inf.left sp.left).base
        ((coprod.inr : (Bl[X,Z]).left ⟶ X.left ⨿ (Bl[X,Z]).left).base x) = sp.left.base x :=
      fun x => congrArg (fun k : (Bl[X,Z]).left ⟶ (Bl[X ⊗ PL, Cn[X,Z]]).left => k.base x)
        (coprod.inr_desc inf.left sp.left)
    rw [Set.disjoint_left]
    rintro y ⟨q, rfl⟩ ⟨z, hz⟩
    obtain ⟨q', rfl⟩ := (coprodMk X.left (Bl[X,Z]).left).surjective q
    obtain (q' | q') := q'
    · simp only [coprodMk_inl] at hz
      exact Set.disjoint_left.mp hdIC ⟨q', (hz.trans (hl q')).symm⟩ ⟨z, rfl⟩
    · simp only [coprodMk_inr] at hz
      exact Set.disjoint_left.mp hdSC ⟨q', (hz.trans (hr q')).symm⟩ ⟨z, rfl⟩
  have hIS : IsClosedImmersion (coprod.desc inf.left sp.left) :=
    Stacks.AlgebraicGeometry.isClosedImmersion_coprodDesc inf.left sp.left hdIS
  have hinner : IsClosedImmersion (coprod.desc inf sp).left := by
    haveI : IsIso (coprodComparison (Over.forget S) X (Bl[X,Z])) := by
      rw [← PreservesColimitPair.iso_hom]
      infer_instance
    refine (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
      (coprodComparison (Over.forget S) X (Bl[X,Z])) _).mp ?_
    rw [Stacks.AlgebraicGeometry.coprodComparison_comp_left_coprod_desc]
    exact hIS
  have hrange : Set.range ⇑(coprod.desc inf sp).left =
      Set.range ⇑(coprod.desc inf.left sp.left) := by
    haveI : IsIso (coprodComparison (Over.forget S) X (Bl[X,Z])) := by
      rw [← PreservesColimitPair.iso_hom]
      infer_instance
    have heq : (coprod.desc inf sp).left =
        (asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).inv ≫
          coprod.desc inf.left sp.left := by
      refine (cancel_epi (asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).hom).mp ?_
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, asIso_hom]
      exact Stacks.AlgebraicGeometry.coprodComparison_comp_left_coprod_desc inf sp
    rw [heq]
    have hsurj : Function.Surjective
        ⇑(asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).inv := by
      intro y
      refine ⟨(asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).hom y, ?_⟩
      have h : ((asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).hom ≫
          (asIso (coprodComparison (Over.forget S) X (Bl[X,Z]))).inv) y = y := by
        rw [Iso.hom_inv_id]
        rfl
      simpa only [Scheme.Hom.comp_apply] using h
    rw [Scheme.Hom.comp_base]
    exact hsurj.range_comp _
  haveI houter : IsClosedImmersion (coprod.desc (coprod.desc inf sp) cc).left := by
    haveI : IsIso (coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) (Zov[X,Z])) := by
      rw [← PreservesColimitPair.iso_hom]
      infer_instance
    refine (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
      (coprodComparison (Over.forget S) (X ⨿ Bl[X,Z]) (Zov[X,Z])) _).mp ?_
    rw [Stacks.AlgebraicGeometry.coprodComparison_comp_left_coprod_desc]
    haveI := hinner
    exact Stacks.AlgebraicGeometry.isClosedImmersion_coprodDesc _ _ (by rw [hrange]; exact hdDesc)
  exact houter

end HodgeAtoms
