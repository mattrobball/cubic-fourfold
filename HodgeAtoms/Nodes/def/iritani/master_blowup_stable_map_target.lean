module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.product_projective_line_smooth_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
public import Hironaka.Scheme.BlowUp.Defs
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The actual master blowup carries the smooth projective variety structure
needed to form its stack of maps in each integral homological degree. -/
@[blueprint "master_blowup_stable_map_target"]
theorem masterBlowupStableMapTarget (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] :
    AlgebraicGeometry.IsIntegral (W[X.over,I]).left ∧ Smooth (W[X.over,I]).hom ∧ IsProjective (W[X.over,I]).hom := by
  let Y : Over S := X.over ⊗ Pline
  let J : Y.left.IdealSheafData := C[X.over,I]
  have hY := productProjectiveLineSmoothProjective X
  haveI : AlgebraicGeometry.IsIntegral Y.left := hY.1
  haveI : Smooth Y.hom := hY.2.1
  have hcentre : (masterBlowupCentreSubschemeIso X.over I).hom ≫
      J.subschemeι ≫ Y.hom = I.subschemeι ≫ X.over.hom := by
    rw [← (Over.w (fst X.over Pline))]
    simpa only [Category.assoc] using congrArg (fun f => f ≫ X.over.hom)
      (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X.over I)
  haveI : Smooth (J.subschemeι ≫ Y.hom) := by
    have h : Smooth ((masterBlowupCentreSubschemeIso X.over I).hom ≫
        J.subschemeι ≫ Y.hom) := by rw [hcentre]; infer_instance
    have h' : Smooth ((masterBlowupCentreSubschemeIso X.over I).inv ≫
        ((masterBlowupCentreSubschemeIso X.over I).hom ≫ J.subschemeι ≫ Y.hom)) := by
      infer_instance
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h'
  have hpoint : ∃ y : Y.left, y ∉ J.support := by
    let j : X.over ⟶ Y := CartesianMonoidalCategory.lift (𝟙 X.over)
      (toUnit X.over ≫ scalingActionEndpoint (B := S) 1)
    let x := genericPoint X.over.left
    refine ⟨j.left x, ?_⟩
    intro hx
    have hx' : j.left x ∈ Set.range J.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact hx
    obtain ⟨z, hz⟩ := hx'
    let e := masterBlowupCentreSubschemeIso X.over I
    let z' := e.inv z
    have hzz : e.hom z' = z := by
      have h := congrArg (fun f : J.subscheme ⟶ J.subscheme => f z) e.inv_hom_id
      change e.hom (e.inv z) = (𝟙 J.subscheme : J.subscheme ⟶ J.subscheme).base z at h
      simpa only [Scheme.Hom.id_base, CategoryTheory.id_apply] using h
    have hpr : (snd X.over Pline).left (j.left x) =
        (scalingActionEndpoint (B := S) 1).left (X.over.hom x) := by
      have h := congrArg CommaMorphism.left (CartesianMonoidalCategory.lift_snd
        (𝟙 X.over) (toUnit X.over ≫ scalingActionEndpoint (B := S) 1))
      have hp := congrArg (fun f => f x) h
      simpa only [Over.comp_left, Over.toUnit_left, Scheme.Hom.comp_apply] using hp
    have hcentrepoint : (snd X.over Pline).left (J.subschemeι z) =
        (scalingActionEndpoint (B := S) 0).left (X.over.hom (I.subschemeι z')) := by
      have hp := congrArg (fun f => f z')
        (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X.over I)
      simp only [Scheme.Hom.comp_apply] at hp
      change (snd X.over Pline).left (J.subschemeι (e.hom z')) = _ at hp
      rw [hzz] at hp
      exact hp
    letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) :=
      MvPolynomial.gradedAlgebra
    let q := pullback.snd (terminal.from S)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))
    let V := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (MvPolynomial.X (1 : Fin 2))
    have hzero : ((scalingActionEndpoint (B := S) 0).left ≫ q) ⁻¹ᵁ V = ⊥ := by
      rw [scalingActionEndpoint_preimage_basicOpen 0 1]
      simp
    have hone : ((scalingActionEndpoint (B := S) 1).left ≫ q) ⁻¹ᵁ V = ⊤ := by
      rw [scalingActionEndpoint_preimage_basicOpen 1 1]
      simp
    have hin : q ((scalingActionEndpoint (B := S) 1).left (X.over.hom x)) ∈ V := by
      have hm : X.over.hom x ∈ ((scalingActionEndpoint (B := S) 1).left ≫ q) ⁻¹ᵁ V := by
        rw [hone]
        trivial
      exact hm
    have heq : (scalingActionEndpoint (B := S) 1).left (X.over.hom x) =
        (scalingActionEndpoint (B := S) 0).left (X.over.hom (I.subschemeι z')) := by
      rw [← hpr, ← hz, hcentrepoint]
    rw [heq] at hin
    have hm : X.over.hom (I.subschemeι z') ∈
        ((scalingActionEndpoint (B := S) 0).left ≫ q) ⁻¹ᵁ V := hin
    rw [hzero] at hm
    exact hm
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hpoint
    obtain ⟨z, hz⟩ := exists_π_eq_of_notMem_support J hy
    have hInt : AlgebraicGeometry.IsIntegral J.blowUp := by
      rcases hironakaIntegralSchemeBlowUpEmptyOrIntegral Y.left J with h | h
      · exact (h.false z).elim
      · exact h
    rw [masterBlowup_left]
    exact hInt
  · have h : Smooth (J.blowUpπ ≫ Y.hom) :=
      AlgebraicGeometry.smooth_blowUpπ_comp_of_smooth' Y.hom J
    rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
    infer_instance
  · obtain ⟨P⟩ := (masterBlowup_exists_ample X.over I).1.nonempty_presentation
    haveI := P.isClosedImmersion
    exact ⟨⟨{
      ambientDimension := P.ambientDimension
      immersion := eqToHom (masterBlowup_left X.over I) ≫ P.immersion
      immersion_toBase := by
        rw [Category.assoc, P.immersion_toBase, ← Category.assoc, ← masterBlowupBlowdown_left,
          ← masterBlowup_hom] }⟩⟩

end HodgeAtoms
