module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.InvertibleSheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- Two degeneration geometries of the same master blowup, for possibly different projective-line
action models, have the same infinity component. -/
theorem degenerationGeometry_infinityComponent_eq
    {S : Scheme} (X : Over S) (I : X.left.IdealSheafData)
    {model model' : (Σ T : Grp (Over S), ModObj T.X Pline[S])}
    (g : degenerationGeometry X I model) (g' : degenerationGeometry X I model') :
    g.infinityComponent = g'.infinityComponent := by
  let C : (X ⊗ Pline[S]).left.IdealSheafData := masterBlowupCentre X I
  let e0 : 𝟙_ (Over S) ⟶ Pline[S] := scalingActionEndpoint (B := S) (0 : Fin 2)
  let e1 : 𝟙_ (Over S) ⟶ Pline[S] := scalingActionEndpoint (B := S) (1 : Fin 2)
  let sliceInf : X ⟶ X ⊗ Pline[S] :=
    CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e1)
  let f : X.left ⟶ (X ⊗ Pline[S]).left := sliceInf.left
  have hslice_snd : sliceInf.left ≫ (snd X Pline[S]).left =
      X.hom ≫ e1.left := by
    have h : sliceInf ≫ snd X Pline[S] = toUnit X ≫ e1 := by
      simp [sliceInf]
    simpa using congrArg (fun h : X ⟶ Pline[S] => h.left) h
  have hEndDisj : Disjoint (Set.range e0.left) (Set.range e1.left) := by
    rw [Set.disjoint_left]
    rintro p ⟨b0, rfl⟩ ⟨b1, hb1⟩
    let grading := MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
    let sndP := Limits.pullback.snd (Limits.terminal.from S)
      (Limits.terminal.from (Proj grading))
    have hpre0 : ((e0.left ≫ sndP) ⁻¹ᵁ Proj.basicOpen grading (MvPolynomial.X (1 : Fin 2))) = ⊥ := by
      have h := scalingActionEndpoint_preimage_basicOpen (B := S) (0 : Fin 2) (1 : Fin 2)
      change ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        Limits.pullback.snd (Limits.terminal.from S)
          (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (1 : Fin 2)) = ⊥
      rw [h]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ (0 : Fin 2))]
      exact Scheme.basicOpen_zero S ⊤
    have hpre1 : ((e1.left ≫ sndP) ⁻¹ᵁ Proj.basicOpen grading (MvPolynomial.X (1 : Fin 2))) = ⊤ := by
      have h := scalingActionEndpoint_preimage_basicOpen (B := S) (1 : Fin 2) (1 : Fin 2)
      change ((scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
        Limits.pullback.snd (Limits.terminal.from S)
          (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (1 : Fin 2)) = ⊤
      rw [h]
      rw [ite_eq_left rfl]
      exact Scheme.basicOpen_one S
    have hy1 : sndP (e1.left b1) ∈ Proj.basicOpen grading (MvPolynomial.X (1 : Fin 2)) := by
      have hb : b1 ∈ ((e1.left ≫ sndP) ⁻¹ᵁ
          Proj.basicOpen grading (MvPolynomial.X (1 : Fin 2))) := by
        rw [hpre1]
        trivial
      exact hb
    have hy0 : sndP (e0.left b0) ∉ Proj.basicOpen grading (MvPolynomial.X (1 : Fin 2)) := by
      intro hmem
      have hb : b0 ∈ ((e0.left ≫ sndP) ⁻¹ᵁ
          Proj.basicOpen grading (MvPolynomial.X (1 : Fin 2))) := hmem
      rw [hpre0] at hb
      exact hb
    have hf_eq : sndP (e1.left b1) = sndP (e0.left b0) := by rw [hb1]
    exact hy0 (hf_eq ▸ hy1)
  have hCsupp_range : ∀ z : C.subscheme,
      (snd X Pline[S]).left (C.subschemeι z) ∈ Set.range e0.left := by
    intro z
    let iso := masterBlowupCentreSubschemeIso X I
    let w : I.subscheme := iso.inv z
    refine ⟨X.hom (I.subschemeι w), ?_⟩
    have hz : iso.hom w = z := by simp [w]
    have hcomp := masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X I
    calc
      e0.left (X.hom (I.subschemeι w))
          = (I.subschemeι ≫ X.hom ≫ e0.left) w := by
              simp
      _ = (iso.hom ≫ C.subschemeι ≫ (snd X Pline[S]).left) w := by rw [hcomp]
      _ = (snd X Pline[S]).left (C.subschemeι (iso.hom w)) := by
            simp
      _ = (snd X Pline[S]).left (C.subschemeι z) := by rw [hz]
  have hDisj : Disjoint (Set.range f) (Set.range C.subschemeι) := by
    rw [Set.disjoint_left]
    intro y hy hyC
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨z, hz⟩ := hyC
    obtain ⟨q0, hq0⟩ := hCsupp_range z
    have hL1 : (snd X Pline[S]).left (f x) = e1.left (X.hom x) := by
      simpa [f] using congrArg (fun h : X.left ⟶ Pline[S].left => h x) hslice_snd
    have hL : (snd X Pline[S]).left (C.subschemeι z) = e1.left (X.hom x) := by
      rw [hz]
      exact hL1
    exact Set.disjoint_left.mp hEndDisj ⟨q0, hq0⟩ ⟨X.hom x, hL.symm⟩
  have hsuppEmpty : (C.comap f).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    change f x ∈ (C.support : Set _) ↔ False
    constructor
    · intro hx
      have hxrange : f x ∈ Set.range C.subschemeι := by
        rw [Scheme.IdealSheafData.range_subschemeι]
        exact hx
      exact Set.disjoint_left.mp hDisj ⟨x, rfl⟩ hxrange
    · intro h
      exact h.elim
  have hf : (C.comap f).IsInvertible := by
    have htop : C.comap f = ⊤ :=
      (Scheme.IdealSheafData.support_eq_bot_iff (C.comap f)).mp hsuppEmpty
    rw [htop]
    exact Scheme.IdealSheafData.isInvertible_top
  let liftG : X.left ⟶ C.blowUp :=
    g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)
  let liftG' : X.left ⟶ C.blowUp :=
    g'.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)
  have e : liftG ≫ C.blowUpπ = f := by
    have h := congrArg (fun h : X ⟶ X ⊗ Pline[S] => h.left) g.infinity_over
    have h' : g.infinityComponent.left ≫ (masterBlowupBlowdown X I).left = f := by
      simpa [f, sliceInf] using h
    rw [masterBlowupBlowdown_left] at h'
    simpa [liftG, Category.assoc] using h'
  have e' : liftG' ≫ C.blowUpπ = f := by
    have h := congrArg (fun h : X ⟶ X ⊗ Pline[S] => h.left) g'.infinity_over
    have h' : g'.infinityComponent.left ≫ (masterBlowupBlowdown X I).left = f := by
      simpa [f, sliceInf] using h
    rw [masterBlowupBlowdown_left] at h'
    simpa [liftG', Category.assoc] using h'
  have hlift : liftG = liftG' :=
    Scheme.IdealSheafData.blowUp.hom_ext C f hf liftG liftG' e e'
  have hleft : g.infinityComponent.left = g'.infinityComponent.left := by
    calc
      g.infinityComponent.left
          = liftG ≫ eqToHom (masterBlowup_left X I).symm := by
              simp [liftG]
      _ = liftG' ≫ eqToHom (masterBlowup_left X I).symm := by rw [hlift]
      _ = g'.infinityComponent.left := by
              simp [liftG']
  exact Over.OverMorphism.ext hleft

end HodgeAtoms
