module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Hironaka.Scheme.BlowUp.Defs
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.Smooth.BlowUpSmooth
import Hironaka.Scheme.Smooth.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.smooth_center_uniform_codimension_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection.connected_complex_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.product_projective_line_smooth_projective

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)

/-- A blow-up does not change the complex points away from the centre. -/
theorem blowUp_complexPoint_compl_homeomorph (M : Over Base) (C : M.left.IdealSheafData) :
    ∃ h : ↥(Set.range (Point.map (Over.homMk C.exceptionalDivisor.subschemeι rfl :
        Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ M.hom) ⟶
          Over.mk (C.blowUpπ ≫ M.hom))))ᶜ ≃ₜ
        ↥(Set.range (Point.map (Over.homMk C.subschemeι rfl :
          Over.mk (C.subschemeι ≫ M.hom) ⟶ M)))ᶜ,
      ∀ b, (h b).1 =
        Point.map (Over.homMk C.blowUpπ rfl : Over.mk (C.blowUpπ ≫ M.hom) ⟶ M) b.1 := by
  let B : Over Base := Over.mk (C.blowUpπ ≫ M.hom)
  let j : Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ M.hom) ⟶ B :=
    Over.homMk C.exceptionalDivisor.subschemeι rfl
  let i : Over.mk (C.subschemeι ≫ M.hom) ⟶ M := Over.homMk C.subschemeι rfl
  let q : B ⟶ M := Over.homMk C.blowUpπ rfl
  let U : M.left.Opens := C.support.compl
  let V : B.left.Opens := C.blowUpπ ⁻¹ᵁ U
  have : IsIso (C.blowUpπ ∣_ U) := Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support C
  let e : ComplexPoint.openScheme B V ≅ ComplexPoint.openScheme M U :=
    Over.isoMk (asIso (C.blowUpπ ∣_ U)) (by
      change (C.blowUpπ ∣_ U) ≫ U.ι ≫ M.hom = V.ι ≫ C.blowUpπ ≫ M.hom
      rw [morphismRestrict_ι_assoc])
  have hinv {Y Z : Over Base} (a : Y ≅ Z) (z : ComplexPoint Y) :
      Point.map a.inv (Point.map a.hom z) = z := by
    change (z ≫ a.hom) ≫ a.inv = z
    rw [Category.assoc, a.hom_inv_id, Category.comp_id]
  let Φ : ComplexPoint (ComplexPoint.openScheme B V) ≃ₜ
      ComplexPoint (ComplexPoint.openScheme M U) :=
    { toFun := Point.map e.hom
      invFun := Point.map e.inv
      left_inv := hinv e
      right_inv := hinv e.symm
      continuous_toFun := Point.continuous_map e.hom
      continuous_invFun := Point.continuous_map e.inv }
  have h₁ : (Set.range (Point.map j))ᶜ = {z : ComplexPoint B | z ∈ Point.overOpen V} := by
    have : IsClosedImmersion j.left := by
      change IsClosedImmersion C.exceptionalDivisor.subschemeι
      infer_instance
    ext z
    rw [Set.mem_compl_iff, ComplexPoint.range_map_of_closedImmersion j]
    change z.underlying ∉ Set.range C.exceptionalDivisor.subschemeι ↔
      C.blowUpπ z.underlying ∉ (C.support : Set M.left)
    rw [Scheme.IdealSheafData.range_subschemeι]
    change z.underlying ∉ ((C.comap C.blowUpπ).support : Set C.blowUp) ↔ _
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have h₂ : {z : ComplexPoint M | z ∈ Point.overOpen U} = (Set.range (Point.map i))ᶜ := by
    have : IsClosedImmersion i.left := by
      change IsClosedImmersion C.subschemeι
      infer_instance
    ext z
    rw [Set.mem_compl_iff, ComplexPoint.range_map_of_closedImmersion i]
    change z.underlying ∉ (C.support : Set M.left) ↔ z.underlying ∉ Set.range C.subschemeι
    rw [Scheme.IdealSheafData.range_subschemeι]
  refine ⟨(Homeomorph.setCongr h₁).trans ((ComplexPoint.openHomeomorph B V).symm.trans
    (Φ.trans ((ComplexPoint.openHomeomorph M U).trans (Homeomorph.setCongr h₂)))), fun b => ?_⟩
  let z := (ComplexPoint.openHomeomorph B V).symm (Homeomorph.setCongr h₁ b)
  have hz : Point.map (ComplexPoint.openInclusion B V) z = b.1 :=
    congrArg Subtype.val ((ComplexPoint.openHomeomorph B V).apply_symm_apply
      (Homeomorph.setCongr h₁ b))
  change Point.map (ComplexPoint.openInclusion M U) (Point.map e.hom z) = Point.map q b.1
  rw [← hz]
  have he : e.hom ≫ ComplexPoint.openInclusion M U = ComplexPoint.openInclusion B V ≫ q :=
    Over.OverMorphism.ext (morphismRestrict_ι C.blowUpπ U)
  change (z ≫ e.hom) ≫ ComplexPoint.openInclusion M U =
    (z ≫ ComplexPoint.openInclusion B V) ≫ q
  rw [Category.assoc, Category.assoc, he]

/-- Dimensions, projectivity and connectedness of the data of the master blow-up. -/
theorem masterBlowupCentre_geometry (X : Over Base) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (I : X.left.IdealSheafData) [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    ∃ n d : ℕ, d + 2 ≤ n + 1 ∧ SmoothOfRelativeDimension n X.hom ∧
      SmoothOfRelativeDimension (n + 1) (X ⊗ Pline).hom ∧
      SmoothOfRelativeDimension d ((masterBlowupCentre X I).subschemeι ≫ (X ⊗ Pline).hom) ∧
      SmoothOfRelativeDimension (n + 1) ((masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom) ∧
      SmoothOfRelativeDimension n ((masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
        (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom) ∧
      IsIntegral (X ⊗ Pline).left ∧ IsProjective (X ⊗ Pline).hom ∧
      ConnectedSpace (ComplexPoint (Over.mk
        ((masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
          (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom))) := by
  obtain ⟨hint, -, hproj⟩ := productProjectiveLineSmoothProjective
    { scheme := X.left, structureMap := X.hom }
  change IsIntegral (X ⊗ Pline).left at hint
  change IsProjective (X ⊗ Pline).hom at hproj
  obtain ⟨n, s, hs, hsn, hX, hI, -⟩ := smoothCenter_uniformCodimension_dimensions X I 2
    fun z => let ⟨m, hm, hm'⟩ := hcodim z; ⟨m, r, hr, hm, hm'⟩
  have : SmoothOfRelativeDimension 1 (Pline).hom := by
    simpa using projective_space_smooth_relative_dimension 1
  have hM : SmoothOfRelativeDimension (n + 1) (X ⊗ Pline).hom := by
    change SmoothOfRelativeDimension (n + 1) (pullback.fst X.hom (Pline).hom ≫ X.hom)
    have : SmoothOfRelativeDimension 1 (pullback.fst X.hom (Pline).hom) := inferInstance
    simpa [Nat.add_comm] using
      smoothOfRelativeDimension_comp 1 n (pullback.fst X.hom (Pline).hom) X.hom
  let C := masterBlowupCentre X I
  let a := masterBlowupCentreSubschemeIso X I
  have ha : a.hom ≫ C.subschemeι ≫ (X ⊗ Pline).hom = I.subschemeι ≫ X.hom := by
    rw [← Over.w (fst X Pline), ← Category.assoc C.subschemeι,
      ← Category.assoc a.hom, masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst]
  have hC : SmoothOfRelativeDimension (n - s) (C.subschemeι ≫ (X ⊗ Pline).hom) := by
    have h : C.subschemeι ≫ (X ⊗ Pline).hom = a.inv ≫ I.subschemeι ≫ X.hom := by
      rw [← ha, a.inv_hom_id_assoc]
    rw [h]
    simpa using smoothOfRelativeDimension_comp 0 (n - s) a.inv (I.subschemeι ≫ X.hom)
  have hC' : SmoothOfRelativeDimension ((n + 1) - (s + 1)) (C.subschemeι ≫ (X ⊗ Pline).hom) := by
    simpa only [Nat.add_sub_add_right] using hC
  have hB : SmoothOfRelativeDimension (n + 1) (C.blowUpπ ≫ (X ⊗ Pline).hom) :=
    smoothOfRelativeDimension_blowUpπ_comp (X ⊗ Pline).hom (n + 1) (s + 1) C (by omega)
  have hE : SmoothOfRelativeDimension ((n + 1) - 1)
      (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ (X ⊗ Pline).hom) :=
    smoothOfRelativeDimension_exceptional (X ⊗ Pline).hom (n + 1) (s + 1) C (by omega)
  have : IsIntegral C.subscheme := by
    have : Nonempty C.subscheme := ⟨a.hom (Classical.arbitrary I.subscheme)⟩
    exact isIntegral_of_isOpenImmersion a.inv
  have : ConnectedSpace (X ⊗ Pline).left := inferInstance
  have : Smooth (C.subschemeι ≫ (X ⊗ Pline).hom) := hC.smooth
  have hdimM : topologicalKrullDim (X ⊗ Pline).left = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (X ⊗ Pline).hom
  have hdimC : topologicalKrullDim C.subscheme = ((n - s : ℕ) : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (C.subschemeι ≫ (X ⊗ Pline).hom)
  have hconn := (smoothBlowup_connectedComplexPoints (X ⊗ Pline).hom (n + 1) (s + 1) C
    (by omega) (by omega) (by
      rw [hdimM, hdimC]
      norm_cast
      omega)).1
  exact ⟨n, n - s, by omega, hX, hM, hC, hB, hE, hint, hproj, hconn⟩

end HodgeAtoms
