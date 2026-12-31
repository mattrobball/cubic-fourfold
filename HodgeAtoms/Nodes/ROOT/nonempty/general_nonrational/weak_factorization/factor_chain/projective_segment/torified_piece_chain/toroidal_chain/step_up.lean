module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_chain_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain.toroidal_chain.rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain.toroidal_chain.preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain.toroidal_chain.single_blowup
import TauCeti.Topology.Sets.Closeds
import Hironaka.Scheme.BlowUp.Glue.Trivial
import TauCeti.AlgebraicGeometry.Restrict

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- One toroidal step of blowup type (`A'` is the blowup `b : A' ⟶ A` of `A` along a smooth
center disjoint from `UA`), between stages over `T` marked by `UA ∩ h⁻¹ UB` and `UA' ∩ h'⁻¹ UB`:
there is a factor chain with all stages projective over `T` via `(map from the base)⁻¹ φT`. -/
theorem toroidalStep_up
    {Xb T B : Over 𝐒} [IsIntegral Xb.left] [IsIntegral T.left] [IsProper T.hom] [Smooth T.hom]
    (φT : Xb.left.PartialIso T.left) (τ : B.left ⟶ T.left) (hτover : τ ≫ T.hom = B.hom)
    [IsSeparated B.hom] (UB : B.left.Opens)
    {A A' : Over 𝐒}
    (hA : IsIntegral A.left ∧ IsProper A.hom ∧ Smooth A.hom ∧
      Scheme.IsSeparated A.left ∧ FiniteType A.hom)
    (hA' : IsIntegral A'.left ∧ IsProper A'.hom ∧ Smooth A'.hom ∧
      Scheme.IsSeparated A'.left ∧ FiniteType A'.hom)
    (UA : A.left.Opens) (UA' : A'.left.Opens) (φ : A.left.PartialIso A'.left)
    (hφover : φ.IsOver A.hom A'.hom) (hsrc : φ.source = UA) (htgt : φ.target = UA')
    (h : A.left ⟶ B.left) (h' : A'.left ⟶ B.left) (hover : h ≫ B.hom = A.hom)
    (hover' : h' ≫ B.hom = A'.hom)
    (hproj : IsGrothendieckProjective (h ≫ τ)) (hproj' : IsGrothendieckProjective (h' ≫ τ))
    (hrel : h.toRationalMap = φ.toRationalMap.compHom h')
    (P : Xb.left.PartialIso A.left)
    (hP : (P.symm.trans φT).toRationalMap = (h ≫ τ).toRationalMap)
    (C : A.left.IdealSheafData) (b : A' ⟶ A) (hC : C.support ≠ ⊤)
    (hCsm : Smooth (C.subschemeι ≫ A.hom))
    (hCU : Disjoint (C.support : Set A.left) (UA : Set A.left))
    (hb : φ.symm.toRationalMap = b.left.toRationalMap)
    (e : A'.left ≅ C.blowUp) (he : e.hom ≫ C.blowUpπ = b.left) :
    ∃ P' : Xb.left.PartialIso A'.left,
      (P'.symm.trans φT).toRationalMap = (h' ≫ τ).toRationalMap ∧
      FactorChain (fun s : FactorStage 𝐒 Xb =>
          StageProjectiveTo s.obj T (s.fromBase.symm.trans φT).toRationalMap)
        ⟨A, hA.1, hA.2.1, hA.2.2.1, UA ⊓ h ⁻¹ᵁ UB, P⟩
        ⟨A', hA'.1, hA'.2.1, hA'.2.2.1, UA' ⊓ h' ⁻¹ᵁ UB, P'⟩ := by
  have := hA.1
  have := hA.2.1
  have := hA'.1
  have := hA'.2.1
  have := hA.2.2.1
  have := hA'.2.2.1
  have hbh : h' = b.left ≫ h := by
    have e1 : φ.symm.toRationalMap.compHom h = h'.toRationalMap :=
      partialIso_symm_compHom_of_compHom_eq φ h' h hrel.symm
    rw [hb, hom_toRationalMap_compHom] at e1
    exact hom_eq_of_toRationalMap_eq A'.hom B.hom hover'
      (by rw [Category.assoc, hover, Over.w b]) e1.symm
  have hpre : b.left ⁻¹ᵁ UA = UA' := by
    have hW : φ.symm.target ≤ C.support.compl := by
      change φ.source ≤ C.support.compl
      rw [hsrc]
      intro x hx
      exact TopologicalSpace.Closeds.mem_compl.mpr (Set.disjoint_right.mp hCU hx)
    have hinv : ∀ z, e.inv (e.hom z) = z := fun z =>
      congrArg (fun k : A'.left ⟶ A'.left => k z) e.hom_inv_id
    have hinj : ∀ x y : A'.left, b.left x ∈ φ.symm.target → b.left x = b.left y → x = y := by
      intro x y hx hxy
      have hx' : C.blowUpπ (e.hom x) ∈ C.support.compl := by
        have := hW hx
        rw [← he] at this
        exact this
      have hxy' : C.blowUpπ (e.hom y) = C.blowUpπ (e.hom x) := by
        rw [← he] at hxy
        exact hxy.symm
      obtain ⟨_, _, huniq⟩ := @Scheme.Hom.existsUnique_apply_eq_of_isIso_morphismRestrict _ _
        C.blowUpπ C.support.compl
        (Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support C) _ hx'
      have h1 : e.hom x = e.hom y := (huniq _ rfl).trans (huniq _ hxy').symm
      rw [← hinv x, ← hinv y, h1]
    have := partialIso_target_preimage_eq_source A'.hom A.hom φ.symm hφover.symm b.left
      (Over.w b) hb hinj
    change b.left ⁻¹ᵁ φ.source = φ.target at this
    rwa [htgt, hsrc] at this
  have hmark : b.left ⁻¹ᵁ (UA ⊓ h ⁻¹ᵁ UB) = UA' ⊓ h' ⁻¹ᵁ UB := by
    rw [Scheme.Hom.preimage_inf, hpre, hbh, Scheme.Hom.comp_preimage]
  obtain ⟨c, -⟩ := blowupChain_single A.hom A'.hom hA.1 hA.2.2.2.1 hA.2.2.2.2 hA.2.2.1
    hA'.1 hA'.2.2.2.1 hA'.2.2.2.2 hA'.2.2.1 b.left (Over.w b).symm (UA ⊓ h ⁻¹ᵁ UB) C hC hCsm
    (hCU.mono_right (fun x hx => hx.1)) e he
  obtain ⟨P', -, hP'φ, hc⟩ := factorChain_blowupChain_up φT hA hA' (h ≫ τ) hproj
    (by rw [Category.assoc, hτover, hover]) (UA ⊓ h ⁻¹ᵁ UB) b.left (Over.w b).symm c P hP
  refine ⟨P', ?_, ?_⟩
  · rw [hP'φ, hbh, Category.assoc]
  · rw [hmark] at hc
    exact hc

end HodgeAtoms
