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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.iso_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement
import TauCeti.AlgebraicGeometry.Birational.PartialIso
import TauCeti.AlgebraicGeometry.Birational.Composition

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- One toroidal step of isomorphism type `e : A ≅ A'` between stages over `T`: with marks
`UA ∩ h⁻¹ UB` and `UA' ∩ h'⁻¹ UB` (where `h` is `φ` followed by `h'`), there is a factor chain
with all stages projective over `T` via `(map from the base)⁻¹ φT`. -/
theorem toroidalStep_iso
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
    (e : A.left ≅ A'.left) (hew : e.hom ≫ A'.hom = A.hom)
    (he : φ.toRationalMap = e.hom.toRationalMap) :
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
  have hbh : h = e.hom ≫ h' := by
    have e1 : h.toRationalMap = (e.hom ≫ h').toRationalMap := by
      rw [hrel, he, hom_toRationalMap_compHom]
    exact hom_eq_of_toRationalMap_eq A.hom B.hom hover (by rw [Category.assoc, hover', hew]) e1
  have hpre : e.hom ⁻¹ᵁ UA' = UA := by
    have hinv : ∀ z, e.inv (e.hom z) = z := fun z =>
      congrArg (fun k : A.left ⟶ A.left => k z) e.hom_inv_id
    have hinj : ∀ x y : A.left, e.hom x ∈ φ.target → e.hom x = e.hom y → x = y :=
      fun x y _ hxy => by rw [← hinv x, ← hinv y, hxy]
    have := partialIso_target_preimage_eq_source A.hom A'.hom φ hφover e.hom hew he hinj
    rwa [htgt, hsrc] at this
  have hmark : e.hom ⁻¹ᵁ (UA' ⊓ h' ⁻¹ᵁ UB) = UA ⊓ h ⁻¹ᵁ UB := by
    rw [Scheme.Hom.preimage_inf, hpre, hbh, Scheme.Hom.comp_preimage]
  have hstep := isFactorStep_ofIso
    (⟨A, hA.1, hA.2.1, hA.2.2.1, UA ⊓ h ⁻¹ᵁ UB, P⟩ : FactorStage 𝐒 Xb) A' e hew
    (UA' ⊓ h' ⁻¹ᵁ UB) hmark
  have hPP' : (P.symm.trans (P.trans (Scheme.PartialIso.ofIso e))).toRationalMap =
      (Scheme.PartialIso.ofIso e).toRationalMap := by
    rw [partialIso_trans_toRationalMap P.symm _ _ rfl,
      partialIso_trans_toRationalMap P (Scheme.PartialIso.ofIso e) _ rfl,
      ← Scheme.RationalMap.comp_assoc]
    simp
  have hH : (h ≫ τ).toRationalMap =
      (Scheme.PartialIso.ofIso e).toRationalMap.compHom (h' ≫ τ) := by
    rw [partialIso_ofIso_toRationalMap, hom_toRationalMap_compHom, ← Category.assoc, ← hbh]
  have hP'φ := partialIso_symm_trans_step P (P.trans (Scheme.PartialIso.ofIso e)) φT
    (Scheme.PartialIso.ofIso e) hPP' (h ≫ τ) (h' ≫ τ) hH hP
  refine ⟨P.trans (Scheme.PartialIso.ofIso e), hP'φ,
    FactorChain.tail (FactorChain.refl ?_) hstep ?_⟩
  · exact StageProjectiveTo.of_morphism (h ≫ τ) hproj (by rw [Category.assoc, hτover, hover]) hP
  · exact StageProjectiveTo.of_morphism (h' ≫ τ) hproj'
      (by rw [Category.assoc, hτover, hover']) hP'φ

end HodgeAtoms
