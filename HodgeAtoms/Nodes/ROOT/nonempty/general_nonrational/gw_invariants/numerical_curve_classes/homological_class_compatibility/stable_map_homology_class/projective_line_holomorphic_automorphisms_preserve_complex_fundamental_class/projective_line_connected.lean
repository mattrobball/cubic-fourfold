module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Algebra.Proj.BaseChange
public import Mathlib.Basic.Complex.Basic

@[expose]
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected"]
theorem HodgeAtoms.projective_line_connected :
    let S := AlgebraicGeometry.Spec (CommRingCat.of ℂ)
    let Y : CategoryTheory.Over S :=
      CategoryTheory.Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    ConnectedSpace Y.left := by
  classical
  intro S Y
  -- comparison of `Proj ℂ[x,y]` with `ℙ(Fin 2; Spec ℂ)` by base change from `ℤ`
  have e : Nonempty (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≅
      ProjectiveSpace (Fin 2) (Spec (.of ℂ))) := by
    let R := ULift.{0, 0} ℤ
    let a : R →+* ℂ := RingHom.comp (Int.castRingHom ℂ) (ULift.ringEquiv.toRingHom)
    let hR : IsTerminal (Spec (.of R)) := specULiftZIsTerminal
    let t : Spec (.of R) ≅ ⊤_ Scheme := hR.uniqueUpToIso terminalIsTerminal
    let h := @Proj.isPullback_projMap (Fin 2) R _ ℂ _ a.toAlgebra
    let h' := h.of_iso
      (P' := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))
      (X' := Spec (.of ℂ))
      (Y' := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))
      (Z' := ⊤_ Scheme)
      (fst' := Proj.projToSpec (Fin 2) ℂ)
      (snd' := @Proj.projMap (Fin 2) R _ ℂ _ a.toAlgebra)
      (f' := terminal.from (Spec (.of ℂ)))
      (g' := terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R)))
      (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)))
      (Iso.refl (Spec (.of ℂ)))
      (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))) t
      (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)
    exact ⟨h'.isoPullback⟩
  obtain ⟨e⟩ := e
  let A := MvPolynomial (Fin 2) ℂ
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ
  let η : ProjectiveSpectrum 𝒜 :=
    { asHomogeneousIdeal := ⊥
      isPrime := by
        simpa only [HomogeneousIdeal.toIdeal_bot] using
          (inferInstance : (⊥ : Ideal A).IsPrime)
      not_irrelevant_le := by
        intro h
        have hX : (MvPolynomial.X (0 : Fin 2) : A) ∈ HomogeneousIdeal.irrelevant 𝒜 :=
          HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (show (0 : ℕ) < 1 by decide)
            (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2))
        have hbot : (MvPolynomial.X (0 : Fin 2) : A) ∈ (⊥ : Ideal A) := h hX
        have hzero : (MvPolynomial.X (0 : Fin 2) : A) = 0 := Ideal.mem_bot.mp hbot
        have hcoeff := congrArg
          (fun p : A => p.coeff (Finsupp.single (0 : Fin 2) 1)) hzero
        simp at hcoeff }
  have hclosure : closure ({η} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    apply (ProjectiveSpectrum.le_iff_mem_closure 𝒜 η x).mp
    change (⊥ : HomogeneousIdeal 𝒜) ≤ x.asHomogeneousIdeal
    exact bot_le
  let _ : ConnectedSpace (ProjectiveSpectrum 𝒜) :=
    connectedSpace_iff_univ.mpr (by
      rw [← hclosure]
      exact isConnected_singleton.closure)
  let _ : ConnectedSpace (Proj 𝒜) :=
    inferInstanceAs (ConnectedSpace (ProjectiveSpectrum 𝒜))
  change ConnectedSpace (ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)))
  exact (Scheme.homeoOfIso e).surjective.connectedSpace (Scheme.homeoOfIso e).continuous
