module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Algebra.Proj.BaseChange

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison"]
theorem cubicAmbientProjectiveSpaceComparison :
    ∃ e : Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≅
        ProjectiveSpace (Fin 6) (Spec (.of ℂ)),
      e.hom ≫ ProjectiveSpace.toBase (Fin 6) (Spec (.of ℂ)) =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) := by
  let R := ULift.{0, 0} ℤ
  let a : R →+* ℂ := RingHom.comp (Int.castRingHom ℂ) (ULift.ringEquiv.toRingHom)
  let hR : IsTerminal (Spec (.of R)) := specULiftZIsTerminal
  let t : Spec (.of R) ≅ ⊤_ Scheme := hR.uniqueUpToIso terminalIsTerminal
  let h := @Proj.isPullback_projMap (Fin 6) R _ ℂ _ a.toAlgebra
  let h' := h.of_iso
    (P' := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
    (X' := Spec (.of ℂ))
    (Y' := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) R))
    (Z' := ⊤_ Scheme)
    (fst' := Proj.projToSpec (Fin 6) ℂ)
    (snd' := @Proj.projMap (Fin 6) R _ ℂ _ a.toAlgebra)
    (f' := terminal.from (Spec (.of ℂ)))
    (g' := terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) R)))
    (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)))
    (Iso.refl (Spec (.of ℂ)))
    (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) R))) t
    (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)
  refine ⟨h'.isoPullback, ?_⟩
  change h'.isoPullback.hom ≫
      pullback.fst (terminal.from (Spec (.of ℂ)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) R))) = _
  rw [h'.isoPullback_hom_fst]
  rfl

end HodgeAtoms
