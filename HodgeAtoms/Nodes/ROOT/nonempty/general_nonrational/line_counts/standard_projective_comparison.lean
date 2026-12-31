module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Hironaka.Algebra.Proj.BaseChange

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The canonical isomorphism from the standard complex projective space
`Proj ℂ[v_0, ..., v_n]` to projective space over `Spec ℂ`, the fiber product of `Spec ℂ` and
`Proj ℤ[v_0, ..., v_n]` over the terminal scheme. Its component to `Spec ℂ` is the structure
morphism of `Proj ℂ[v_0, ..., v_n]`, and its component to `Proj ℤ[v_0, ..., v_n]` is `Proj` of the
coefficient map `ℤ → ℂ`. -/
@[blueprint "standard_projective_comparison"]
noncomputable def standardProjectiveComparison (n : ℕ) :
    (standardProjectiveO1 n).1.left ≅
      ProjectiveSpace.{0, 0} (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) :=
  let R := ULift.{0, 0} ℤ
  let a : R →+* ℂ := (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom
  let t : Spec (.of R) ≅ ⊤_ Scheme := specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal
  let h := @Proj.isPullback_projMap (Fin (n + 1)) R _ ℂ _ a.toAlgebra
  (h.of_iso
    (P' := Proj (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (X' := Spec (.of ℂ))
    (Y' := Proj (homogeneousSubmodule (Fin (n + 1)) R))
    (Z' := ⊤_ Scheme)
    (fst' := Proj.projToSpec (Fin (n + 1)) ℂ)
    (snd' := @Proj.projMap (Fin (n + 1)) R _ ℂ _ a.toAlgebra)
    (f' := terminal.from (Spec (.of ℂ)))
    (g' := terminal.from (Proj (homogeneousSubmodule (Fin (n + 1)) R)))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) t
    (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)).isoPullback

end HodgeAtoms
