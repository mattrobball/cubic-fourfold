module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_scheme_conormal_diff
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

section AffineSchemeConormalDiff

variable {R : Type u} [CommRing R] {U P : Scheme.{u}}
  [IsAffine P] [P.Over (Spec (CommRingCat.of R))]
  (i : U ⟶ P) [IsClosedImmersion i]

/-- It suffices to compute the projector on differentials. Equivariance and
injectivity then determine its effect on the conormal generators. -/
theorem ordinaryConormalDifferential_exact_of_intertwining
    {Λ : Type u} [AddCommGroup Λ] [DecidableEq Λ]
    (hAlg : Algebra R Γ(P, ⊤))
    (hAlg_eq : ∀ r : R, algebraMap R Γ(P, ⊤) r =
      ((P ↘ Spec (CommRingCat.of R)).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)))
    [TauCeti.ComoduleAlgebra R (MonoidAlgebra R (Multiplicative Λ))
      (Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2)]
    (hI : TauCeti.Comodule.fixedPointIdeal R (Multiplicative Λ)
      (Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) = firstOrderIdeal (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩))
    (P_C : Γ(i.conormal.obj, ⊤) →ₗ[Γ(U, ⊤)] Γ(i.conormal.obj, ⊤))
    (P_M : Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) →ₗ[Γ(U, ⊤)]
      Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤))
    (hPM : ∀ (b b₀ : Γ(P, ⊤)),
      Ideal.Quotient.mk ((i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) b₀ =
        TauCeti.Comodule.weightProj R (Multiplicative Λ)
          (Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) 1
          (Ideal.Quotient.mk ((i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) b) →
      P_M (i.pullbackSections (P.relativeDifferentials R) ⊤
          ((P.universalDerivation R).d (X := op ⊤) b)) =
        i.pullbackSections (P.relativeDifferentials R) ⊤
          ((P.universalDerivation R).d (X := op ⊤) b₀)) :
    let d := (HodgeAtoms.Stack.existsOrdinaryConormalDifferential (R := R) i).exists.choose
    (∀ x : Γ(i.conormal.obj, ⊤), Scheme.Modules.Hom.app d ⊤ (P_C x) =
      P_M (Scheme.Modules.Hom.app d ⊤ x)) →
    P_C = 0 ∧
      Function.Injective (Scheme.Modules.Hom.app d ⊤) ∧
      ∀ u : Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤),
        P_M u = 0 → ∃ x : Γ(i.conormal.obj, ⊤), Scheme.Modules.Hom.app d ⊤ x = u := by
  intro d hcomm
  refine ordinaryConormalDifferential_app_top_exact_of_comodule (R := R) (Λ := Λ)
    i hAlg hAlg_eq hI P_C ?_ P_M hPM
  intro s t ht
  have hinj := (ordinaryConormalDifferential_app_top_of_comodule (R := R) (Λ := Λ)
    i hAlg hAlg_eq hI).1
  have hgen (y : Γ(i.ker.sheaf, ⊤)) :
      Scheme.Modules.Hom.app d ⊤ (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
        (i.pullbackSections i.ker.sheaf ⊤ y)) =
      i.pullbackSections (P.relativeDifferentials R) ⊤
        ((P.universalDerivation R).d (X := op ⊤) (Scheme.Modules.Hom.app i.ker.sheafι ⊤ y)) := by
    have hy := ordinaryConormalDifferential_app_top_pullbackSections (R := R) i y
    dsimp only at hy
    rw [Scheme.Modules.Hom.comp_app] at hy
    exact hy
  simp only [Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply] at ht
  apply hinj
  exact (hcomm _).trans ((congrArg P_M (hgen s)).trans
    ((hPM _ _ ht).trans (hgen t).symm))

end AffineSchemeConormalDiff

end HodgeAtoms
