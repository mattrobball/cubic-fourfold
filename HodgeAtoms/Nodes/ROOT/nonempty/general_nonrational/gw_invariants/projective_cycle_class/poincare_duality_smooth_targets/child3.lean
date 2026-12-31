module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Hironaka.Algebra.Proj.BaseChange
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Nodes

/-- Bridge lemma: the relative dimension of a connected component. Let `X` be a
smooth closed subscheme of `ℙⁿ_ℂ` with connected components enumerated by
`C`, as in `component_splitting`. For a component `a`, there is a natural
number `mm`, namely the Krull dimension of the component scheme, such that
the component's structure morphism to `Spec ℂ` is smooth of relative
dimension `mm`, and the component scheme is integral and projective over `ℂ`.
In particular the smooth relative dimension is constant on the connected
component and equals its Krull dimension; it is the complex dimension `m a`
used by `poincare_duality_smooth_targets`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child3"]
theorem component_smooth_relative_dimension
    (n : ℕ) (X : Scheme.{0})
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
    [IsClosedImmersion i]
    [Smooth (i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))))]
    (r : ℕ) (C : Fin r → Set X) (hC : ∀ a, IsClopen (C a))
    (hinj : Function.Injective C)
    (hcomp : ∀ a, ∃ x : X, C a = connectedComponent x)
    (hsurj : ∀ x : X, ∃ a, C a = connectedComponent x)
    (a : Fin r) :
    ∃ mm : ℕ,
      topologicalKrullDim (Scheme.Opens.toScheme (⟨C a, (hC a).isOpen⟩ : X.Opens)) =
        (mm : WithBot ℕ∞) ∧
      SmoothOfRelativeDimension mm
        (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i ≫
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))) ∧
      AlgebraicGeometry.IsIntegral (Scheme.Opens.toScheme (⟨C a, (hC a).isOpen⟩ : X.Opens)) ∧
      IsProjective
        (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i ≫
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))) := by
  classical
  let V : X.Opens := ⟨C a, (hC a).isOpen⟩
  let Y : Scheme.{0} := Scheme.Opens.toScheme V
  let f : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
    Scheme.Opens.ι V ≫ i ≫
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))
  have hUc : _root_.IsConnected (C a) := by
    obtain ⟨x, hx⟩ := hcomp a
    rw [hx]
    exact isConnected_connectedComponent
  have hV : (V : Set X) = C a := rfl
  have hkey := component_smooth_integral n X i (C a) (hC a) hUc V hV
  obtain ⟨hClosed, hSmooth, hIntegral, hmEx⟩ := hkey
  obtain ⟨mm, hmm⟩ := hmEx
  haveI := hIntegral
  have hIrr : IrreducibleSpace Y := inferInstance
  have hSmooth' : AlgebraicGeometry.Smooth f := hSmooth
  haveI := hSmooth'
  have hSmoothRel : AlgebraicGeometry.SmoothOfRelativeDimension mm f :=
    TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq f hmm
  refine ⟨mm, hmm, hSmoothRel, hIntegral, ?_⟩
  have hProj : IsProjective
      (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))) := by
    obtain ⟨e, he⟩ : ∃ e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≅
        ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)),
      e.hom ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))) := by
      let R := ULift.{0, 0} ℤ
      let a : R →+* ℂ := RingHom.comp (Int.castRingHom ℂ) (ULift.ringEquiv.toRingHom)
      let hR : IsTerminal (Spec (CommRingCat.of R)) := specULiftZIsTerminal
      let t : Spec (CommRingCat.of R) ≅ ⊤_ Scheme := hR.uniqueUpToIso terminalIsTerminal
      let h := @Proj.isPullback_projMap (Fin (n + 1)) R _ ℂ _ a.toAlgebra
      let h' := h.of_iso
        (P' := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
        (X' := Spec (CommRingCat.of ℂ))
        (Y' := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
        (Z' := ⊤_ Scheme)
        (fst' := Proj.projToSpec (Fin (n + 1)) ℂ)
        (snd' := @Proj.projMap (Fin (n + 1)) R _ ℂ _ a.toAlgebra)
        (f' := terminal.from (Spec (CommRingCat.of ℂ)))
        (g' := terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)))
        (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)))
        (Iso.refl (Spec (CommRingCat.of ℂ)))
        (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))) t
        (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)
      refine ⟨h'.isoPullback, ?_⟩
      change h'.isoPullback.hom ≫
          pullback.fst (terminal.from (Spec (CommRingCat.of ℂ)))
            (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))) = _
      rw [h'.isoPullback_hom_fst]
      rfl
    exact ⟨⟨{
      ambientDimension := n
      immersion := e.hom
      isClosedImmersion := by infer_instance
      immersion_toBase := he
    }⟩⟩
  haveI := hClosed
  haveI := hProj
  exact HodgeAtoms.closedSubscheme_isProjective ℂ
    (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))))
    (Scheme.Opens.ι V ≫ i)

end HodgeAtoms.Nodes
