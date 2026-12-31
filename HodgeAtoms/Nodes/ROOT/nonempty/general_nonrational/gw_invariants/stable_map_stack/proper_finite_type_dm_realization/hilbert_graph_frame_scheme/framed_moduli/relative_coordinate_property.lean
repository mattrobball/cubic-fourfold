module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.coordinate_property

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The coordinate sections of `𝒪(1)` on relative projective space over `Spec ℂ` have no common
zero, and maps to projective space are the same as line bundles with generating sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.relative_coordinate_property"]
theorem relativeProjective_coordinate_property (e : ℕ) :
    let E := relativeProjectiveCarrier Base e
    let J := ULift.{0} (Fin (e + 1))
    letI : E.IsQuasicoherent := (QuasicoherentSheaf.free Base J).property
    let chart := affineBundleBasisComparison Base E J
      (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) J (op ⊤))
    let grading := MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤)
    let Q := relativeProjectiveE Base e
    let O1 := relativeProjectiveO1 Base e
    ∀ (twist : (Scheme.Modules.pullback chart.hom).obj O1.obj ≅ Proj.twistingSheaf grading 1)
      (x : Fin (e + 1) → Γ(O1.obj, ⊤))
      (_ : ∀ j : Fin (e + 1), (twist.hom.app ⊤)
        (chart.hom.pullbackSectionsLE O1.obj ⊤ ⊤ (by simp) (x j)) =
        Proj.toTwistingSheaf grading (n := 1) (j := 1) rfl ⊤
          ⟨MvPolynomial.X (ULift.up j), MvPolynomial.isHomogeneous_X _ _⟩),
      (⨆ k, O1.obj.nonvanishingLocus (x k) = ⊤) ∧
      (∀ {X : Scheme.{0}} (b : X ⟶ Base) (L : InvertibleSheaf X) (s : Fin (e + 1) → Γ(L.obj, ⊤)),
        ⨆ k, L.obj.nonvanishingLocus (s k) = ⊤ →
        ∃ (g : X ⟶ Q.left) (_ : g ≫ Q.hom = b)
          (ψ : (Scheme.Modules.pullback g).obj O1.obj ≅ L.obj),
          ∀ k, ψ.hom.app ⊤ (g.pullbackSectionsLE O1.obj ⊤ ⊤ g.preimage_top.ge (x k)) = s k) ∧
      (∀ {X : Scheme.{0}} (L : InvertibleSheaf X) (s : Fin (e + 1) → Γ(L.obj, ⊤))
        (g₁ g₂ : X ⟶ Q.left) (_ : g₁ ≫ Q.hom = g₂ ≫ Q.hom)
        (ψ₁ : (Scheme.Modules.pullback g₁).obj O1.obj ≅ L.obj)
        (ψ₂ : (Scheme.Modules.pullback g₂).obj O1.obj ≅ L.obj)
        (_ : ∀ k, ψ₁.hom.app ⊤ (g₁.pullbackSectionsLE O1.obj ⊤ ⊤ g₁.preimage_top.ge (x k)) = s k)
        (_ : ∀ k, ψ₂.hom.app ⊤ (g₂.pullbackSectionsLE O1.obj ⊤ ⊤ g₂.preimage_top.ge (x k)) = s k),
        g₁ = g₂) := by
  intro E J chart grading Q O1 twist x hx
  let β : Spec (.of Γ(Base, ⊤)) ≅ Base :=
    (affineOpens_isAffineOpen
      (⟨⊤, isAffineOpen_top Base⟩ : (Spec (CommRingCat.of ℂ)).affineOpens)).isoSpec.symm ≪≫
        Scheme.topIso (Spec (CommRingCat.of ℂ))
  have hq : chart.hom ≫ Q.hom = Proj.toSpecCoeff grading ≫ β.hom :=
    HodgeAtoms.affineBundleBasisComparison_hom_comp_projectiveBundleπ E J
      (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) J (op ⊤))
  have hx' : ∀ i : J, twist.hom.app ⊤
      (chart.hom.pullbackSectionsLE O1.obj ⊤ ⊤ chart.hom.preimage_top.ge (x i.down)) =
      Proj.polynomialCoordinateSection ⊤ i := fun i =>
    (hx i.down).trans (Proj.polynomialCoordinateSection_def ⊤ i).symm
  have hsup : ∀ {X : Scheme.{0}} (M : InvertibleSheaf X) (s : Fin (e + 1) → Γ(M.obj, ⊤)),
      ⨆ i : J, M.obj.nonvanishingLocus (s i.down) = ⨆ k, M.obj.nonvanishingLocus (s k) := fun M s =>
    Equiv.ulift.iSup_comp (g := fun k => M.obj.nonvanishingLocus (s k))
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsup]
    exact iSup_nonvanishingLocus_of_chart chart.hom O1 twist (fun i => x i.down) hx'
  · intro X b L s hs
    obtain ⟨g, hg, ψ, hψ⟩ := exists_map_of_chart chart.hom Q.hom β hq O1 twist
      (fun i => x i.down) hx' b L (fun i => s i.down) ((hsup L s).trans hs)
    exact ⟨g, hg, ψ, fun k => hψ (ULift.up k)⟩
  · intro X L s g₁ g₂ hb ψ₁ ψ₂ h₁ h₂
    exact map_eq_of_chart chart.hom Q.hom β hq O1 twist (fun i => x i.down) hx' L
      (fun i => s i.down) g₁ g₂ hb ψ₁ ψ₂ (fun i => h₁ i.down) (fun i => h₂ i.down)

end HodgeAtoms.HilbertGraph
