module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Specialization to `ℂ` of Kollár, *Resolution of Singularities — Seattle Lecture*,
arXiv:math/0508332v3, Theorem 27, combined with the dimension and birational bridge:
an integral projective `k`-fold `Γ` over `ℂ` has a smooth connected projective `k`-fold
`Ytilde` over `ℂ` and a dominant proper birational morphism `ρ : Ytilde ⟶ Γ`. -/
@[blueprint "dominant_graph_resolution.resolution"]
theorem dominantGraphResolutionSmooth
    (k : ℕ) (Γ : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Γ.left] [IsProjective Γ.hom]
    (hΓdim : topologicalKrullDim Γ.left = (k : WithBot ℕ∞)) :
    ∃ (Ytilde : Over (Spec (CommRingCat.of ℂ)))
      (_ : AlgebraicGeometry.IsIntegral Ytilde.left) (_ : ConnectedSpace Ytilde.left)
      (_ : SmoothOfRelativeDimension k Ytilde.hom) (_ : IsProjective Ytilde.hom)
      (ρ : Ytilde ⟶ Γ) (_ : IsDominant ρ.left) (_ : IsProper ρ.left),
      Scheme.BirationalOver ρ.left (𝟙 Γ.left) := by
  let X : AlgScheme ℂ := AlgScheme.ofHom Γ.hom inferInstance inferInstance
  haveI : AlgebraicGeometry.IsIntegral X.left := inferInstanceAs (AlgebraicGeometry.IsIntegral Γ.left)
  haveI : IsProjective X.hom := inferInstanceAs (IsProjective Γ.hom)
  obtain ⟨S, hS⟩ := AlgebraicGeometry.exists_strong_resolution X
  obtain ⟨hint, hconn, hproj, _hdim, hbir, hprojS, hsmooth, _hpart, _hspec⟩ :=
    hironakaResolutionResidualBridge k X hΓdim S hS
  haveI : IsProjective S.composite := hprojS
  have hρdom : IsDominant S.composite := by
    obtain ⟨p, hp⟩ := hbir
    have h1 : IsDominant (p.iso.hom ≫ p.target.ι) := by
      haveI : IsDominant p.iso.hom := inferInstance
      haveI : IsDominant p.target.ι := Opens.isDominant_ι p.dense_target
      infer_instance
    have h2 : IsDominant (p.source.ι ≫ S.composite) := by
      have h3 : p.source.ι ≫ S.composite = p.iso.hom ≫ p.target.ι := by
        have hp' : p.iso.hom ≫ p.target.ι ≫ 𝟙 X.left = p.source.ι ≫ S.composite := hp
        simpa using hp'.symm
      rwa [h3]
    haveI : IsDominant (p.source.ι ≫ S.composite) := h2
    exact IsDominant.of_comp p.source.ι S.composite
  have hρprop : IsProper S.composite := inferInstance
  exact ⟨Over.mk (S.composite ≫ Γ.hom), hint, hconn, hsmooth, hproj,
    Over.homMk S.composite, hρdom, hρprop, hbir⟩

end HodgeAtoms
