module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_cover
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_preimage_le
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms

/-- Degree-γ opens pull back along morphisms of finite-type complex schemes. -/
@[blueprint "finite_type_degree_locus_base_change"]
theorem finiteTypeHomologicalDegreeOpen_pullback
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S S' : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    [LocallyOfFiniteType S'.hom] [QuasiCompact S'.hom] (g : S' ⟶ S)
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))) :
    let ξ' := ((Stack.markedMapSlicePseudofunctor sY n).map g.op.toLoc).toFunctor.obj ξ
    let U := finiteTypeHomologicalDegreeOpen Y sY n S ξ γ
    let U' := finiteTypeHomologicalDegreeOpen Y sY n S' ξ' γ
    U' = g.left ⁻¹ᵁ U ∧
      Nonempty (Over.mk U'.ι ≅ Over.mk (pullback.fst g.left U.ι)) := by
  -- two degree-γ opens of the same marked map over a locally finite-type complex base meet
  -- only when the classes agree: every connected component has a complex point
  have hdisj : ∀ (T : Over (Spec (.of ℂ))) [LocallyOfFiniteType T.hom]
      (η : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T)))
      (γ₁ γ₂ : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint (Over.mk sY))) (x : T.left),
      x ∈ finiteTypeHomologicalDegreeOpen Y sY n T η γ₁ →
      x ∈ finiteTypeHomologicalDegreeOpen Y sY n T η γ₂ → γ₁ = γ₂ := by
    intro T _ η γ₁ γ₂ x h₁ h₂
    let _ : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
    have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
    obtain ⟨Z₁, ⟨t₁, rfl⟩, hx₁, hZ₁⟩ := h₁
    obtain ⟨Z₂, ⟨t₂, rfl⟩, hx₂, hZ₂⟩ := h₂
    obtain ⟨y, hyC, hy⟩ := nonempty_inter_closedPoints (Z := connectedComponent x)
      ⟨x, mem_connectedComponent⟩ isOpen_connectedComponent.isLocallyClosed
    let s : ComplexPoint T := Over.homMk (pointOfClosedPoint T.hom y hy)
      (pointOfClosedPoint_comp T.hom y hy)
    have hs : s.underlying = y := pointOfClosedPoint_apply T.hom y hy _
    have hs₁ : s.underlying ∈ connectedComponent t₁ := by
      rw [hs, connectedComponent_eq hx₁]; exact hyC
    have hs₂ : s.underlying ∈ connectedComponent t₂ := by
      rw [hs, connectedComponent_eq hx₂]; exact hyC
    exact (hZ₁ s hs₁).symm.trans (hZ₂ s hs₂)
  -- stated on the written-out terms (not the `let` names) so that matching stays syntactic
  have hle := finiteTypeHomologicalDegreeOpen_preimage_le Y sY n S S' g ξ
  have hOpen : finiteTypeHomologicalDegreeOpen Y sY n S'
      (((Stack.markedMapSlicePseudofunctor sY n).map g.op.toLoc).toFunctor.obj ξ) γ =
      g.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n S ξ γ := by
    refine le_antisymm ?_ (hle γ)
    intro x hx
    obtain ⟨γ₀, hγ₀⟩ := finiteTypeHomologicalDegreeOpen_cover Y sY n S ξ (g.left x)
    have hx₀ := hle γ₀ hγ₀
    have := hdisj S' _ γ γ₀ x hx hx₀
    subst this
    exact hγ₀
  refine ⟨hOpen, ?_⟩
  rw [hOpen]
  exact ⟨Over.isoMk (pullbackRestrictIsoRestrict g.left _).symm
    (pullbackRestrictIsoRestrict_inv_fst g.left _)⟩

end HodgeAtoms
