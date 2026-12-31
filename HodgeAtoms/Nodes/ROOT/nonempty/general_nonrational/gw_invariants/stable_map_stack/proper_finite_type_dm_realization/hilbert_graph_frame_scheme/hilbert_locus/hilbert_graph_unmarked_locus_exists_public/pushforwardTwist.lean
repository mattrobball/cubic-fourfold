module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective_public.relativeProjectiveCarrier
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.chartSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.symmetricTwist
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

universe u

/-- The part of relative projective space over an affine open `U` of the base is the projective
spectrum of a symmetric algebra, and `𝒪(1)` restricts to the twisting sheaf. -/
theorem exists_projectiveChart (B : Scheme.{u}) (e : ℕ) (U : B.affineOpens) :
    ∃ (j : Proj (SymmetricAlgebra.grading Γ(B, U) Γ(relativeProjectiveCarrier B e, U)) ⟶
        (relativeProjectiveE B e).left) (_ : IsOpenImmersion j),
      j ≫ (relativeProjectiveE B e).hom =
        affineProjectiveBundle.π Γ(B, U) Γ(relativeProjectiveCarrier B e, U) ≫ U.2.fromSpec ∧
      (relativeProjectiveE B e).hom ⁻¹ᵁ U.1 = j.opensRange ∧
      Nonempty ((Scheme.Modules.restrictFunctor j).obj (relativeProjectiveO1 B e).obj ≅
        Proj.twistingSheaf
          (SymmetricAlgebra.grading Γ(B, U) Γ(relativeProjectiveCarrier B e, U)) 1) := by
  have hF : (relativeProjectiveCarrier B e).IsQuasicoherent :=
    (TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free B (ULift.{u} (Fin (e + 1)))).property
  let G := projectiveBundleGluingData (relativeProjectiveCarrier B e)
  have hj : IsOpenImmersion (colimit.ι G.functor U) := G.cover.map_prop U
  refine ⟨colimit.ι G.functor U, hj, ?_, ?_, relativeProjectiveO1_chart B e U⟩
  · exact (G.ι_toBase U).trans (Category.assoc _ _ _)
  · exact (congrArg (fun V => G.toBase ⁻¹ᵁ V) (Scheme.Opens.opensRange_ι U.1).symm).trans
      (G.toBase_preimage_eq_opensRange_ι U)

/-- If the part of `P` over an affine open `U` of the base is the projective spectrum of the
symmetric algebra of a free module of finite rank at least two, and a module `L` on `P` restricts
there to the twisting sheaf, then the sections over `U` of the direct image of `L` are a finite
projective module. -/
theorem finite_projective_sections_pushforward {P B : Scheme.{u}} (q : P ⟶ B) {U : B.Opens}
    (hU : IsAffineOpen U) (E : Type u) [AddCommGroup E] [Module Γ(B, U) E] {κ : Type*} [Finite κ]
    [Nontrivial κ] (b : Module.Basis κ Γ(B, U) E)
    (j : Proj (SymmetricAlgebra.grading Γ(B, U) E) ⟶ P) [IsOpenImmersion j]
    (hcomp : j ≫ q = affineProjectiveBundle.π Γ(B, U) E ≫ hU.fromSpec)
    (hj : q ⁻¹ᵁ U = j.opensRange) (L : P.Modules)
    (τ : (Scheme.Modules.restrictFunctor j).obj L ≅
      Proj.twistingSheaf (SymmetricAlgebra.grading Γ(B, U) E) 1) :
    Module.Finite Γ(B, U) Γ((Scheme.Modules.pushforward q).obj L, U) ∧
      Module.Projective Γ(B, U) Γ((Scheme.Modules.pushforward q).obj L, U) := by
  have h : ⊤ ≤ (j ≫ q) ⁻¹ᵁ U := by
    intro x _
    rw [Scheme.Hom.comp_preimage, hj]
    exact ⟨x, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := exists_addEquiv_sections_pushforward q j U hj L _ τ h
  have hc : ∀ c : Γ(B, U), (j ≫ q).appLE U ⊤ h c =
      (Proj.toSpecCoeff (SymmetricAlgebra.grading Γ(B, U) E)).appTop
        ((Scheme.ΓSpecIso (.of Γ(B, U))).inv c) := by
    intro c
    rw [toSpecCoeff_grading]
    exact ConcreteCategory.congr_hom (appLE_eq_of_eq_comp_fromSpec hU _ _ hcomp h) c
  let e₁ : E ≃ₗ[Γ(B, U)] SymmetricAlgebra.grading Γ(B, U) E 1 :=
    (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv Γ(B, U) E).symm
  let tw := Proj.toTwistingSheaf (SymmetricAlgebra.grading Γ(B, U) E) (n := 1) (j := 1) rfl ⊤
  let lin : E →ₗ[Γ(B, U)] Γ((Scheme.Modules.pushforward q).obj L, U) :=
    { toFun := fun x => Ψ.symm (tw (e₁ x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun c x => by
        apply Ψ.injective
        rw [RingHom.id_apply, hΨ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hc,
          map_smul]
        exact (Proj.toSpecCoeff_appTop_smul_toTwistingSheaf
          (SymmetricAlgebra.grading Γ(B, U) E) (n := 1) (j := 1) rfl c (e₁ x)).symm }
  have hlin : Function.Bijective lin :=
    Ψ.symm.bijective.comp ((bijective_toTwistingSheaf_grading Γ(B, U) E b).comp e₁.bijective)
  have hfree : Module.Free Γ(B, U) E := Module.Free.of_basis b
  have hfin : Module.Finite Γ(B, U) E := Module.Finite.of_basis b
  exact ⟨Module.Finite.equiv (LinearEquiv.ofBijective lin hlin),
    Module.Projective.of_equiv (LinearEquiv.ofBijective lin hlin)⟩

/-- The direct image of `𝒪(1)` from relative projective space of positive dimension to its base is
finite locally free. -/
theorem isFiniteLocallyFree_pushforward_relativeProjectiveO1 (B : Scheme.{u}) (e : ℕ)
    (he : 1 ≤ e) :
    Scheme.Modules.isFiniteLocallyFree B
      ((Scheme.Modules.pushforward (relativeProjectiveE B e).hom).obj
        (relativeProjectiveO1 B e).obj) := by
  have hproj : IsGrothendieckProjective (relativeProjectiveE B e).hom :=
    (relativeProjectiveE_package B e).1
  have hproper : IsProper (relativeProjectiveE B e).hom := inferInstance
  have hqc : ((Scheme.Modules.pushforward (relativeProjectiveE B e).hom).obj
      (relativeProjectiveO1 B e).obj).IsQuasicoherent := inferInstance
  have hfin : Nontrivial (Fin (e + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hnt : Nontrivial (ULift.{u} (Fin (e + 1))) := Equiv.ulift.nontrivial
  refine Scheme.Modules.isFiniteLocallyFree_of_finite_projective_sections _
    (fun U : B.affineOpens => U.1) (fun U => U.2) (iSup_affineOpens_eq_top B) fun U => ?_
  obtain ⟨j, hj, hcomp, hrange, ⟨τ⟩⟩ := exists_projectiveChart B e U
  let b : Module.Basis (ULift.{u} (Fin (e + 1))) Γ(B, U) Γ(relativeProjectiveCarrier B e, U) :=
    TauCeti.SheafOfModules.freeBasis (R := B.sheaf) (ULift.{u} (Fin (e + 1))) (Opposite.op U.1)
  exact finite_projective_sections_pushforward (relativeProjectiveE B e).hom U.2
    Γ(relativeProjectiveCarrier B e, U) b j hcomp hrange _ τ

end HodgeAtoms.HilbertGraph
