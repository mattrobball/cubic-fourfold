module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.projective_direct_image_finite_type.projective_pushforward_affine_base_finiteness.closed_immersion_projective_bundle_pushforward_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.projective_direct_image_finite_type.projective_pushforward_affine_base_finiteness.projective_bundle_pushforward_affine_base_finiteness

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- For a projective morphism to a Noetherian scheme, the actual sections of a finite-type
quasi-coherent module over the inverse image of any affine open form a finite module over the
base sections. The module structure is the one on sections of the scheme-module pushforward,
induced by the morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.projective_direct_image_finite_type.projective_pushforward_affine_base_finiteness"]
theorem projective_pushforward_affine_base_finiteness
    (S Y : Scheme.{u}) (g : Y ⟶ S) [IsNoetherian S]
    [IsGrothendieckProjective g] (M : Y.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (U : S.Opens) (hU : IsAffineOpen U) :
    Module.Finite Γ(S, U) Γ((Scheme.Modules.pushforward g).obj M, U) := by
  rcases (inferInstance : IsGrothendieckProjective g).exists_isClosedImmersion with
    ⟨E, hE_qc, hE_finite, i, hi, hcomp⟩
  haveI : E.IsQuasicoherent := hE_qc
  haveI : E.IsFiniteType := hE_finite
  haveI : IsClosedImmersion i := hi
  let N : E.projectiveBundle.Modules := (Scheme.Modules.pushforward i).obj M
  have hN :=
    HodgeAtoms.closed_immersion_projective_bundle_pushforward_finite_type S E Y i M
  haveI : N.IsQuasicoherent := hN.1
  haveI : N.IsFiniteType := hN.2
  have hP :=
    HodgeAtoms.projective_bundle_pushforward_affine_base_finiteness S E N U hU
  let e :
      ((Scheme.Modules.pushforward E.projectiveBundleπ).obj N) ≅
        ((Scheme.Modules.pushforward g).obj M) :=
    (Scheme.Modules.pushforwardComp i E.projectiveBundleπ).app M ≪≫
      (Scheme.Modules.pushforwardCongr hcomp).app M
  letI : Module.Finite Γ(S, U)
      Γ((Scheme.Modules.pushforward E.projectiveBundleπ).obj N, U) := hP
  let f : Γ((Scheme.Modules.pushforward E.projectiveBundleπ).obj N, U) →ₗ[Γ(S, U)]
      Γ((Scheme.Modules.pushforward g).obj M, U) := {
    toFun := ConcreteCategory.hom (C := AddCommGrpCat) (e.hom.app U)
    map_add' := by
      intro x y
      exact map_add (ConcreteCategory.hom (C := AddCommGrpCat) (e.hom.app U)) x y
    map_smul' := by intro r x; exact Scheme.Modules.Hom.app_smul e.hom r x }
  let fInv : Γ((Scheme.Modules.pushforward g).obj M, U) →ₗ[Γ(S, U)]
      Γ((Scheme.Modules.pushforward E.projectiveBundleπ).obj N, U) := {
    toFun := ConcreteCategory.hom (C := AddCommGrpCat) (e.inv.app U)
    map_add' := by
      intro x y
      exact map_add (ConcreteCategory.hom (C := AddCommGrpCat) (e.inv.app U)) x y
    map_smul' := by intro r x; exact Scheme.Modules.Hom.app_smul e.inv r x }
  exact Module.Finite.of_surjective f (by
    intro z
    exact ⟨fInv z, by
      change (e.inv.app U ≫ e.hom.app U) z = z
      rw [← Scheme.Modules.Hom.comp_app]
      rw [e.inv_hom_id, Scheme.Modules.Hom.id_app]
      rfl⟩)

end HodgeAtoms
