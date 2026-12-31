module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
public import TauCeti.AlgebraicGeometry.Modules.Stalk

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projective_bundle_map_relative_proj_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relative_proj_degree_one_quotient_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautological_quotient_factorization_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- At a point of the changed projective bundle, any relation among the pulled-back
degree-one generators still vanishes in the new twisting line. -/
@[blueprint "scheme_tautological_quotient_stalk_kernel"]
theorem schemeTautologicalQuotient_stalk_kernel {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
    let hsq : f ≫ π = π' ≫ g :=
      (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e).w
    let q := (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
      (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
      (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
      (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D) ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm
    let q' := (Scheme.Modules.pullback π').map e.hom ≫
      schemeQuasicoherentDegreeOneQuotient D'
    ∀ (x : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules)),
      LinearMap.ker (q.stalkₗ x) ≤ LinearMap.ker (q'.stalkₗ x) := by
  intro f π π' hsq q q' x
  obtain ⟨φ, hφ, he, k, hk, hf⟩ := projectiveBundleMap_relativeProj_square g D D' e
  obtain ⟨w, ψ, hψ⟩ := relativeProj_degreeOneQuotient_pullback g D D' φ e.hom he k hk
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)).obj ⟶
      (schemeTautologicalO1 D').obj, q ≫ Ψ = q' :=
    tautologicalQuotient_factorization_transport g D D' e.hom f hsq k hf w ψ hψ
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have hcomp : q'.stalkₗ x v = Ψ.stalkₗ x (q.stalkₗ x v) := by
    rw [← hΨ, Scheme.Modules.Hom.stalkₗ_comp, LinearMap.comp_apply]
  rw [hcomp, hv, map_zero]

end HodgeAtoms.Stack
