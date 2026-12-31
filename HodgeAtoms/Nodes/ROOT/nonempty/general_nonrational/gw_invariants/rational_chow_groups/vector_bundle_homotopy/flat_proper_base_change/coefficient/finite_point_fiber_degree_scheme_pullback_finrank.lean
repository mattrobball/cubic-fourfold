module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.finite_of_finite_sections
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The finite point fibre degree of a scheme-stack map at a scheme point is
the finrank of global functions of the scheme pullback: represented by
`scheme_pullback_space_rep`, finite when the pullback projection is finite,
and zero in both readings (degree zero via transport through
`space_representation_iso_over_base`, finrank zero via local quasi-finiteness
of the étale base change) otherwise. Step of `atlasGenericRankRho_eq`. -/
@[blueprint "finite_point_fiber_degree_scheme_pullback_finrank"]
theorem finitePointFiberDegree_schemePullback_finrank {F : Type u} [Field F]
    {U H : Scheme.{u}} (ρ : U ⟶ H) [Etale ρ]
    (φ : Spec (CommRingCat.of F) ⟶ H) :
    finitePointFiberDegree (HodgeAtoms.schemeStackMap ρ)
        (HodgeAtoms.schemeStackMap φ) =
      (letI : Algebra F ((Limits.pullback ρ φ).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
            (Limits.pullback.snd ρ φ).appTop).hom.toAlgebra;
        Module.finrank F ((Limits.pullback ρ φ).presheaf.obj (op ⊤))) := by
  obtain ⟨R, eP, hbasePre⟩ := spaceRep_schemePullback ρ φ
  by_cases hfin : IsFinite (Limits.pullback.snd ρ φ)
  · haveI : IsFinite (Limits.pullback.snd ρ φ) := hfin
    have hdegEq := finitePointFiberDegree_eq_of_finiteSpaceRep
      (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap φ) R
      (Limits.pullback ρ φ) eP (by rw [hbasePre]; exact hfin)
    rw [hbasePre] at hdegEq
    rw [hdegEq]
    letI : Algebra F ((Limits.pullback ρ φ).presheaf.obj (op ⊤)) :=
      ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
        (Limits.pullback.snd ρ φ).appTop).hom.toAlgebra
    exact Scheme.Hom.finrank_eq_finrank_of_field
      (Limits.pullback.snd ρ φ) rfl _
  · have hdeg0 : finitePointFiberDegree (HodgeAtoms.schemeStackMap ρ)
        (HodgeAtoms.schemeStackMap φ) = 0 := by
      by_contra hne
      obtain ⟨R0, T0, e0, hfin0, -⟩ :=
        exists_nonempty_finite_fiber_of_ne_zero
          (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap φ) hne
      obtain ⟨eps, heps⟩ := space_representation_iso_over_base R0 R
      let g0 : T0 ⟶ Spec (CommRingCat.of F) :=
        yoneda.preimage (e0.hom ≫ R0.toBase)
      have he0 : e0.hom ≫ R0.toBase = yoneda.map g0 := by
        show e0.hom ≫ R0.toBase =
          yoneda.map (yoneda.preimage (e0.hom ≫ R0.toBase))
        exact (yoneda.map_preimage _).symm
      have he : eP.hom ≫ R.toBase =
          yoneda.map (Limits.pullback.snd ρ φ) := by
        rw [← hbasePre, yoneda.map_preimage]
      let eY : yoneda.obj T0 ≅ yoneda.obj (Limits.pullback ρ φ) :=
        e0 ≪≫ eps ≪≫ eP.symm
      let eT : T0 ≅ Limits.pullback ρ φ := yoneda.preimageIso eY
      have heY : eY.hom ≫ yoneda.map (Limits.pullback.snd ρ φ) =
          yoneda.map g0 := by
        calc eY.hom ≫ yoneda.map (Limits.pullback.snd ρ φ)
            = e0.hom ≫ eps.hom ≫ eP.symm.hom ≫
                yoneda.map (Limits.pullback.snd ρ φ) := rfl
          _ = e0.hom ≫ eps.hom ≫ R.toBase := by
                rw [← he]; simp
          _ = e0.hom ≫ R0.toBase := by simp [heps]
          _ = yoneda.map g0 := he0
      have heT : eT.hom ≫ Limits.pullback.snd ρ φ = g0 := by
        apply yoneda.map_injective
        simpa [eT, heY] using
          (show yoneda.map (eT.hom ≫ Limits.pullback.snd ρ φ) =
            yoneda.map g0 by simp)
      have hg : Limits.pullback.snd ρ φ = eT.inv ≫ g0 := by
        rw [← heT]; simp
      apply hfin
      change IsFinite (Limits.pullback.snd ρ φ)
      rw [hg]
      haveI : IsFinite g0 := hfin0
      infer_instance
    rw [hdeg0]
    letI : Algebra F ((Limits.pullback ρ φ).presheaf.obj (op ⊤)) :=
      ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
        (Limits.pullback.snd ρ φ).appTop).hom.toAlgebra
    symm
    show Module.finrank F ((Limits.pullback ρ φ).presheaf.obj (op ⊤)) = 0
    apply Module.finrank_of_infinite_dimensional
    intro hfinΓ
    apply hfin
    haveI : Module.Finite F
        ((Limits.pullback ρ φ).presheaf.obj (op ⊤)) := hfinΓ
    haveI : LocallyQuasiFinite (Limits.pullback.snd ρ φ) :=
      Stacks.AlgebraicGeometry.LocallyQuasiFinite.of_etale _
    exact HodgeAtoms.isFinite_of_locallyQuasiFinite_of_finite_sections
      (Limits.pullback.snd ρ φ) rfl

end HodgeAtoms.Stack
