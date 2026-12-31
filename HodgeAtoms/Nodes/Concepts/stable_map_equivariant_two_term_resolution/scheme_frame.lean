module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.quotient_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.atlas_fibre
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A torsor classified on a stack equivalent to a quasi-affine scheme is represented by a quasi-affine scheme. -/
theorem frameSquareOfScheme {S V : Scheme.{u}} (D : Grp (Over S))
    [IsAffineHom D.X.hom] [Smooth D.X.hom] {M : StackOver S}
    (g : StackOver.Hom M (quotientStackOver D.X (Over.mk (𝟙 S))))
    (e : StackInGroupoids.Hom (schemeStack V) M.X) (he : e.IsFiberwiseEquiv)
    [V.IsQuasiAffine] :
    ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) M.X), U.IsQuasiAffine ∧
      IsTwoCartesian (A := schemeStack U) (B := schemeStack S) (C := M.X)
        (D := (quotientStackOver D.X (Over.mk (𝟙 S))).X)
        (p.vcomp M.toBase) p (quotientAtlasMap D.X (Over.mk (𝟙 S))) g.left := by
  let B := quotientStackOver D.X (Over.mk (𝟙 S))
  let c : StackInGroupoids.Hom (schemeStack S) B.X := quotientAtlasMap D.X (Over.mk (𝟙 S))
  let t := e.vcomp g.left
  let x := (t.app ⟨op V⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)
  let Q : QuotientStackObj D.X (Over.mk (𝟙 S)) x.1.base := x.1.fiber
  obtain ⟨ha,_,_,_,_,E,_,_⟩ := quotientAtlasMap_fibreProduct D.X (Over.mk (𝟙 S)) V t
  have hE : StackInGroupoids.Hom.IsFiberwiseEquiv (X := schemeStack Q.E.left)
      (Y := twoFibreProductStack c t) E.hom :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun _ =>
      Bicategory.Equivalence.isEquivalence_hom_app E _
  have h := isTwoCartesian_vcomp_fiberwiseEquiv hE
    (isTwoCartesian_swap (isTwoCartesian_snd_fst c t))
  have h' := isTwoCartesian_postcomp_left_of_equiv (e := e) (bot' := g.left) h
    (fun W => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 he W.as.unop) rfl
  have hU : Q.E.left.IsQuasiAffine :=
    Scheme.IsQuasiAffine.of_isAffineHom (Q.π.left ≫ eqToHom x.2)
  exact ⟨Q.E.left, _, hU, frameSquareOverBase D g _ _ h'⟩

end HodgeAtoms
