module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.standard_atlas_fibre

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The trivial torsor atlas of a quotient by a smooth affine group is affine over every test scheme. -/
theorem quotientAtlasAffineOverTest {S : Scheme.{u}} (G P : Over S) [GrpObj G]
    [IsAffineHom G.hom] [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    [ModObj G P] :
    IsRepresentableWith affineOverTest (quotientAtlasMap G P) := by
  obtain ⟨ha, _⟩ := quotientAtlasMap_isRepresentable G P
  refine ⟨ha.1, ha.2.1, fun T t => ?_⟩
  obtain ⟨Q, R, e, h⟩ := quotientAtlasMap_exists_spaceRep_torsor G P T t
  refine ⟨R, Q.E.left, e.symm, ?_⟩
  change IsAffineHom (yoneda.preimage (e.inv ≫ R.toBase))
  rw [h, yoneda.preimage_map]
  have := Q.isTorsor
  exact fppfTorsor_isAffineHom (G := G) Q.π

/-- A scheme obtained by base change of the trivial torsor atlas of a smooth affine group along a map to its classifying stack is a smooth surjective atlas affine over the source stack. -/
theorem frameAtlasOfCartesian {S U : Scheme.{u}} (D : Grp (Over S))
    [IsAffineHom D.X.hom] [Smooth D.X.hom]
    {M : StackOver S} (p : StackInGroupoids.Hom (schemeStack U) M.X)
    (g : StackOver.Hom M (quotientStackOver D.X (Over.mk (𝟙 S))))
    (h : IsTwoCartesian (A := schemeStack U) (B := schemeStack S) (C := M.X)
      (D := (quotientStackOver D.X (Over.mk (𝟙 S))).X)
      (p.vcomp M.toBase) p (quotientAtlasMap D.X (Over.mk (𝟙 S))) g.left) :
    IsRepresentableWith (HoldsViaSome @Smooth) p ∧
    IsRepresentableWith (HoldsViaSome @Surjective) p ∧
    IsRepresentableWith affineOverTest p := by
  obtain ⟨hs, ht⟩ := quotientAtlasMap_isRepresentable D.X (Over.mk (𝟙 S))
  have hc := isTwoCartesian_swap h
  exact ⟨isRepresentableWith_fst_of_isTwoCartesian hc hs,
    isRepresentableWith_fst_of_isTwoCartesian hc ht,
    isRepresentableWith_fst_of_isTwoCartesian hc (quotientAtlasAffineOverTest D.X (Over.mk (𝟙 S)))⟩

end HodgeAtoms
