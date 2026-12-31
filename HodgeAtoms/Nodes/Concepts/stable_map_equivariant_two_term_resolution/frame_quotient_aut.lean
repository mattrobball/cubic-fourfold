module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_aut_points
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_aut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.standard_atlas_fibre
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_affine

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

open scoped MonObj

set_option backward.isDefEq.respectTransparency false in
/-- The automorphisms of the trivial object of a smooth affine group quotient of the base form an affine group scheme with restriction given by conjugation. -/
theorem frameQuotientAutomorphisms {S : Scheme.{u}} (D : Over S)
    [GrpObj D] [IsAffineHom D.hom] [Smooth D.hom] [LocallyOfFiniteType D.hom]
    [QuasiCompact D.hom] :
    let B := (quotientStackOver D (Over.mk (𝟙 S))).X.toSchPseudofunctor
    let e := quotientAtlasMap D (Over.mk (𝟙 S))
    let X := fun T : Over S => (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩
    ∃ (G : Grp (Over S)) (_aff : IsAffineHom G.X.hom) (a : ∀ T : Over S, (T ⟶ G.X) ≃ (X T ≅ X T)),
      (∀ {T T' : Over S} (f : T' ⟶ T) (g : T ⟶ G.X),
        a T' (f ≫ g) = framePointRestriction e f.left T.hom T'.hom (Over.w f).symm ≪≫
          (B.map f.left.op.toLoc).toFunctor.mapIso (a T g) ≪≫
          (framePointRestriction e f.left T.hom T'.hom (Over.w f).symm).symm) ∧
      (∀ T, a T 1 = Iso.refl _) ∧ ∀ T x y, a T (x * y) = a T x ≪≫ a T y := by
  intro B e X
  obtain ⟨Q,R,j,hj⟩ := quotientAtlasMap_exists_spaceRep_torsor D (Over.mk (𝟙 S)) S e
  obtain ⟨d,hd,hn,hs⟩ := frameSpaceRepPoints R Q.π.left j.symm hj
  let G := Over.mk Q.π.left
  have hf (A : Scheme.{u}ᵒᵖ) (x : A.unop ⟶ Q.E.left) :
      (d A x).fst = ULift.up (Discrete.mk (x ≫ Q.π.left)) := by
    have h := frameQuotientProjection D e (T := A.unop) (d A x)
    have h0 := frameQuotientAtlasBase D (𝟙 S)
    rw [hs] at h
    exact h.trans (congrArg (fun y => ULift.up (Discrete.mk y))
      ((congrArg (fun z => (x ≫ Q.π.left) ≫ z) h0).trans (Category.comp_id _)))
  obtain ⟨inst,a,ha,ho,hm⟩ := frameAutPointEquiv G e d hd hn hf hs
  have := Q.isTorsor
  exact ⟨{ X := G, grp := inst },fppfTorsor_isAffineHom (G := D) Q.π,a,ha,ho,hm⟩

end HodgeAtoms
