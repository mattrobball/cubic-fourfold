module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.lift_reindex_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.square_witness_iso

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The gluing map of a relabeled point is determined after passage to marked families. -/
theorem relabelSliceGluing (n : ℕ) (S : Scheme.{0}) (σ : Equiv.Perm (Fin n))
    (s : LocallyDiscrete (Over S)ᵒᵖ) :
    let L := ((markedCurveStackLiftToFamilies n S).app s).toFunctor
    let t := ((UniversalPrestableCurve.restrictMorphism S
      (markedCurveStackReindex.{0} n σ)).app s).toFunctor
    let T := (((Over.forget S).op.toPseudofunctor.whiskerLeft
      (markedCurveFamiliesReindex.{0} n σ)).app s).toFunctor
    ∀ {a a' b : (prestableCurveStack n S).obj s}
      (m : a ≅ b) (m' : a' ≅ t.obj b) (e : a' ≅ t.obj a)
      {X : (markedCurveFamilies.{0} n).obj ⟨op s.as.unop.left⟩}
      (k : L.obj a ⟶ X) (z : X ⟶ L.obj b) (k' : L.obj a' ⟶ T.obj X),
      L.map (ULiftHom.up.map m.hom) = k ≫ z →
      L.map (ULiftHom.up.map m'.hom) = k' ≫ T.map z →
      HEq (L.map (ULiftHom.up.map e.hom) ≫ T.map k) k' →
      m'.hom = e.hom ≫ t.map m.hom := by
  intro L t T a a' b m m' e X k z k' hx hy he
  have : L.Faithful := markedCurveStackLiftToFamilies_faithful n S s
  obtain ⟨v, hv⟩ := markedCurveStackLiftToFamilies_reindexComponents n S σ
  have hn := (v.inv.as.app s).toNatTrans.naturality (ULiftHom.up.map m.hom)
  rw [hv, hv, Category.comp_id, Category.id_comp] at hn
  have h : L.map (ULiftHom.up.map (t.map m.hom)) = T.map (L.map (ULiftHom.up.map m.hom)) :=
    hn.symm
  have h' : L.map (ULiftHom.up.map m'.hom) =
      L.map (ULiftHom.up.map e.hom) ≫ L.map (ULiftHom.up.map (t.map m.hom)) := by
    rw [hy, h, hx, T.map_comp, ← Category.assoc, eq_of_heq he]
  have h'' := L.map_injective (h'.trans (L.map_comp _ _).symm)
  exact congrArg ULift.down h''

end HodgeAtoms.Stack
