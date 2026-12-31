module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.pasting

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

public section

/-- Coherent section gluing with the glued section chosen in a prescribed
equivalent category. -/
theorem thickening_pushout_evaluation {X X' Z P : Scheme.{u}} [IsAffine X] [IsAffine X'] [IsAffine Z] [IsAffine P]
    (i : X ⟶ X') (f : X ⟶ Z)
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (a : X' ⟶ P) (b : Z ⟶ P) (hP : IsPushout i f a b)
    (S : StackInGroupoids.{u}) (hS : IsAlgebraicStack S)

    {C : Type*} [Category* C] (G : C ≌ S.toSchPseudofunctor.obj ⟨op P⟩)
    (x : S.toSchPseudofunctor.obj ⟨op X⟩)
    (z : S.toSchPseudofunctor.obj ⟨op Z⟩)
    (y : S.toSchPseudofunctor.obj ⟨op X'⟩)
    (uZ : x ⟶ (S.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)
    (uY : x ⟶ (S.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y) :
    let compatible := fun (t : S.toSchPseudofunctor.obj ⟨op P⟩)
        (r : z ⟶ (S.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj t)
        (s : y ⟶ (S.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj t) =>
      (uZ ≫ (S.toSchPseudofunctor.map f.op.toLoc).toFunctor.map r ≫
        (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapComp b.op.toLoc f.op.toLoc)).inv.app t) ≫
        eqToHom (congrArg (fun k : X ⟶ P =>
          (S.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj t) hP.w.symm) =
      uY ≫ (S.toSchPseudofunctor.map i.op.toLoc).toFunctor.map s ≫
        (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapComp a.op.toLoc i.op.toLoc)).inv.app t

    ∃ q r s, compatible (G.functor.obj q) r s ∧
      ∀ q' r' s', compatible (G.functor.obj q') r' s' → Nonempty (q ≅ q') := by
  intro compatible
  obtain ⟨t,r,s,hw,hu⟩ := thickening_pushout_sections i f hi a b hP S hS x z y uZ uY
  let q := G.inverse.obj t
  let k : t ⟶ G.functor.obj q := (G.counitIso.app t).inv
  refine ⟨q, r ≫ (S.toSchPseudofunctor.map b.op.toLoc).toFunctor.map k,
    s ≫ (S.toSchPseudofunctor.map a.op.toLoc).toFunctor.map k, ?_, ?_⟩
  · dsimp only [compatible]
    erw [sectionLeg_naturality, sectionLeg_naturality, Category.assoc]
    have hn := eqToHom_naturality
      (fun j : X ⟶ P => (S.toSchPseudofunctor.map j.op.toLoc).toFunctor.map k) hP.w.symm
    erw [hn, ← Category.assoc, hw]
    rfl
  · intro q' r' s' hw'
    obtain ⟨e⟩ := hu (G.functor.obj q') r' s' hw'
    exact ⟨G.fullyFaithfulFunctor.preimageIso ((G.counitIso.app t) ≪≫ e)⟩

end
end HodgeAtoms.Stack
