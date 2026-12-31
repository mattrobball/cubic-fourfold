module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_on_test
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.pointIso

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CartesianMonoidalCategory MonoidalCategory CategoricalPullback
open scoped CommRingObj MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

attribute [local instance] CategoryTheory.uliftCategory

open RepresentedCone

/-- Restricted scalar sections agree in the action domain of a represented scheme. -/
@[blueprint "cone_represented_scalar_restriction"]
theorem representedScalarRestriction {S U : Scheme.{u}} (sU : U ⟶ S) (C : Over U) :
    let q := HodgeAtoms.schemeStackMap C.hom
    let p := HodgeAtoms.schemeStackMap sU
    let Z := schemeStack C.left
    Nonempty (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
      (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙ scalarSectionOnTest q p T' (f.appTop s) ≅
        scalarSectionOnTest q p T s ⋙
          ((actionDomain (schemeStack U) Z q p).map f.op.toLoc).toFunctor) := by
  let q := HodgeAtoms.schemeStackMap C.hom
  let p := HodgeAtoms.schemeStackMap sU
  let Z := schemeStack C.left
  refine ⟨?_⟩
  intro T T' f s
  let source := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
    scalarSectionOnTest q p T' (f.appTop s)
  let target := scalarSectionOnTest q p T s ⋙
    ((actionDomain (schemeStack U) Z q p).map f.op.toLoc).toFunctor
  have assemble {F G : Z.toSchPseudofunctor.obj ⟨op T⟩ ⥤
      (actionDomain (schemeStack U) Z q p).obj ⟨op T'⟩}
      (h : ∀ z, Nonempty (F.obj z ≅ G.obj z)) : Nonempty (F ≅ G) := by
    as_aux_lemma =>
      refine ⟨NatIso.ofComponents (fun z => Classical.choice (h z)) ?_⟩
      intro x y k
      apply CategoricalPullback.hom_ext
      · apply CategoricalPullback.hom_ext <;> exact Discrete.hom_eq
      · exact Discrete.hom_eq
  have components (z) : Nonempty (source.obj z ≅ target.obj z) := by
    as_aux_lemma =>
      refine ⟨?_⟩
      refine CategoricalPullback.mkIso (CategoricalPullback.mkIso
          (pointIso (W := AffineSpace PUnit.{u + 1} S) (T := T') ?_)
          (pointIso (W := U) (T := T') ?_) ?_) (Iso.refl _) ?_
      · change AffineSpace.homOfVector (((f ≫ z.down.as) ≫ C.hom) ≫ sU)
            (fun _ : PUnit.{u + 1} => f.appTop s) =
          f ≫ AffineSpace.homOfVector ((z.down.as ≫ C.hom) ≫ sU) (fun _ => s)
        rw [AffineSpace.comp_homOfVector] <;> rfl
      · change (f ≫ z.down.as) ≫ C.hom = f ≫ (z.down.as ≫ C.hom)
        exact Category.assoc f z.down.as C.hom
      · exact Discrete.hom_eq
      · exact Discrete.hom_eq
  exact Classical.choice (assemble components)

end HodgeAtoms.Cones
