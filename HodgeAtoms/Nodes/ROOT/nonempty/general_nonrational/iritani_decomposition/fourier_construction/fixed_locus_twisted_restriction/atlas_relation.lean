module
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- A smooth scheme chart for the relation of equality in the stack point space. -/
theorem bigJFixed_atlas_relation {X : StackInGroupoids.{0}}
    (A : SmoothAtlas X.toSchPseudofunctor) :
    ∃ (W : Scheme.{0}) (f g : W ⟶ A.U), Smooth g ∧
      (∀ x y, StackPoints.ofScheme (X := X) A.map x = StackPoints.ofScheme A.map y →
        ∃ z : W, f z = x ∧ g z = y) ∧
      ∀ (S : Scheme.{0}) (s : S ⟶ W),
        Nonempty ((A.map.app ⟨op S⟩).toFunctor.obj
          (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨s ≫ f⟩⟩) ≅
          (A.map.app ⟨op S⟩).toFunctor.obj
          (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨s ≫ g⟩⟩)) := by
  obtain ⟨R,hR⟩ := ((isRepresentableWith_iff _).mp A.isSmooth).2.2 A.U A.map
  obtain ⟨p,hp⟩ := (holdsViaSome_iff_exists _).mp hR
  let l (u : R.space ⟶ yoneda.obj A.U) := yoneda.preimage (p.a ≫ u)
  refine ⟨p.U,l R.toSource,l R.toBase,hp,?_,?_⟩
  · intro x y eq
    obtain ⟨L,hL,t,a,b,rfl,rfl,⟨i⟩⟩ := (StackPoints.ofScheme_eq_iff A.map x y).mp eq
    let c : Limits.CategoricalPullback (A.map.app ⟨op L⟩).toFunctor
        (A.map.app ⟨op L⟩).toFunctor :=
      ⟨show ULift.{1} (Discrete (L ⟶ A.U)) from ⟨⟨a⟩⟩,
       show ULift.{1} (Discrete (L ⟶ A.U)) from ⟨⟨b⟩⟩,i⟩
    let r : FieldPoint R.space := ⟨L,hL,R.pointOf c⟩
    obtain ⟨z,hz⟩ := etaleAtlas_points_surjective p.a p.isEtaleAtlas (Points.mk r)
    change Points.map p.a (schemePoint p.U z) = Points.mk r at hz
    have e (u : R.space ⟶ yoneda.obj A.U) :
        l u z = (show L ⟶ A.U from u.app (op L) (R.pointOf c)) t := by
      apply schemePoint_injective
      rw [← schemePoint_map,show yoneda.map (l u) = p.a ≫ u from yoneda.map_preimage _,
        pointsMap_comp,hz,Points.map_mk]
      let v : L ⟶ A.U := u.app (op L) (R.pointOf c)
      change Points.mk (F := yoneda.obj A.U) ⟨L,hL,v⟩ = schemePoint A.U (v t)
      rw [← schemePoint_map]
      simp only [schemePoint,Points.map_mk]
      apply Points.sound
      refine ⟨Spec (L.residueField t),⟨L.residueField t,Field.toIsField _,⟨Iso.refl _⟩⟩,
        L.fromSpecResidueField t,𝟙 _,?_⟩
      simp
    refine ⟨z,?_,?_⟩
    · rw [e,R.toSource_pointOf]; rfl
    · rw [e,R.toBase_pointOf]; rfl
  · intro S s
    let q := p.a.app (op S) s
    have leg (u : R.space ⟶ yoneda.obj A.U) : u.app (op S) q = s ≫ l u := by
      exact (congrArg (fun h : yoneda.obj p.U ⟶ yoneda.obj A.U => h.app (op S) s)
        (yoneda.map_preimage (p.a ≫ u))).symm
    have fst : (R.objOf q).fst =
        (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨s ≫ l R.toSource⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op S)).injective
      exact (R.toSource_app (op S) q).symm.trans (leg _)
    have snd : (R.objOf q).snd =
        (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨s ≫ l R.toBase⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op S)).injective
      exact (R.toBase_app (op S) q).symm.trans (leg _)
    rw [← fst,← snd]
    exact ⟨(R.objOf q).iso⟩
end HodgeAtoms
