module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩
local notation "restrict(" W ", " f ", " z ")" =>
  ((W).toSchPseudofunctor.map (f).op.toLoc).toFunctor.obj (z)

set_option maxRecDepth 2048 in
@[blueprint "closed_substack_etale_descent_cone_algebraic_joint"]
theorem closedSubstack_etale_descent_cone_algebraic_joint {X : StackInGroupoids.{u}}
    {I : Type u} (U : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) X)
    (hvEtale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hvSurj : ∀ (T : Scheme.{u}) (x : fibre(X, T)),
      ∃ R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T, ∀ a : R.I₀,
        ∃ i : I, (saturatedImage (v i)).prop ⟨op (R.X a)⟩ (restrict(X, R.f a, x))) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
  intro T t x
  let zT := (t.app ⟨op T⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  obtain ⟨Rc, hRc⟩ := hvSurj T zT
  have : Scheme.JointlySurjective Scheme.etalePrecoverage :=
    Scheme.instJointlySurjectivePrecoverage
  obtain ⟨a, y0, hy0⟩ := Rc.exists_eq x
  obtain ⟨i, hi⟩ := hRc a
  rw [saturatedImage_prop_iff] at hi
  obtain ⟨w, ⟨e⟩⟩ := hi
  obtain ⟨R, _hP⟩ := (hvEtale i).2.2 T t
  let L : Scheme.{u} := Spec ((Rc.X a).residueField y0)
  let l : L ⟶ Rc.X a := (Rc.X a).fromSpecResidueField y0
  let q : L ⟶ T := l ≫ Rc.f a
  let wL := ((schemeStack (U i)).toSchPseudofunctor.map l.op.toLoc).toFunctor.obj w
  let uL := ((schemeStack T).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  let e1 := CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso (v i) l.op.toLoc w
  let e2 := ((X.toSchPseudofunctor.map l.op.toLoc).toFunctor).mapIso e
  let e3 := (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
    (Rc.f a) l q rfl zT).symm
  let e4 := (CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso t q.op.toLoc
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).symm
  let c : CategoryTheory.Limits.CategoricalPullback
      ((v i).app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
    ⟨wL, uL, e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩
  refine ⟨i, R, Points.mk ⟨L, IsSpecOfField.ofSpec _ (Field.toIsField _), R.pointOf c⟩, ?_⟩
  obtain ⟨eiso⟩ : Nonempty (R.objOf (R.pointOf c) ≅ c) :=
    R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
  have hsnd : Pseudofunctor.ofPresheaf.objEquiv (op L) (R.objOf (R.pointOf c)).snd = q := by
    rw [Pseudofunctor.ofPresheaf.eq_of_hom eiso.hom.snd]
    change Pseudofunctor.ofPresheaf.objEquiv (op L) uL = q
    have huL : Pseudofunctor.ofPresheaf.objEquiv (op L) uL =
        (yoneda.obj T).map q.op (𝟙 T) :=
      Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T) q.op.toLoc
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    rw [huL]
    simp
  obtain ⟨pL⟩ : Nonempty L := inferInstanceAs (Nonempty (PrimeSpectrum ((Rc.X a).residueField y0)))
  have hqx : q pL = x := by
    have hl : l pL = y0 := Scheme.fromSpecResidueField_apply y0 pL
    calc q pL = Rc.f a (l pL) := by simp [q]
      _ = Rc.f a y0 := by rw [hl]
      _ = x := hy0
  have hself : schemePoint L pL =
      Points.mk ⟨L, IsSpecOfField.ofSpec _ (Field.toIsField _), 𝟙 L⟩ := by
    rw [schemePoint_eq]
    apply Points.sound
    exact ⟨Spec (L.residueField pL), IsSpecOfField.ofSpec _ (Field.toIsField _),
      𝟙 _, L.fromSpecResidueField pL, by simp⟩
  have hmap := schemePoint_map q pL
  rw [hqx, hself] at hmap
  rw [Points.map_mk, SpaceRep.toBase_app, hsnd]
  simpa using hmap

end HodgeAtoms.IntrinsicConeDescent
