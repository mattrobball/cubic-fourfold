module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Spec
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.lift_geometric_point_of_nonempty_fiber
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given a jointly surjective representable smooth family on the base, the composites of smooth
atlases of its 2-fibre products with the first projections are representable and smooth and cover
the geometric points of the total stack. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_fiber_atlases_cover"]
theorem localFiberAtlases_giveSmoothCover
    {X E' : SchPseudofunctor.{u}} (hE : IsGroupoidValued E') {I : Type u}
    (V : I → Scheme.{u})
    (v : ∀ i, (schemeStack (V i)).toSchPseudofunctor.StrongTrans X)
    (hv_smooth : ∀ i, IsRepresentableWith (HoldsViaSome @Smooth) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (π' : E'.StrongTrans X)
    (A : ∀ i, SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i))) :
    (∀ i, IsRepresentableWith (HoldsViaSome @Smooth)
      (Pseudofunctor.StrongTrans.vcomp (A i).map
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π' (v i)))) ∧
    (∀ (K : Type u) [Field K] [IsAlgClosed K]
      (x : E'.obj ⟨op (Spec (CommRingCat.of K))⟩),
      ∃ (i : I) (a : Spec (CommRingCat.of K) ⟶ (A i).U),
        Nonempty (((Pseudofunctor.StrongTrans.vcomp (A i).map
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π' (v i))).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ (A i).U)) from ⟨⟨a⟩⟩) ≅ x)) := by
  have hproj (i : I) : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π' (v i)) :=
    twoFibreProductFst_isRepresentableWith_of_groupoidValued hE (hv_smooth i)
  refine ⟨fun i => compositionRepresentableSmooth _ _ (A i).isSmooth (hproj i), ?_⟩
  intro K _ _ x
  let S := Spec (.of K)
  let e := Pseudofunctor.yonedaEquiv.{u + 1} X S
  let y := (π'.app ⟨op S⟩).toFunctor.obj x
  let t : (schemeStack S).toSchPseudofunctor.StrongTrans X := e.inverse.obj y
  obtain ⟨i, R, z, -⟩ := hv_joint S t (IsLocalRing.closedPoint K)
  obtain ⟨Q, hQ⟩ := ((isRepresentableWith_iff _).mp (hv_smooth i)).2.2 S t
  obtain ⟨p, hp⟩ := (holdsViaSome_iff_exists _).mp hQ
  have hft : LocallyOfFiniteType (yoneda.preimage (p.a ≫ Q.toBase)) := by infer_instance
  obtain ⟨a, ⟨ha⟩⟩ := lift_geometricPoint_of_nonempty_fiber (v i) (K := K) t R z Q p hft
  let c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i)).obj ⟨op S⟩ :=
    show Limits.CategoricalPullback (π'.app ⟨op S⟩).toFunctor ((v i).app ⟨op S⟩).toFunctor from
      ⟨x, a, (ha ≪≫ e.counitIso.app y).symm⟩
  obtain ⟨b, ⟨hb⟩⟩ := (A i).lift_geometricPoint K c
  exact ⟨i, b, ⟨((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π' (v i)).app
    ⟨op S⟩).toFunctor.mapIso hb⟩⟩

end HodgeAtoms.Stack
