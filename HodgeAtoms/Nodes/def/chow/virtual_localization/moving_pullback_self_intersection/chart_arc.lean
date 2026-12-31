module

public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.rees_arc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chart_parameter
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.family_lift

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Lift a point of the centre chart to the closure by the integral Rees family. -/
theorem StackDeformationSpace.lift_chart_arc {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (I : ClosedSubstack Z.X) (L : ClosedSubstack D.total.X)
    (ho : L.inverseImage (D.zero.openComplement D.total).2.left =
      I.inverseImage D.openProjection.left)
    {T U : Scheme.{u}} [IsAffine T] (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    (b : T ⟶ B) (t : StackInGroupoids.Hom (schemeStack T) Z.X)
    (j : StackInGroupoids.Hom (schemeStack U) W.X)
    (hj : IsTwoCartesian j (schemeStackMap i) w.left t)
    (a : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D.total.X)
    (ha : IsTwoCartesian a (schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        (𝔸(PUnit.{u + 1}; T) ↘ T))) D.projection.left t)
    (hp : a.vcomp D.parameter = schemeStackMap
      ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫ AffineSpace.map PUnit.{u + 1} b))
    {k : Type u} [Field k] (y : Spec (CommRingCat.of k) ⟶ U)
    (hy : I.objects.prop ⟨op (Spec (CommRingCat.of k))⟩
      ((w.left.app _).toFunctor.obj ((j.app _).toFunctor.obj (schemePt y)))) :
    ∃ z : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of k))⟩,
      (L.inverseImage (D.zero.inclusionOver D.total).left).objects.prop _ z ∧
      Nonempty ((D.zeroProjection.left.app _).toFunctor.obj z ≅
        (j.app _).toFunctor.obj (schemePt y)) := by
  let S := Spec (CommRingCat.of k)
  let d := Scheme.IdealSheafData.deformationSpace i.ker
  obtain ⟨P, hP, p, r, g, hr, hg, hn, hz⟩ := exists_rees_arc i y
  let x := (a.app ⟨op P⟩).toFunctor.obj (schemePt g)
  let u := (j.app ⟨op S⟩).toFunctor.obj (schemePt y)
  let v := (w.left.app ⟨op S⟩).toFunctor.obj u
  obtain ⟨e⟩ := ha.twoCell
  obtain ⟨e'⟩ := hj.twoCell
  have hv : Nonempty (v ≅ (t.app ⟨op S⟩).toFunctor.obj (schemePt (y ≫ i))) := by
    rw [← schemeStackMap_obj_schemePt i (op S) y]
    exact ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e' ⟨op S⟩)).app (schemePt y)⟩
  have hx : Nonempty ((D.projection.left.app ⟨op P⟩).toFunctor.obj x ≅
      (Z.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj v) := by
    refine ⟨?_ ≪≫ ((Z.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.mapIso hv.some).symm⟩
    refine Iso.trans ?_ ((Cat.Hom.toNatIso (t.naturality p.op.toLoc)).app (schemePt (y ≫ i)))
    change _ ≅ (t.app ⟨op P⟩).toFunctor.obj
      (((schemeStack T).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj (schemePt (y ≫ i)))
    rw [schemePt_map]
    erw [← hg, ← schemeStackMap_obj_schemePt _ (op P) g]
    exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op P⟩)).app (schemePt g)
  have hm : I.objects.prop ⟨op P⟩ ((D.projection.left.app ⟨op P⟩).toFunctor.obj x) := by
    have := I.isClosedUnderMapObj
    have := I.isClosedUnderIsomorphisms
    exact (I.objects.prop _).prop_of_iso hx.some.symm (I.objects.map_obj hy p.op.toLoc)
  refine D.fibre_lift_of_integral_family I L ho x hm
    (mt (D.mem_zero_chart_iff b d.hom a hp g).mp hn) r u ?_ ?_
  · have := D.zero.isClosedUnderIsomorphisms
    refine (D.zero.objects.prop _).prop_of_iso
      ((Cat.Hom.toNatIso (a.naturality r.op.toLoc)).app (schemePt g)) ?_
    change D.zero.objects.prop _ ((a.app _).toFunctor.obj
      (((schemeStack d.left).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (schemePt g)))
    rw [schemePt_map]
    exact (D.mem_zero_chart_iff b d.hom a hp (r ≫ g)).mpr (by rw [Category.assoc]; exact hz)
  · have hid : Nonempty ((Z.X.toSchPseudofunctor.map (r ≫ p).op.toLoc).toFunctor.obj v ≅ v) := by
      rw [hr]
      exact ⟨(Cat.Hom.toNatIso (Z.X.toSchPseudofunctor.mapId ⟨op S⟩)).app v⟩
    exact ⟨(Cat.Hom.toNatIso (D.projection.left.naturality r.op.toLoc)).app x ≪≫
      (Z.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso hx.some ≪≫
      ((Cat.Hom.toNatIso (Z.X.toSchPseudofunctor.mapComp p.op.toLoc r.op.toLoc)).app v).symm ≪≫
      hid.some⟩

end HodgeAtoms.Stack
