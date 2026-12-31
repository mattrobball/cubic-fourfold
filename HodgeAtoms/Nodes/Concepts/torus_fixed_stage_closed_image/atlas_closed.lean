module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Scheme.Valuative.Specialization
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.stage_points
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import StacksFrontier.AlgebraicGeometry.Properties.NoetherianImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusFibre
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {F : SchPseudofunctor.{u}} {G : StackInGroupoids.{u}}
  {f : F.StrongTrans G.toSchPseudofunctor}

/-- The represented image over a locally Noetherian test is closed if lifts of the
generic object extend over valuation rings. -/
theorem SpaceRep.isClosed_range_of_valuation
    {U : Scheme.{u}} [IsLocallyNoetherian U] {x : StackInGroupoids.Hom (schemeStack U) G}
    (P : SpaceRep f x) {W : Scheme.{u}} {k : W ⟶ U} [IsImmersion k]
    {fst : yoneda.obj W ⟶ P.space}
    (hpb : IsPullback fst (yoneda.map k) P.toBase (yoneda.map (𝟙 U)))
    (extend : ∀ (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A]
        (a : Spec (.of A) ⟶ U),
      let j := Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
      (∃ z, Nonempty ((f.app ⟨op (Spec (.of (FractionRing A)))⟩).toFunctor.obj z ≅
        (x.app ⟨op (Spec (.of (FractionRing A)))⟩).toFunctor.obj ⟨⟨j ≫ a⟩⟩)) →
      ∃ z, Nonempty ((f.app ⟨op (Spec (.of A))⟩).toFunctor.obj z ≅
        (x.app ⟨op (Spec (.of A))⟩).toFunctor.obj ⟨⟨a⟩⟩)) :
    IsClosed (Set.range k) := by
  apply (Stacks.AlgebraicGeometry.isClosed_range_iff_stableUnderSpecialization k).2
  intro u v huv hu
  obtain ⟨A, _, _, _, a, _, ha, hv, _⟩ :=
    Stacks.AlgebraicGeometry.exists_valuation_ring_of_specializes U huv
      (U.residueField u) (𝟙 _)
  let j := Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
  have : Flat j :=
    Stacks.AlgebraicGeometry.flat_Spec_map_algebraMap_of_isFractionRing A (FractionRing A)
  have hj : j default = genericPoint (Spec (.of A)) :=
    (congrArg j (Subsingleton.elim _ _)).trans j.genericPoint_eq_of_flat
  have hmem : (j ≫ a) default ∈ Set.range k := by
    rw [Scheme.Hom.comp_apply, hj, ha]
    exact hu
  have hgen := (P.mem_range_iff_lift hpb (j ≫ a)).mp hmem
  rw [Category.comp_id] at hgen
  have hext := extend A a hgen
  have hl := P.exists_lift_iff hpb a
  rw [Category.comp_id] at hl
  obtain ⟨l, hl⟩ := hl.mpr hext
  exact ⟨l (IsLocalRing.closedPoint A), (congrArg (fun m : Spec (.of A) ⟶ U => m (IsLocalRing.closedPoint A)) hl).trans hv⟩

/-- Closedness of the represented image on a smooth atlas descends to all represented
scheme tests, with no finiteness condition on the test scheme. -/
theorem SpaceRep.isClosed_range_of_atlas
    (B : SmoothAtlas G.toSchPseudofunctor) (R : SpaceRep f B.map)
    {Z : Scheme.{u}} {i : Z ⟶ B.U} [IsImmersion i] {r : yoneda.obj Z ⟶ R.space}
    (hp : IsPullback r (yoneda.map i) R.toBase (yoneda.map (𝟙 B.U)))
    (hc : IsClosed (Set.range i))
    {U : Scheme.{u}} {x : StackInGroupoids.Hom (schemeStack U) G}
    (P : SpaceRep f x) {V W : Scheme.{u}} {g : V ⟶ U} {k : W ⟶ V} [IsImmersion k]
    {fst : yoneda.obj W ⟶ P.space}
    (hpb : IsPullback fst (yoneda.map k) P.toBase (yoneda.map g)) :
    IsClosed (Set.range k) := by
  let t : StackInGroupoids.Hom (schemeStack V) G := (schemeStackMap g).vcomp x
  obtain ⟨D, π, hs, hj⟩ := B.atlasPullback_smooth_surj_etale_presentation G t
  let p : π.U ⟶ V := yoneda.preimage (π.a ≫ D.toBase)
  let q : π.U ⟶ B.U := yoneda.preimage (π.a ≫ D.toSource)
  have : Smooth p := hs
  have hquot := p.isOpenMap.isQuotientMap p.continuous hj.surj
  apply ((Topology.isQuotientMap_iff_isClosed.mp hquot).2 _).mpr
  suffices heq : p ⁻¹' Set.range k = q ⁻¹' Set.range i by
    rw [heq]
    exact hc.preimage q.continuous
  ext w
  let L := π.U.residueField w
  let h : Spec L ⟶ π.U := π.U.fromSpecResidueField w
  have hw : h default = w := Scheme.fromSpecResidueField_apply _ _
  have h₁ := P.mem_range_iff_lift (K := L) hpb (h ≫ p)
  have h₂ := R.mem_range_iff_lift (K := L) hp (h ≫ q)
  have hpw : (h ≫ p) (default : Spec (.of L)) = p w := congrArg p hw
  have hqw : (h ≫ q) (default : Spec (.of L)) = q w := congrArg q hw
  rw [hpw] at h₁
  rw [hqw, Category.comp_id] at h₂
  change p w ∈ Set.range k ↔ q w ∈ Set.range i
  rw [h₁, h₂]
  let b := op (Spec L)
  let y := π.a.app b h
  have hy : D.toBase.app b y = h ≫ p := by
    exact congrArg (fun α : yoneda.obj π.U ⟶ yoneda.obj V => α.app b h)
      (yoneda.map_preimage (π.a ≫ D.toBase)).symm
  have hz : D.toSource.app b y = h ≫ q := by
    exact congrArg (fun α : yoneda.obj π.U ⟶ yoneda.obj B.U => α.app b h)
      (yoneda.map_preimage (π.a ≫ D.toSource)).symm
  let c := D.objOf y
  have hfst : c.fst = ⟨⟨h ≫ q⟩⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B.U) b).injective
      ((D.toSource_app b y).symm.trans hz)
  have hsnd : c.snd = ⟨⟨h ≫ p⟩⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).injective
      ((D.toBase_app b y).symm.trans hy)
  have e : (B.map.app ⟨b⟩).toFunctor.obj ⟨⟨h ≫ q⟩⟩ ≅
      (x.app ⟨b⟩).toFunctor.obj ⟨⟨(h ≫ p) ≫ g⟩⟩ :=
    (B.map.app ⟨b⟩).toFunctor.mapIso (eqToIso hfst.symm) ≪≫ c.iso ≪≫
      (t.app ⟨b⟩).toFunctor.mapIso (eqToIso hsnd) ≪≫
      (x.app ⟨b⟩).toFunctor.mapIso (eqToIso (schemeStackMap_app_obj_point g (b := b) (h ≫ p)))
  constructor
  · rintro ⟨z, ⟨a⟩⟩
    exact ⟨z, ⟨a ≪≫ e.symm⟩⟩
  · rintro ⟨z, ⟨a⟩⟩
    exact ⟨z, ⟨a ≪≫ e⟩⟩

end HodgeAtoms.Stack
