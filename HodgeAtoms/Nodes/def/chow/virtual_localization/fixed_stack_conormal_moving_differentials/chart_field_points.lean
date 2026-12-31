module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.PullbackCarrier

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false

/-- The value of a map from a scheme to a stack at a point of the scheme. -/
local notation "pt(" p "; " V ", " v ")" =>
  (Pseudofunctor.StrongTrans.app p ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk v))

/-- Let `c` be a Cartesian chart of a closed immersion `i : F ⟶ X` and let `x` be a map from a scheme
`T` to the target chart whose image lies in the image of the source chart. Then every point of `T`
is the image of a field-valued point over which the point of `X` given by `x` comes from `F`. -/
theorem exists_field_points_of_range_subset {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    {T : Scheme.{u}} (x : T ⟶ c.target.U) (hx : Set.range x ⊆ Set.range c.schemeMap) (a : T) :
    ∃ (K : Type u) (_ : Field K) (w : Spec (CommRingCat.of K) ⟶ T)
      (y : F.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      a ∈ Set.range w ∧ Nonempty ((i.app ⟨op _⟩).toFunctor.obj y ≅
        (X.toSchPseudofunctor.map ⟨w.op⟩).toFunctor.obj pt(c.target.toX; T, x)) := by
  obtain ⟨s, hs⟩ := hx ⟨a, rfl⟩
  obtain ⟨q, hq1, hq2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
    (f := x) (g := c.schemeMap) a s hs.symm
  set S : Scheme.{u} := Spec (CommRingCat.of
    ↥((Limits.pullback x c.schemeMap).residueField q)) with hS
  set w : S ⟶ T := (Limits.pullback x c.schemeMap).fromSpecResidueField q ≫
    Limits.pullback.fst x c.schemeMap with hw_def
  set v : S ⟶ c.source.U := (Limits.pullback x c.schemeMap).fromSpecResidueField q ≫
    Limits.pullback.snd x c.schemeMap with hv_def
  have hv : v ≫ c.schemeMap = w ≫ x := by
    rw [hv_def, hw_def, Category.assoc, Category.assoc, ← Limits.pullback.condition]
  have ha : a ∈ Set.range w := by
    obtain ⟨t0⟩ : Nonempty ↥(Spec ((Limits.pullback x c.schemeMap).residueField q)) :=
      inferInstance
    refine ⟨t0, ?_⟩
    rw [hw_def]
    exact (congrArg (Limits.pullback.fst x c.schemeMap)
      (AlgebraicGeometry.Scheme.fromSpecResidueField_apply q t0)).trans hq1
  have step4 : Nonempty ((i.app ⟨op S⟩).toFunctor.obj pt(c.source.toX; S, v) ≅
      pt(c.target.toX; S, v ≫ c.schemeMap)) := by
    set b := c.source.chart.inv.hom.app (op S) v
    have hval := congrArg (fun k : yoneda.obj c.source.U ⟶ yoneda.obj c.target.U =>
      k.app (op S) v) (relativeChartMap_yonedaMap i hF hX c.source c.target c.square)
    have h1 : c.target.chart.inv.hom.app (op S)
        (c.target.chart.hom.hom.app (op S) (c.square.1.hom.app (op S) b)) =
        c.square.1.hom.app (op S) b :=
      congrArg (fun k : c.target.object.V ⟶ c.target.object.V =>
        k.hom.app (op S) (c.square.1.hom.app (op S) b)) c.target.chart.hom_inv_id
    have hφb : c.square.1.hom.app (op S) b =
        c.target.chart.inv.hom.app (op S) (v ≫ c.schemeMap) :=
      h1.symm.trans (congrArg (c.target.chart.inv.hom.app (op S)) hval.symm)
    have hsq := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c.square.2 ⟨op S⟩)).app
      (ULift.up (Discrete.mk b))
    exact ⟨hsq.symm ≪≫ eqToIso (congrArg
      (fun z => pt(c.target.object.v; S, z)) hφb)⟩
  have step5 : Nonempty (pt(c.target.toX; S, w ≫ x) ≅
      (X.toSchPseudofunctor.map ⟨w.op⟩).toFunctor.obj pt(c.target.toX; T, x)) :=
    ⟨(Cat.Hom.toNatIso (c.target.toX.naturality w.op.toLoc)).app
      (ULift.up (Discrete.mk x))⟩
  obtain ⟨e4⟩ := step4
  obtain ⟨e5⟩ := step5
  rw [hv] at e4
  exact ⟨↥((Limits.pullback x c.schemeMap).residueField q), inferInstance, w,
    pt(c.source.toX; S, v), ha, ⟨e4 ≪≫ e5⟩⟩

end HodgeAtoms
