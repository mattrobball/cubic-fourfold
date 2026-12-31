module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.global_projection
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.cover_projection
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamiliesAnyGenus

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

set_option maxRecDepth 10000 in
/-- Component of the descent isomorphism for arbitrary-genus marked curve families
(`markedCurveFamiliesAnyGenus`). The underlying morphism of algebraic spaces is the unique
map to the fibre product of total algebraic spaces determined by the cartesian square
given by `a i` and the structure morphism. -/
private noncomputable def markedCurveDescent_component (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (D : (P.fullsubcategory).DescentData f)
    (G : (P.fullsubcategory).obj (.mk (op T)))
    (a : ∀ i, (D.obj i).obj.of.space.left.obj ⟶ G.obj.of.space.left.obj)
    (ha : ∀ i, IsPullback (a i) (D.obj i).obj.of.space.hom.hom
      G.obj.of.space.hom.hom (yoneda.map (f i)))
    (ha_marking : ∀ i j, ((D.obj i).obj.of.marking j).hom ≫ a i =
      yoneda.map (f i) ≫ (G.obj.of.marking j).hom)
    (i : ι) : D.obj i ≅ (((P.fullsubcategory).toDescentData f).obj G).obj i := by
  let Fi : MarkedCurveFamily (U i) n := (D.obj i).obj.of
  let Gi : MarkedCurveFamily (U i) n := G.obj.of.pullback (f i)
  let yfi := (AlgSpace.ofScheme.map (f i)).hom
  have hmap : yfi = yoneda.map (f i) := AlgSpace.ofScheme_map_hom _
  have ha' : IsPullback (a i) (D.obj i).obj.of.space.hom.hom
      G.obj.of.space.hom.hom yfi := by
    rw [hmap]
    exact ha i
  have hmark : ∀ j, (Fi.marking j).hom ≫ ha'.isoPullback.hom = (Gi.marking j).hom := by
    intro j
    apply pullback.hom_ext
    · rw [Category.assoc, ha'.isoPullback_hom_fst]
      dsimp [Gi, MarkedCurveFamily.pullback]
      rw [pullback.lift_fst, AlgSpace.ofScheme_map_hom]
      exact ha_marking i j
    · rw [Category.assoc, ha'.isoPullback_hom_snd]
      dsimp [Gi, MarkedCurveFamily.pullback]
      rw [pullback.lift_snd]
      simpa only [Fi, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.FullSubcategory.id_hom] using
        congrArg (fun z => z.hom) (Fi.marking_comp_hom j)
  have hmarkInv : ∀ j, (Gi.marking j).hom ≫ ha'.isoPullback.inv = (Fi.marking j).hom := by
    intro j
    have hh := congrArg (fun z => z ≫ ha'.isoPullback.inv) (hmark j)
    calc
      (Gi.marking j).hom ≫ ha'.isoPullback.inv =
          ((Fi.marking j).hom ≫ ha'.isoPullback.hom) ≫ ha'.isoPullback.inv := hh.symm
      _ = (Fi.marking j).hom ≫ (ha'.isoPullback.hom ≫ ha'.isoPullback.inv) :=
        Category.assoc _ _ _
      _ = (Fi.marking j).hom := by rw [Iso.hom_inv_id, Category.comp_id]
  have hbase : ha'.isoPullback.hom ≫ Gi.space.hom.hom = Fi.space.hom.hom := by
    change ha'.isoPullback.hom ≫ pullback.snd G.obj.of.space.hom.hom yfi =
      Fi.space.hom.hom
    exact ha'.isoPullback_hom_snd
  have hbaseInv : ha'.isoPullback.inv ≫ Fi.space.hom.hom = Gi.space.hom.hom := by
    change ha'.isoPullback.inv ≫ Fi.space.hom.hom =
      pullback.snd G.obj.of.space.hom.hom yfi
    exact ha'.isoPullback_inv_snd
  let e : Fi ≅ Gi :=
    { hom := MarkedCurveFamily.homMk ha'.isoPullback.hom hbase hmark
      inv := MarkedCurveFamily.homMk ha'.isoPullback.inv hbaseInv hmarkInv
      hom_inv_id := by
        apply MarkedCurveFamily.hom_ext
        exact ha'.isoPullback.hom_inv_id
      inv_hom_id := by
        apply MarkedCurveFamily.hom_ext
        exact ha'.isoPullback.inv_hom_id }
  let ce : (Core.mk Fi) ≅ (Core.mk Gi) :=
    { hom := CoreHom.mk e
      inv := CoreHom.mk e.symm
      hom_inv_id := by apply CoreHom.ext; simp
      inv_hom_id := by apply CoreHom.ext; simp }
  exact ObjectProperty.isoMk _ ce

private theorem markedCurveDescent_component_fst (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (D : (P.fullsubcategory).DescentData f)
    (G : (P.fullsubcategory).obj (.mk (op T)))
    (a : ∀ i, (D.obj i).obj.of.space.left.obj ⟶ G.obj.of.space.left.obj)
    (ha : ∀ i, IsPullback (a i) (D.obj i).obj.of.space.hom.hom
      G.obj.of.space.hom.hom (yoneda.map (f i)))
    (ha_marking : ∀ i j, ((D.obj i).obj.of.marking j).hom ≫ a i =
      yoneda.map (f i) ≫ (G.obj.of.marking j).hom)
    (i : ι) :
    ((markedCurveDescent_component n f D G a ha ha_marking i).hom.hom).iso.hom.1.left.hom ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map (f i)) = a i := by
  let yfi := (AlgSpace.ofScheme.map (f i)).hom
  have hmap : yfi = yoneda.map (f i) := AlgSpace.ofScheme_map_hom _
  have ha' : IsPullback (a i) (D.obj i).obj.of.space.hom.hom
      G.obj.of.space.hom.hom yfi := by
    rw [hmap]
    exact ha i
  change ha'.isoPullback.hom ≫ pullback.fst G.obj.of.space.hom.hom yfi = a i
  exact ha'.isoPullback_hom_fst

private theorem markedCurveDescent_isoMk (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (D E : (P.fullsubcategory).DescentData f)
    (components : ∀ i, D.obj i ≅ E.obj i)
    (comm : ∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i)
      (h : V ⟶ U k) (hg : g ≫ f i = q) (hh : h ≫ f k = q),
      (P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom ≫
        E.hom q g h hg hh = D.hom q g h hg hh ≫
          (P.fullsubcategory.map h.op.toLoc).toFunctor.map (components k).hom) :
    Nonempty (E ≅ D) :=
  ⟨(Pseudofunctor.DescentData.isoMk components comm).symm⟩

/-- For any pullback-stable full sub-pseudofunctor of marked curve families, compatible pullback
comparisons preserving the markings give an isomorphism of descent data. -/
@[blueprint "marked_curve_descent_iso_of_pullbacks"]
theorem markedCurveDescent_isoOfPullbacks (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (D : (P.fullsubcategory).DescentData f)
    (G : (P.fullsubcategory).obj (.mk (op T)))
    (a : ∀ i, (D.obj i).obj.of.space.left.obj ⟶ G.obj.of.space.left.obj)
    (ha : ∀ i, IsPullback (a i) (D.obj i).obj.of.space.hom.hom
      G.obj.of.space.hom.hom (yoneda.map (f i)))
    (ha_marking : ∀ i j, ((D.obj i).obj.of.marking j).hom ≫ a i =
      yoneda.map (f i) ≫ (G.obj.of.marking j).hom)
    (hcompat : ∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
        (hg : g ≫ f i = q) (hh : h ≫ f k = q),
        (D.hom q g h hg hh).hom.iso.hom.1.left.hom ≫
            pullback.fst (D.obj k).obj.of.space.hom.hom (yoneda.map h) ≫ a k =
          pullback.fst (D.obj i).obj.of.space.hom.hom (yoneda.map g) ≫ a i) :
    Nonempty (((P.fullsubcategory).toDescentData f).obj G ≅ D) := by
  let E := ((P.fullsubcategory).toDescentData f).obj G
  let components : ∀ i, D.obj i ≅ E.obj i := fun i =>
    markedCurveDescent_component n f D G a ha ha_marking i
  have hcomm : ∀ (V : Scheme) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i)
      (h : V ⟶ U k) (hg : g ≫ f i = q) (hh : h ≫ f k = q),
      (P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom ≫
          E.hom q g h hg hh =
        D.hom q g h hg hh ≫
          (P.fullsubcategory.map h.op.toLoc).toFunctor.map (components k).hom := by
    intro V q i k g h hg hh
    subst q
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply MarkedCurveFamily.hom_ext
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · exact markedCurveDescentIsoGlobalProjection n f D G V (g ≫ f i) i k g h rfl hh a
          hcompat components (fun j => markedCurveDescent_component_fst n f D G a ha ha_marking j)
      · let lhs :=
          (((P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom ≫
              E.hom (g ≫ f i) g h rfl hh).hom.iso.hom.1.left.hom)
        let rhs :=
          ((D.hom (g ≫ f i) g h rfl hh ≫
              (P.fullsubcategory.map h.op.toLoc).toFunctor.map (components k).hom).hom.iso.hom.1.left.hom)
        change lhs ≫ pullback.fst
                (E.obj k).obj.of.space.hom.hom
                (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom ≫
              (E.obj k).obj.of.space.hom.hom =
            rhs ≫ pullback.fst
                (E.obj k).obj.of.space.hom.hom
                (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom ≫
              (E.obj k).obj.of.space.hom.hom
        have hcover : lhs ≫ pullback.snd
                (E.obj k).obj.of.space.hom.hom
                (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom =
            rhs ≫ pullback.snd
                (E.obj k).obj.of.space.hom.hom
                (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom := by
          simpa only [lhs, rhs] using
            markedCurveDescentIsoCoverProjection n f D E V (g ≫ f i) i k g h rfl hh
              components
        calc
          lhs ≫ pullback.fst
                (E.obj k).obj.of.space.hom.hom
                (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom ≫
              (E.obj k).obj.of.space.hom.hom =
            lhs ≫ pullback.snd
                (E.obj k).obj.of.space.hom.hom
                (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom ≫
              (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom := by
                exact congrArg (fun z => lhs ≫ z) pullback.condition
          _ = rhs ≫ pullback.snd
                (E.obj k).obj.of.space.hom.hom
                (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom ≫
              (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom := by
                calc
                  lhs ≫ pullback.snd
                        (E.obj k).obj.of.space.hom.hom
                        (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom ≫
                      (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom =
                    (lhs ≫ pullback.snd
                        (E.obj k).obj.of.space.hom.hom
                        (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom) ≫
                      (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom :=
                        (Category.assoc _ _ _).symm
                  _ = (rhs ≫ pullback.snd
                        (E.obj k).obj.of.space.hom.hom
                        (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom) ≫
                      (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom :=
                        congrArg (fun z => z ≫ (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom)
                          hcover
                  _ = rhs ≫ pullback.snd
                        (E.obj k).obj.of.space.hom.hom
                        (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom ≫
                      (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom := Category.assoc _ _ _
          _ = rhs ≫ pullback.fst
                (E.obj k).obj.of.space.hom.hom
                (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom ≫
              (E.obj k).obj.of.space.hom.hom := by
                exact (congrArg (fun z => rhs ≫ z) pullback.condition).symm

    · exact markedCurveDescentIsoCoverProjection n f D E V (g ≫ f i) i k g h rfl hh components
  exact markedCurveDescent_isoMk n f D E components hcomm
end HodgeAtoms.Stack
