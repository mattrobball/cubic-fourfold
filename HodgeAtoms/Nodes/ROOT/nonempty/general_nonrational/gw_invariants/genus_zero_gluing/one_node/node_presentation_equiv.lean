module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_represent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q


/-- Transporting a point in a fibre and then passing to the stable-map curve
agrees with the scheme map induced by the arrow of stable maps. -/
theorem nodePresentationVertical {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    (S : Scheme.{0}) (x : pull(T.p,T.q).toSchPseudofunctor.obj ⟨op S⟩)
    {y : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op S⟩}
    (g : fib[π(T.p,T.q),⟨op S⟩].obj x ⟶ y) :
    ((μ.point T.p S x).hom ≫ (μ.total ⟨S,fib[π(T.p,T.q),⟨op S⟩].obj x⟩).hom) ≫
        yoneda.map ((stableMapCurve Y n β).map ((CoGrothendieck.ι (stableMapDMRealization Y n β).X.toSchPseudofunctor S).map g)) =
      (μ.point T.p S x ≫ μ.familyMap (fib[T.p,⟨op S⟩].map g)).hom ≫ (μ.total ⟨S,y⟩).hom := by
  have h := μ.total_map ((CoGrothendieck.ι (stableMapDMRealization Y n β).X.toSchPseudofunctor S).map g)
  rw [coGrothendieck_map_ι_map, markedCurveTotalMap_ι] at h
  rw [Category.assoc]
  exact (congrArg ((μ.point T.p S x).hom ≫ ·) h.symm).trans (Category.assoc _ _ _).symm

/-- The comparison constructed using the total-space points is an equivalence
of groupoids over each test scheme. -/
theorem nodePresentationEquiv {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (U : StableMapMarkedCotangentPresentation Y n β hM)
    (A : SectionStack (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
      (U := U.U.toSchPseudofunctor) U.π)
    (l : StackInGroupoids.Hom U.U pull(T.p,T.q))
      (o : Cell(U.U,(stableMapDMRealization Y n β).X; U.π,l.vcomp π(T.p,T.q)))
    (hv : ∀ (S : Scheme.{0}) (w : U.U.toSchPseudofunctor.obj ⟨op S⟩),
        (μ.point T.p S (fib[l,⟨op S⟩].obj w) ≫
          μ.familyMap (fib[T.p,⟨op S⟩].map ((o.inv.as.app ⟨op S⟩).toNatTrans.app w))).hom ≫
          (μ.total ((CoGrothendieck.map U.π).obj ⟨S,w⟩)).hom = yoneda.map (A.point ⟨S,w⟩).1) (S : Scheme.{0}) :
    (fib[l,⟨op S⟩]).IsEquivalence := by
  let t := LocallyDiscrete.mk (op S)
  let P := π(T.p,T.q)
  let K := CoGrothendieck.ι (stableMapDMRealization Y n β).X.toSchPseudofunctor S ⋙ stableMapCurve Y n β
  let e : fib[l,t] ⋙ fib[P,t] ≅ fib[U.π,t] := NatIso.ofComponents
    (fun x => ⟨(o.inv.as.app t).toNatTrans.app x, (o.hom.as.app t).toNatTrans.app x,
      congrArg (fun f => (f.as.app t).toNatTrans.app x) o.inv_hom_id,
      congrArg (fun f => (f.as.app t).toNatTrans.app x) o.hom_inv_id⟩)
    (fun f => (o.inv.as.app t).toNatTrans.naturality f)
  let b (x : pull(T.p,T.q).toSchPseudofunctor.obj ⟨op S⟩) :=
    (μ.point T.p S x).hom ≫ (μ.total ⟨S,fib[P,t].obj x⟩).hom
  have := pull(T.p,T.q).isGroupoid
  refine nodePointEquivalence fib[l,t] fib[U.π,t] fib[P,t] e (K ⋙ yoneda) (yoneda.obj S)
    (fun x => yoneda.map (A.point ⟨S,x⟩).1) b ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y g hg
    apply A.exists_vertical g
    apply yoneda.map_injective
    rw [yoneda.map_comp]
    exact hg
  · intro x y g hg
    apply nodePointLift μ.toCurveStackModel T.p S x y g
    apply InducedCategory.hom_ext
    apply (cancel_mono (μ.total ⟨S,fib[P,t].obj y⟩).hom).mp
    exact (nodePresentationVertical μ S x g).symm.trans hg
  · intro x y f
    exact (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map (A.point_vertical f))
  · intro x y f
    exact (nodePresentationVertical μ S x (fib[P,t].map f)).trans
      (congrArg (fun z => z.hom ≫ (μ.total ⟨S,fib[P,t].obj y⟩).hom)
        (nodePointVertical μ.toCurveStackModel T.p S f))
  · intro x
    exact (nodePresentationVertical μ S (fib[l,t].obj x) ((o.inv.as.app t).toNatTrans.app x)).trans (hv S x)
  · intro y
    let m := fib[P,t].obj y
    have h : yoneda.preimage (b y) ≫ stableMapCurveBase (CoGrothendieck.mk S m) = 𝟙 _ := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_id]
      unfold b
      erw [Category.assoc, μ.total_base]
      have hb := congrArg InducedCategory.Hom.hom ((nodeFamilyPoint μ.toCurveStackModel T.p).1 S y)
      exact hb
    obtain ⟨x,g,hg⟩ := A.exists_point S m ⟨_,h⟩
    refine ⟨x,g.hom,?_⟩
    have h' := sectionPresheaf_map_comp (stableMapCurve Y n β) stableMapCurveBase
      stableMapCurve_isPullback ((CoGrothendieck.ι (stableMapDMRealization Y n β).X.toSchPseudofunctor S).map g.hom) (A.point ⟨S,x⟩)
    erw [hg, CoGrothendieck.ι_map_base, Category.id_comp] at h'
    have hh := congrArg yoneda.map h'
    erw [yoneda.map_comp] at hh
    erw [yoneda.map_preimage] at hh
    exact hh

end HodgeAtoms.Stack
