module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_presentation_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q

private theorem bigJFixed_section_points {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel) :
    let P := π(T.p,T.q)
    let K := stableMapCurve Y n β
    let b (S : Scheme.{0}) (y : pull(T.p,T.q).toSchPseudofunctor.obj ⟨op S⟩) :=
      (μ.point T.p S y).hom ≫ (μ.total ⟨S,fib[P,⟨op S⟩].obj y⟩).hom
    (∀ S y, b S y ≫ yoneda.map (stableMapCurveBase ⟨S,fib[P,⟨op S⟩].obj y⟩) = 𝟙 _) ∧
    (∀ S y y' (g : fib[P,⟨op S⟩].obj y ⟶ fib[P,⟨op S⟩].obj y'),
      b S y ≫ yoneda.map (K.map ((CoGrothendieck.ι _ S).map g)) = b S y' →
      ∃! f : y ⟶ y', fib[P,⟨op S⟩].map f = g) ∧
    (∀ S {y y'} (f : y ⟶ y'),
      b S y ≫ yoneda.map (K.map ((CoGrothendieck.ι _ S).map (fib[P,⟨op S⟩].map f))) = b S y') := by
  intro P K b
  refine ⟨?_,?_,?_⟩
  · intro S y
    unfold b
    erw [Category.assoc, μ.total_base]
    have hb := congrArg InducedCategory.Hom.hom ((nodeFamilyPoint μ.toCurveStackModel T.p).1 S y)
    exact hb
  · intro S x y g hg
    let t := LocallyDiscrete.mk (op S)
    apply nodePointLift μ.toCurveStackModel T.p S x y g
    apply InducedCategory.hom_ext
    apply (cancel_mono (μ.total ⟨S,fib[P,t].obj y⟩).hom).mp
    exact (nodePresentationVertical μ S x g).symm.trans hg
  · intro S x y f
    let t := LocallyDiscrete.mk (op S)
    exact (nodePresentationVertical μ S x (fib[P,t].map f)).trans
      (congrArg (fun z => z.hom ≫ (μ.total ⟨S,fib[P,t].obj y⟩).hom)
        (nodePointVertical μ.toCurveStackModel T.p S f))

private theorem bigJFixed_section_square {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {Q U : StackInGroupoids.{0}} (x : StackInGroupoids.Hom Q (stableMapDMRealization Y n β).X)
    (p : StackInGroupoids.Hom U Q)
    (A : SectionStack (CoGrothendieck.map x ⋙ stableMapCurve Y n β)
      (fun z => stableMapCurveBase ((CoGrothendieck.map x).obj z))
      (fun f => stableMapCurve_isPullback ((CoGrothendieck.map x).map f))
      (U := U.toSchPseudofunctor) p)
    (l : StackInGroupoids.Hom U pull(T.p,T.q))
      (o : Cell(U,(stableMapDMRealization Y n β).X; p.vcomp x,l.vcomp π(T.p,T.q)))
    (hv : ∀ (S : Scheme.{0}) (w : U.toSchPseudofunctor.obj ⟨op S⟩),
        (μ.point T.p S (fib[l,⟨op S⟩].obj w) ≫
          μ.familyMap (fib[T.p,⟨op S⟩].map ((o.inv.as.app ⟨op S⟩).toNatTrans.app w))).hom ≫
          (μ.total ((CoGrothendieck.map (p.vcomp x)).obj ⟨S,w⟩)).hom = yoneda.map (A.point ⟨S,w⟩).1) :
    Nonempty (TwoCartesianSquareAt (Y := U.toSchPseudofunctor) π(T.p,T.q) x l p) := by
  let P := π(T.p,T.q)
  let b (S : Scheme.{0}) (y : pull(T.p,T.q).toSchPseudofunctor.obj ⟨op S⟩) :=
    (μ.point T.p S y).hom ≫ (μ.total ⟨S,fib[P,⟨op S⟩].obj y⟩).hom
  have he (S : Scheme.{0}) (w : U.toSchPseudofunctor.obj ⟨op S⟩) :=
    (nodePresentationVertical μ S (fib[l,⟨op S⟩].obj w)
      ((o.inv.as.app ⟨op S⟩).toNatTrans.app w)).trans (hv S w)
  suffices hc : IsTwoCartesianWithCell P x l p o.symm by
    obtain ⟨sq,ha,hk,hp,-⟩ := hc.exists_square
    exact ⟨TwoCartesianSquareAt.mk sq ha hk hp⟩
  obtain ⟨bd,hb,nb⟩ := bigJFixed_section_points μ
  exact bigJFixed_section_cartesian x p P l o.symm (stableMapCurve Y n β) stableMapCurveBase
    stableMapCurve_isPullback A b bd hb nb he

/-- The section stack realizes the pullback with the prescribed universal point. -/
theorem bigJFixed_section_universal {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {Q U : StackInGroupoids.{0}} (x : StackInGroupoids.Hom Q (stableMapDMRealization Y n β).X)
    (p : StackInGroupoids.Hom U Q)
    (A : SectionStack (CoGrothendieck.map x ⋙ stableMapCurve Y n β)
      (fun z => stableMapCurveBase ((CoGrothendieck.map x).obj z))
      (fun f => stableMapCurve_isPullback ((CoGrothendieck.map x).map f))
      (U := U.toSchPseudofunctor) p) :
    ∃ (l : StackInGroupoids.Hom U pull(T.p,T.q))
      (o : Cell(U,(stableMapDMRealization Y n β).X; p.vcomp x,l.vcomp π(T.p,T.q))),
      Nonempty (TwoCartesianSquareAt (Y := U.toSchPseudofunctor) π(T.p,T.q) x l p) ∧
      ∀ (S : Scheme.{0}) (w : U.toSchPseudofunctor.obj ⟨op S⟩),
        (μ.point T.p S (fib[l,⟨op S⟩].obj w) ≫
          μ.familyMap (fib[T.p,⟨op S⟩].map ((o.inv.as.app ⟨op S⟩).toNatTrans.app w))).hom ≫
          (μ.total ((CoGrothendieck.map (p.vcomp x)).obj ⟨S,w⟩)).hom = yoneda.map (A.point ⟨S,w⟩).1 := by
  obtain ⟨l,o,hv⟩ := bigJFixed_section_model μ (p.vcomp x) (fun w => (A.point w).1)
    (fun w => (A.point w).2) (by
      intro z w f
      exact (congrArg (fun g => (A.point z).1 ≫ (stableMapCurve Y n β).map g)
        (coGrothendieck_map_comp_map p x f)).trans (A.point_comp f))
  exact ⟨l,o,bigJFixed_section_square μ x p A l o hv,hv⟩

end HodgeAtoms.Stack
