module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_presentation_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_presentation_equiv
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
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

/-- The universal stable-map curve is Cartesian over the prestable curve,
with its comparison given by the sections of the stable maps. -/
theorem nodePresentationCartesian {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (U : StableMapMarkedCotangentPresentation Y n β hM)
    (A : SectionStack (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
      (U := U.U.toSchPseudofunctor) U.π) :
    ∃ (l : StackInGroupoids.Hom U.U pull(T.p,T.q))
      (o : Cell(U.U,(stableMapDMRealization Y n β).X; U.π,l.vcomp π(T.p,T.q))),
      StackInGroupoids.Hom.IsFiberwiseEquiv l ∧
      IsTwoCartesian U.π (l.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p T.q)) T.p T.q ∧
      ∀ (S : Scheme.{0}) (w : U.U.toSchPseudofunctor.obj ⟨op S⟩),
        (μ.point T.p S (fib[l,⟨op S⟩].obj w) ≫
          μ.familyMap (fib[T.p,⟨op S⟩].map ((o.inv.as.app ⟨op S⟩).toNatTrans.app w))).hom ≫
          (μ.total ((CoGrothendieck.map U.π).obj ⟨S,w⟩)).hom = yoneda.map (A.point ⟨S,w⟩).1 := by
  obtain ⟨l,o,h⟩ := nodePresentationLift μ U A
  have he : StackInGroupoids.Hom.IsFiberwiseEquiv l :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff l).mpr (nodePresentationEquiv μ U A l o h)
  refine ⟨l,o,he,?_,h⟩
  exact isTwoCartesian_of_iso_top_bot o.symm (Iso.refl _)
    (isTwoCartesian_vcomp_fiberwiseEquiv he (stackTwoFibreProductCartesianCell T.p T.q).1)

end HodgeAtoms.Stack
