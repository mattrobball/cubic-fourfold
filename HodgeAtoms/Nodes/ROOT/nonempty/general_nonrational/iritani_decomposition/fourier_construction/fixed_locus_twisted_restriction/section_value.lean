module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_presentation_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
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

/-- Read both evaluation and marking from the scheme point after transport. -/
theorem bigJFixed_section_value {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    (S : Scheme.{0}) (x : pull(T.p,T.q).toSchPseudofunctor.obj ⟨op S⟩)
    {z : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op S⟩}
    (α : fib[π(T.p,T.q),⟨op S⟩].obj x ⟶ z)
    (s : S ⟶ (stableMapCurve Y n β).obj ⟨S,z⟩)
    (hs : (μ.point T.p S x ≫ μ.familyMap (fib[T.p,⟨op S⟩].map α)).hom ≫
      (μ.total ⟨S,z⟩).hom = yoneda.map s) :
    (fib[T.theory.F,⟨op S⟩].obj x).down.as =
      s ≫ ((stableMapFamily Y n β).obj ⟨S,z⟩).fiber.of.obj.map ≫ pullback.fst _ _ ∧
    ∀ i, s = (stableMapCurveMark i ⟨S,z⟩).1 →
      μ.point T.p S x =
        (μ.family (fib[T.p,⟨op S⟩].obj (fib[π(T.p,T.q),⟨op S⟩].obj x))).marking i := by
  constructor
  · have h := (nodePresentationVertical μ S x α).trans hs
    have ht := (markedMapCurveMap_cartesian
      ((stableMapFamily Y n β).map ((CoGrothendieck.ι _ S).map α))).2.2
    apply yoneda.map_injective
    rw [yoneda.map_comp s, ← h, μ.value]
    simp only [Category.assoc]
    exact congrArg (fun f => (μ.point T.p S x).hom ≫
      (μ.total ⟨S,fib[π(T.p,T.q),⟨op S⟩].obj x⟩).hom ≫ yoneda.map f) ht.symm
  · intro i hi
    apply (bigJFixed_mark_plain (fib[μ.b,⟨op S⟩].map (fib[T.p,⟨op S⟩].map α)) _ i).mp
    apply InducedCategory.hom_ext
    apply (cancel_mono (μ.total ⟨S,z⟩).hom).mp
    exact hs.trans ((congrArg yoneda.map hi).trans (μ.total_mark ⟨S,z⟩ i).symm)

end HodgeAtoms.Stack
