module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mark_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_section
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- A marked section of the prestable curve carries both its pointwise marking and its evaluation cell. -/
theorem bigJFixed_actual_mark {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel) (i : Fin n) :
    ∃ (r : StackInGroupoids.Hom T.B T.C)
      (b : Cell(T.B,T.B; Pseudofunctor.StrongTrans.id T.B.toSchPseudofunctor, r.vcomp T.q)),
  (∀ (S : Scheme.{0}) (w : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[pulledCurveSection T.p r b,⟨op S⟩].obj w) ≫
        μ.familyMap (fib[T.p,⟨op S⟩].map
          (((pulledCurveSection_over T.p r b).inv.as.app ⟨op S⟩).toNatTrans.app w)) =
      (μ.family (fib[T.p,⟨op S⟩].obj w)).marking i) ∧
      Nonempty (Cell(M(Y,n,β).X,schemeStack Y.scheme;
        (pulledCurveSection T.p r b).vcomp T.theory.F,
        (evaluationProductMorphism Y n β).left.vcomp
          (schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i)))) := by
  obtain ⟨r,b,hr⟩ := bigJFixed_prestable_section μ.toCurveStackModel i
  have hm : ∀ (S : Scheme.{0}) (w : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[pulledCurveSection T.p r b,⟨op S⟩].obj w) ≫
        μ.familyMap (fib[T.p,⟨op S⟩].map
          (((pulledCurveSection_over T.p r b).inv.as.app ⟨op S⟩).toNatTrans.app w)) =
      (μ.family (fib[T.p,⟨op S⟩].obj w)).marking i := by
    intro S w
    apply (bigJFixed_mark_plain _ _ i).mpr
    exact hr T.p S _ (fib[T.p,⟨op S⟩].obj w) (𝟙 _)
  obtain ⟨e⟩ := bigJFixed_mark_value μ i (pulledCurveSection T.p r b)
    (pulledCurveSection_over T.p r b) hm
  exact ⟨r,b,hm,⟨e.symm⟩⟩

end HodgeAtoms.Stack
