module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_pullback
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

/-- For identity postcomposition the marked evaluation is computed
with the original universal map on every pulled family. -/
theorem bigJFixed_model_eval_id
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y : SmoothProjectiveComplexVariety}
  (Z : D[schemeStack Y.scheme]) (hZ : IsBundleComplex Z) {k : ℕ} {β : H₂(Y)}
  (x : StackOver.Hom Q M(Y,k,β))
  (E : D[Q.X])
  (v : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,β,j).vcomp (schemeStackMap (Over.Hom.left (𝟙 Y.over)))), t) →
      (E ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))
  (hv : bigJFixed_isMarkedPullback hQ Z (𝟙 Y.over) x E v) :
  ∃ (T : PrestableTheory Y k β) (μ : T.CurveModel),
  let M₀ := M(Y,k,β).X
  let U := twoFibreProductStack T.p T.q
  let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
  ∀ {D : StackOver base} (q : StackOver.Hom Q D) (a : StackOver.Hom D T.base)
    (b : Cell(Q.X,T.B; x.left.vcomp T.p,q.left.vcomp a.left)),
    let V := twoFibreProductStack q.left (pulledCurves a.left T.q)
    let p : StackInGroupoids.Hom V Q.X := fst(q.left,pulledCurves a.left T.q)
    let L := pulledFamilyMap T.p T.q q.left x.left a.left b
    let G := L.vcomp T.theory.F
    ∀ (hV : IsDeligneMumford V),
  ∃ u : E ≅ (R*(p,hQ.1,hV)).obj ((dmStackDerivedPullback G (SDM Y.scheme) hV).obj Z),
  ∀ j : Fin k,
  let y := value(Y,k,β,j).vcomp (schemeStackMap (Over.Hom.left (𝟙 Y.over)))
    ∀ (r : StackInGroupoids.Hom Q.X V)
    (d : Cell(Q.X,Q.X; Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor, r.vcomp p)),
    (∀ (S : Scheme.{0}) (w : Q.X.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[r.vcomp L,⟨op S⟩].obj w) =
      (μ.family (fib[T.p,⟨op S⟩].obj (fib[π,⟨op S⟩].obj
        (fib[r.vcomp L,⟨op S⟩].obj w)))).marking j) →
    ∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp y,t)),
    ∃
    (η' : Cell(Q.X,schemeStack Y.scheme; r.vcomp G,t)),
    v j t ζ = u.hom ≫ mapValue hQ.1 hV (SDM Y.scheme) p G r d η' Z := by
  obtain ⟨T,μ,F,hF,e,h⟩ := (bigJFixed_isMarkedPullback_iff (Y := Y) (W := Y) hQ Z (𝟙 Y.over) x E v).mp hv
  have he : F = T.theory.F := by
    refine hF.trans ?_
    change T.theory.F.vcomp (schemeStackMap (𝟙 Y.scheme)) = T.theory.F
    erw [schemeStackMap_id_eq]
    exact hom_schemeStack_eq_of_iso (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) T.theory.F)
  clear hF
  subst F
  refine ⟨T,μ,?_⟩
  intro M₀ U π D q a b
  exact bigJFixed_model_eval (Y := Y) (W := Y) hQ Z hZ (𝟙 Y.over) x E v T μ T.theory.F e h q a b
end HodgeAtoms.Stack
