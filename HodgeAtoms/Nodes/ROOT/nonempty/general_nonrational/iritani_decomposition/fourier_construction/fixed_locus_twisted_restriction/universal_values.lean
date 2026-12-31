module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.universal_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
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

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y W : SmoothProjectiveComplexVariety}
  (Z : D[schemeStack Y.scheme]) {k : ℕ} {β : H₂(W)} (i : W.over ⟶ Y.over)
  (x : StackOver.Hom Q M(W,k,β))
  (E : D[Q.X])

/-- The chosen universal model supplies all evaluations simultaneously.
Retain their sections and formulas for this very comparison isomorphism. -/
theorem bigJFixed_universal_values (T : PrestableTheory W k β) (μ : T.CurveModel)
    :
  let M₀ := M(W,k,β).X
  let U := twoFibreProductStack T.p T.q
  let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
  ∀ (F : StackInGroupoids.Hom U (schemeStack Y.scheme)),
  F = T.theory.F.vcomp (schemeStackMap i.left) →
  ∀ e : E ≅ (dmStackDerivedPullback x.left T.theory.hM hQ.1).obj
    ((R*(π,T.theory.hM,T.theory.hU)).obj ((dmStackDerivedPullback F (SDM Y.scheme) T.theory.hU).obj Z)),
  ∃ v : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t) →
      (E ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z),
  bigJFixed_isMarkedPullback hQ Z i x E v ∧
  ∀ j : Fin k,
  let y := value(W,k,β,j).vcomp (schemeStackMap i.left)
  ∃ (s : StackInGroupoids.Hom M₀ U)
    (c : Cell(M₀,M₀; Pseudofunctor.StrongTrans.id M₀.toSchPseudofunctor, s.vcomp π))
    (η : Cell(M₀,schemeStack Y.scheme; s.vcomp F, y)),
    (∀ (S : Scheme.{0}) (d : M₀.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[s,⟨op S⟩].obj d) ≫
        μ.familyMap (fib[T.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
      (μ.family (fib[T.p,⟨op S⟩].obj d)).marking j) ∧
    ∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp y,t)),
    v j t ζ = e.hom ≫ (dmStackDerivedPullback x.left T.theory.hM hQ.1).map
      (mapValue T.theory.hM T.theory.hU (SDM Y.scheme) π F s c η Z) ≫
      ((dmDerivedPullbackCompIso y x.left (SDM Y.scheme) T.theory.hM hQ.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z := by
  intro M₀ U π F hF e
  subst F
  have marks := fun j : Fin k => bigJFixed_universal_mark μ j
  dsimp only at marks
  choose s c hm he using marks
  let η (j : Fin k) : Cell(M₀,schemeStack Y.scheme;
      (s j).vcomp (T.theory.F.vcomp (schemeStackMap i.left)),
      value(W,k,β,j).vcomp (schemeStackMap i.left)) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) (s j) T.theory.F
      (schemeStackMap i.left)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (he j).some.symm (schemeStackMap i.left)
  let v (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ζ : Cell(Q.X,schemeStack Y.scheme;
        x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t)) :=
    e.hom ≫ (dmStackDerivedPullback x.left T.theory.hM hQ.1).map
      (mapValue T.theory.hM T.theory.hU (SDM Y.scheme) π _ (s j) (c j) (η j) Z) ≫
      ((dmDerivedPullbackCompIso (value(W,k,β,j).vcomp (schemeStackMap i.left))
        x.left (SDM Y.scheme) T.theory.hM hQ.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z
  refine ⟨v, (bigJFixed_isMarkedPullback_iff hQ Z i x E v).mpr ⟨T,μ,_,rfl,e,?_⟩, ?_⟩
  all_goals exact fun j => ⟨s j, c j, η j, hm j, fun _ _ => rfl⟩

/-- A prefix stable map admits a pulled complex and all of its marked values. -/
theorem bigJFixed_prefix_values {δ : H₂(Y)} (y : StackOver.Hom Q M(Y,k,δ)) :
    ∃ E v, bigJFixed_isMarkedPullback hQ Z (𝟙 Y.over) y E v := by
  obtain ⟨T⟩ := exists_prestableTheory Y k δ
  obtain ⟨μ⟩ := T.exists_curveModel
  obtain ⟨v,hv,_⟩ := bigJFixed_universal_values hQ Z (𝟙 Y.over) y _ T μ _ rfl (Iso.refl _)
  exact ⟨_,v,hv⟩

end HodgeAtoms.Stack
