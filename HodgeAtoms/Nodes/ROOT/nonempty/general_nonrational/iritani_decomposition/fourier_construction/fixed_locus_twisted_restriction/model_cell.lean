module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_point
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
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

set_option cleanup.letToHave false

private theorem bigJFixed_cancel_chain {C : Type*} [Category C] {a b c d e f : C}
    (i : a ≅ b) (j : b ≅ c) (k : c ≅ d) (l : d ≅ e) (m : a ≅ f) :
    i ≪≫ j ≪≫ k ≪≫ l ≪≫ (i ≪≫ j ≪≫ k ≪≫ l).symm ≪≫ m = m := by
  apply Iso.ext
  simp

theorem bigJFixed_model_cell {Q : StackOver base}
    {W : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(W)}
    (x : StackOver.Hom Q M(W,k,β)) (T : PrestableTheory W k β) (μ : T.CurveModel) :
  let M₀ := M(W,k,β).X
  let U := twoFibreProductStack T.p T.q
  let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
  ∀ {V : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom V Q.X) (L : StackInGroupoids.Hom V U)
    (sq : TwoCartesianSquareAt (Y := V.toSchPseudofunctor) π x.left L p),
  ∀ j : Fin k,
  ∀ (s : StackInGroupoids.Hom M₀ U)
    (c : Cell(M₀,M₀; Pseudofunctor.StrongTrans.id M₀.toSchPseudofunctor, s.vcomp π)),
    (∀ (S : Scheme.{0}) (d : M₀.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[s,⟨op S⟩].obj d) ≫
        μ.familyMap (fib[T.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
      (μ.family (fib[T.p,⟨op S⟩].obj d)).marking j) →
    ∀ (r : StackInGroupoids.Hom Q.X V)
    (d : Cell(Q.X,Q.X; Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor, r.vcomp p)),
    (∀ (S : Scheme.{0}) (w : Q.X.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[r.vcomp L,⟨op S⟩].obj w) =
      (μ.family (fib[T.p,⟨op S⟩].obj (fib[π,⟨op S⟩].obj
        (fib[r.vcomp L,⟨op S⟩].obj w)))).marking j) →
    ∃ (κ : Cell(Q.X,U; r.vcomp L, x.left.vcomp s)),
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d x.left ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) r p x.left ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r (cartesianSquareCell sq).symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) r L π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) x.left).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x.left c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) x.left s π).symm) := by
  intro M₀ U π V p L sq j s c hm r d hr
  let A := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d x.left ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) r p x.left ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r (cartesianSquareCell sq).symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) r L π).symm
  let B := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) x.left).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x.left c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) x.left s π).symm
  have hf : ∀ v, (π.app v).toFunctor.Faithful := by
    rintro ⟨⟨S⟩⟩
    exact ⟨fun {x y f g} h => faithful_of_representable
      (isRepresentableWith_fst_of_isTwoCartesian (stackTwoFibreProductCartesianCell_isTwoCartesian T.p T.q)
        T.flat) f g h⟩
  have lift := faithfulPointCellLift (K := Q.X) (U := U) (M := M₀)
    (r.vcomp L) (x.left.vcomp s) π (A.symm ≪≫ B) hf
  have hl : ∀ v (w : Q.X.toSchPseudofunctor.obj v),
      ∃ f : fib[r.vcomp L,v].obj w ⟶ fib[x.left.vcomp s,v].obj w,
        fib[π,v].map f = cellAt (A.symm ≪≫ B).hom v w := by
    rintro ⟨⟨S⟩⟩ w
    refine bigJFixed_model_point μ.toCurveStackModel T.p S _ _ _ j (hr S w) ?_
    exact (bigJFixed_mark_plain _ _ j).mp (hm S (fib[x.left,⟨op S⟩].obj w))
  obtain ⟨κ,hκ⟩ := lift hl
  refine ⟨κ, ?_⟩
  rw [hκ]
  exact bigJFixed_cancel_chain _ _ _ _ B

end HodgeAtoms.Stack
