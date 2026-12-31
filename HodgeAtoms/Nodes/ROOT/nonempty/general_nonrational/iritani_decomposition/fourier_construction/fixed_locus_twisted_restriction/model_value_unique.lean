module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_point
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.value_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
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



/-- Sections with the same geometric marking give the same derived
evaluation, including the comparison with the projection to the base. -/
theorem bigJFixed_model_value_unique
    {W : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(W)}
    (T : PrestableTheory W k β) (μ : T.CurveModel) (j : Fin k)
    {Y : Scheme.{0}} (Z : D[schemeStack Y]) :
  let M₀ := M(W,k,β).X
  let U := twoFibreProductStack T.p T.q
  let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
  ∀ (F : StackInGroupoids.Hom U (schemeStack Y)) {y : StackInGroupoids.Hom M₀ (schemeStack Y)}
    (s r : StackInGroupoids.Hom M₀ U)
    (c : Cell(M₀,M₀; Pseudofunctor.StrongTrans.id M₀.toSchPseudofunctor, s.vcomp π))
    (d : Cell(M₀,M₀; Pseudofunctor.StrongTrans.id M₀.toSchPseudofunctor, r.vcomp π))
    (a : Cell(M₀,schemeStack Y;s.vcomp F,y)) (b : Cell(M₀,schemeStack Y;r.vcomp F,y)),
    (∀ (S : Scheme.{0}) (d : M₀.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[s,⟨op S⟩].obj d) ≫
        μ.familyMap (fib[T.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
      (μ.family (fib[T.p,⟨op S⟩].obj d)).marking j) →
    (∀ (S : Scheme.{0}) (w : M₀.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[r,⟨op S⟩].obj w) ≫
        μ.familyMap (fib[T.p,⟨op S⟩].map ((d.inv.as.app ⟨op S⟩).toNatTrans.app w)) =
      (μ.family (fib[T.p,⟨op S⟩].obj w)).marking j) →

    mapValue T.theory.hM T.theory.hU (SDM Y) π F s c a Z =
      mapValue T.theory.hM T.theory.hU (SDM Y) π F r d b Z := by
  intro M₀ U π F y s r c d a b hs hr
  have hf : ∀ v, (π.app v).toFunctor.Faithful := by
    rintro ⟨⟨S⟩⟩
    exact ⟨fun {x y f g} h => faithful_of_representable
      (isRepresentableWith_fst_of_isTwoCartesian (stackTwoFibreProductCartesianCell_isTwoCartesian T.p T.q)
        T.flat) f g h⟩

  have lift := faithfulPointCellLift (K := M₀) (U := U) (M := M₀) s r π (c.symm ≪≫ d) hf
  have hl : ∀ v (w : M₀.toSchPseudofunctor.obj v),
      ∃ f : fib[s,v].obj w ⟶ fib[r,v].obj w,
        fib[π,v].map f = cellAt (c.symm ≪≫ d).hom v w := by
    rintro ⟨⟨S⟩⟩ w
    exact bigJFixed_model_point μ.toCurveStackModel T.p S _ _ _ j
      ((bigJFixed_mark_plain _ _ j).mp (hs S w)) ((bigJFixed_mark_plain _ _ j).mp (hr S w))
  obtain ⟨κ,hκ⟩ := lift hl
  have hd : d = c ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π := by
    rw [hκ]
    apply Iso.ext
    simp
  exact bigJFixed_value_cell T.theory.hM T.theory.hU π F s r c d a b κ hd Z

end HodgeAtoms.Stack
