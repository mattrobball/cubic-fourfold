module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seed_amb
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seed_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_marking
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] Abelian.hasFiniteBiproducts Limits.hasBinaryBiproducts_of_finite_biproducts

open CategoryTheory.Limits Opposite MarkedCurveSections
open scoped ZeroObject
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)

/-- The centre of the product: on the moduli stack of the fixed target, the
obstruction theory with zero moving part satisfies the evaluation identity at
every marked section. The sections are those of the pulled back tangent complex
on the universal curve, the dual is the recovered one, and the evaluation at a
mark is the value of a section at the marked section of the curve. -/
theorem bigJFixed_centre_seed
    {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
    (T : PrestableTheory F m β) (μ : T.CurveModel)
    (A : RelativeDmCotangentPresentation (schemeStackMap F.structureMap)) :
    let K := A.cotangentObject (SDM F.scheme) (SDM base).isAlgebraicStack
    let M₀ := M(F,m,β).X
    let U := twoFibreProductStack T.p T.q
    let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
    let X₂ := (R*(π,T.theory.hM,T.theory.hU)).obj
      ((dmStackDerivedPullback T.theory.F (SDM F.scheme) T.theory.hU).obj (complexDual K))
    let V₂ := DerivedCategory.Q.obj T.theory.pot.resolution
    ∀ (Θ : V₂ ≅ complexDual X₂),
    bigJFixed_curve_recovery T.theory A (Iso.refl K) Θ →
    ∃ k₂ : V₂ ⊞ (0 : D[M₀]) ≅ V₂, (biprod.inl : V₂ ⟶ V₂ ⊞ (0 : D[M₀])) ≫ k₂.hom = 𝟙 V₂ ∧
    ∀ j : Fin m,
    ∃ (s : StackInGroupoids.Hom M₀ U)
      (c : Cell(M₀,M₀; Pseudofunctor.StrongTrans.id M₀.toSchPseudofunctor, s.vcomp π))
      (η : Cell(M₀,schemeStack F.scheme; s.vcomp T.theory.F, value(F,m,β,j)))
      (dt : Cell(M₀,schemeStack base; value(F,m,β,j).vcomp (schemeStackMap F.structureMap),
        T.p.vcomp T.theory.b)),
      (∀ (S : Scheme.{0}) (d : M₀.toSchPseudofunctor.obj ⟨op S⟩),
        μ.point T.p S (fib[s,⟨op S⟩].obj d) ≫
          μ.familyMap (fib[T.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
        (μ.family (fib[T.p,⟨op S⟩].obj d)).marking j) ∧
      pullbackToDual T.theory.hM (SDM F.scheme) value(F,m,β,j) K ≫
          complexDualMap (mapValue T.theory.hM T.theory.hU (SDM F.scheme) π T.theory.F s c η
            (complexDual K)) ≫ Θ.inv ≫
          ((biprod.inl : V₂ ⟶ V₂ ⊞ (0 : D[M₀])) ≫ k₂.hom ≫ T.theory.pot.morphism) =
        (RelativeDmCotangentDescent (SDM F.scheme) T.theory.hM (SDM base).isAlgebraicStack
          T.theory.hB (schemeStackMap F.structureMap) T.p value(F,m,β,j) T.theory.b dt A
          T.theory.pot.presentation).val := by
  intro K M₀ U π X₂ V₂ Θ recov
  refine ⟨(isoBiprodZero (isZero_zero D[M₀])).symm, biprod.inl_fst, fun j => ?_⟩
  obtain ⟨r,b,hr,⟨ε⟩⟩ := bigJFixed_actual_mark μ j
  obtain ⟨a,ha⟩ := pulledCurveSection_marking T.p r b
  obtain ⟨dt,hmark⟩ := bigJFixed_seed_mark T.theory A (Iso.refl K) Θ recov
    (pulledCurveSection T.p r b) (pulledCurveSection_over T.p r b) r b a ha ε
  refine ⟨pulledCurveSection T.p r b, pulledCurveSection_over T.p r b, ε, dt, hr, ?_⟩
  have hk : (biprod.inl : V₂ ⟶ V₂ ⊞ (0 : D[M₀])) ≫
      (isoBiprodZero (isZero_zero D[M₀])).symm.hom ≫ T.theory.pot.morphism =
      T.theory.pot.morphism := by
    erw [← Category.assoc, biprod.inl_fst, Category.id_comp]
  erw [hk, hmark, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end HodgeAtoms.Stack
