module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.evaluation_cycle_restriction.base
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.fundamental_chow_pushforward_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.smooth_scheme_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_comp
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.proper_pushforward
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».ordinary_fundamental_class_of_smooth_dm_stack_in_rational_chow
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Group.Equiv.Finite
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.CategoryTheory.Abelian.Preradical.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Int.Range
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.ModelTheory.Bundled
public import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Chow.Localization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.Algebra.Module.ModuleTopology


public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

namespace EvalCycleRestr

lemma eval_term_abstract
    {Prod : Scheme.{0}} (toBaseProd : Prod ⟶ Spec (CommRingCat.of ℂ))
    (UopenP5 : Prod.Opens)
    [IsLocallyNoetherian Prod] [IsLocallyNoetherian UopenP5.toScheme]
    [LocallyOfFiniteType toBaseProd] [LocallyOfFiniteType (UopenP5.ι ≫ toBaseProd)]
    (X2 : Over (Spec (CommRingCat.of ℂ)))
    [IsLocallyNoetherian X2.left] [LocallyOfFiniteType X2.hom]
    (i2 : X2.left ⟶ Prod) [IsClosedImmersion i2]
    (hi2 : i2 ≫ toBaseProd = X2.hom)
    (UXX : X2.left.Opens) (hUXX_eq : UXX = i2 ⁻¹ᵁ UopenP5)
    [IsLocallyNoetherian UXX.toScheme] [LocallyOfFiniteType (UXX.ι ≫ X2.hom)]
    [IsSeparated (UXX.ι ≫ X2.hom)] [QuasiCompact (UXX.ι ≫ X2.hom)]
    (i2U : UXX.toScheme ⟶ UopenP5.toScheme) [IsClosedImmersion i2U]
    (hi2U_fac : i2U ≫ UopenP5.ι = UXX.ι ≫ i2)
    (I : UopenP5.toScheme.IdealSheafData)
    [SmoothOfRelativeDimension 6 (I.subschemeι ≫ UopenP5.ι ≫ toBaseProd)]
    (Iβ : I.subscheme.Opens) [IsClosedImmersion Iβ.ι]
    (hX2 : IsDeligneMumford (⟨schemeStack X2.left, schemeStackMap X2.hom⟩ :
        StackOver (Spec (CommRingCat.of ℂ))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ⟨schemeStack X2.left, schemeStackMap X2.hom⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
    (hUXX : IsDeligneMumford (⟨schemeStack UXX.toScheme,
        schemeStackMap (UXX.ι ≫ X2.hom)⟩ : StackOver (Spec (CommRingCat.of ℂ))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ⟨schemeStack UXX.toScheme,
        schemeStackMap (UXX.ι ≫ X2.hom)⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ⟨schemeStack UXX.toScheme,
        schemeStackMap (UXX.ι ≫ X2.hom)⟩)
    (hOpenFlat : IsFlatMorphismDMStacks (StackOver.Hom.mk'
      (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
      (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
      (schemeStackMap UXX.ι) (fun _ a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)).left)
    (hOpenPure : IsPureRelativeDimensionDMStacks (StackOver.Hom.mk'
      (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
      (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
      (schemeStackMap UXX.ι) (fun _ a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)).left 0)
    (Mβ : StackOver (Spec (CommRingCat.of ℂ)))
    (hM : IsDeligneMumford Mβ.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Mβ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Mβ)
    (ev : StackOver.Hom Mβ ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
    (hEvProper : IsProperMorphismDMStacks hM hX2 ev)
    (vfc : ∀ k : ℤ, rationalChowGroup Mβ.X k)
    (D : ℤ) (hDim : D = 6)
    (hU : IsDeligneMumford (StackOver.twoFibreProduct ev (StackOver.Hom.mk'
        (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
        (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
        (schemeStackMap UXX.ι) (fun _ a =>
          Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct ev (StackOver.Hom.mk'
        (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
        (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
        (schemeStackMap UXX.ι) (fun _ a =>
          Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct ev (StackOver.Hom.mk'
        (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
        (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
        (schemeStackMap UXX.ι) (fun _ a =>
          Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom))))
    (hFlat : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst ev (StackOver.Hom.mk'
      (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
      (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
      (schemeStackMap UXX.ι) (fun _ a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom))).left)
    (hPure : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst ev (StackOver.Hom.mk'
      (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
      (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
      (schemeStackMap UXX.ι) (fun _ a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom))).left 0)
    (hSmoothU : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct ev (StackOver.Hom.mk'
      (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
      (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
      (schemeStackMap UXX.ι) (fun _ a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom))) D)
    (hIβ : IsDeligneMumford (⟨schemeStack Iβ.toScheme,
        schemeStackMap (Iβ.ι ≫ I.subschemeι ≫ UopenP5.ι ≫ toBaseProd)⟩ :
        StackOver (Spec (CommRingCat.of ℂ))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ⟨schemeStack Iβ.toScheme,
        schemeStackMap (Iβ.ι ≫ I.subschemeι ≫ UopenP5.ι ≫ toBaseProd)⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ⟨schemeStack Iβ.toScheme,
        schemeStackMap (Iβ.ι ≫ I.subschemeι ≫ UopenP5.ι ≫ toBaseProd)⟩)
    (hSmoothI : SmoothAlgebraicStackOfDimension
      ⟨schemeStack Iβ.toScheme, schemeStackMap (Iβ.ι ≫ I.subschemeι ≫ UopenP5.ι ≫ toBaseProd)⟩ D)
    (hVirtU : rationalChowReindex (Int.add_zero D)
      (rationalChowFlatPullback hU hM (StackOver.twoFibreProductFst ev (StackOver.Hom.mk'
        (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
        (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
        (schemeStackMap UXX.ι) (fun _ a =>
          Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom))) hFlat 0 hPure D (vfc D)) =
      ordinaryFundamentalClass (StackOver.twoFibreProduct ev (StackOver.Hom.mk'
        (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
        (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
        (schemeStackMap UXX.ι) (fun _ a =>
          Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom))) D
        hU.1 hU.2.1 hU.2.2 hSmoothU)
    (Φ : StackOver.Hom
      ⟨schemeStack Iβ.toScheme, schemeStackMap (Iβ.ι ≫ I.subschemeι ≫ UopenP5.ι ≫ toBaseProd)⟩
      (StackOver.twoFibreProduct ev (StackOver.Hom.mk'
        (𝒳 := ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩)
        (𝒴 := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩)
        (schemeStackMap UXX.ι) (fun _ a =>
          Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom))))
    (hΦEquivAll : ∀ T : Scheme.{0}, ((Φ.left.app ⟨op T⟩).toFunctor).IsEquivalence)
    (hEqProd :
      let IβStack : StackOver (Spec (CommRingCat.of ℂ)) :=
        ⟨schemeStack Iβ.toScheme, schemeStackMap (Iβ.ι ≫ I.subschemeι ≫ UopenP5.ι ≫ toBaseProd)⟩
      let X2Stack : StackOver (Spec (CommRingCat.of ℂ)) :=
        ⟨schemeStack X2.left, schemeStackMap X2.hom⟩
      let ProdStack : StackOver (Spec (CommRingCat.of ℂ)) :=
        ⟨schemeStack Prod, schemeStackMap toBaseProd⟩
      let openMapXX : StackOver.Hom
          ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩ X2Stack :=
        StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun _ a =>
          Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)
      let Uβ := StackOver.twoFibreProduct ev openMapXX
      let jβ := StackOver.twoFibreProductFst ev openMapXX
      let i2Stack : StackOver.Hom X2Stack ProdStack :=
        StackOver.Hom.mk' (schemeStackMap i2) (fun _ a =>
          (Category.assoc (pt (yoneda.obj X2.left) a) i2 toBaseProd).trans
            (congrArg (pt (yoneda.obj X2.left) a ≫ ·) hi2))
      let fStack : StackOver.toOver IβStack ⟶ StackOver.toOver ProdStack :=
        StackOver.Hom.mk' (𝒳 := IβStack) (𝒴 := ProdStack)
          (schemeStackMap (Iβ.ι ≫ I.subschemeι ≫ UopenP5.ι)) (fun _ a =>
          (Category.assoc (pt (yoneda.obj Iβ.toScheme) a)
              (Iβ.ι ≫ I.subschemeι ≫ UopenP5.ι) toBaseProd).trans
            (congrArg (pt (yoneda.obj Iβ.toScheme) a ≫ ·) (by simp only [Category.assoc])))
      ((Φ : StackOver.toOver IβStack ⟶ StackOver.toOver Uβ) ≫
        (jβ : StackOver.toOver Uβ ⟶ StackOver.toOver Mβ) ≫
        (ev : StackOver.toOver Mβ ⟶ StackOver.toOver X2Stack) ≫
        (i2Stack : StackOver.toOver X2Stack ⟶ StackOver.toOver ProdStack)) = fStack) :
    letI : Prod.Over (Spec (CommRingCat.of ℂ)) := ⟨toBaseProd⟩
    letI : UopenP5.toScheme.Over (Spec (CommRingCat.of ℂ)) := ⟨UopenP5.ι ≫ toBaseProd⟩
    letI : X2.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X2.hom⟩
    letI : UopenP5.ι.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩
    letI : i2.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hi2⟩
    haveI : LocallyOfFiniteType (Prod ↘ Spec (CommRingCat.of ℂ)) :=
      (inferInstance : LocallyOfFiniteType toBaseProd)
    haveI : LocallyOfFiniteType (UopenP5.toScheme ↘ Spec (CommRingCat.of ℂ)) :=
      (inferInstance : LocallyOfFiniteType (UopenP5.ι ≫ toBaseProd))
    haveI : LocallyOfFiniteType (X2.left ↘ Spec (CommRingCat.of ℂ)) :=
      (inferInstance : LocallyOfFiniteType X2.hom)
    let eX2 := (exists_addEquiv_chowGroup_schemeStack ℂ X2.left 6).choose
    LinearMap.lTensor ℚ
        (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ UopenP5.ι).toIntLinearMap
        (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ i2).toIntLinearMap
          (LinearMap.lTensor ℚ eX2.toAddMonoidHom.toIntLinearMap
            (chowProperPushforward ℂ 6 hM hX2 ev hEvProper (vfc 6)))) =
      (1 : ℚ) ⊗ₜ[ℤ]
        TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (Iβ.ι ≫ I.subschemeι) 6) := by
  subst hDim
  subst hUXX_eq
  let UXX : X2.left.Opens := i2 ⁻¹ᵁ UopenP5
  let : Prod.Over (Spec (CommRingCat.of ℂ)) := ⟨toBaseProd⟩
  let : UopenP5.toScheme.Over (Spec (CommRingCat.of ℂ)) := ⟨UopenP5.ι ≫ toBaseProd⟩
  let : X2.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X2.hom⟩
  let : UXX.toScheme.Over (Spec (CommRingCat.of ℂ)) := ⟨UXX.ι ≫ X2.hom⟩
  let : UopenP5.ι.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩
  let : i2.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hi2⟩
  let : UXX.ι.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩
  let : i2U.IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
    change i2U ≫ UopenP5.ι ≫ toBaseProd = UXX.ι ≫ X2.hom
    rw [← Category.assoc, hi2U_fac, Category.assoc, hi2]⟩
  have : LocallyOfFiniteType (Prod ↘ Spec (CommRingCat.of ℂ)) :=
    (inferInstance : LocallyOfFiniteType toBaseProd)
  have : LocallyOfFiniteType (UopenP5.toScheme ↘ Spec (CommRingCat.of ℂ)) :=
    (inferInstance : LocallyOfFiniteType (UopenP5.ι ≫ toBaseProd))
  have : LocallyOfFiniteType (X2.left ↘ Spec (CommRingCat.of ℂ)) :=
    (inferInstance : LocallyOfFiniteType X2.hom)
  have : LocallyOfFiniteType (UXX.toScheme ↘ Spec (CommRingCat.of ℂ)) :=
    (inferInstance : LocallyOfFiniteType (UXX.ι ≫ X2.hom))
  intro eX2
  let X2Stack : StackOver (Spec (CommRingCat.of ℂ)) := ⟨schemeStack X2.left, schemeStackMap X2.hom⟩
  let UXXStack : StackOver (Spec (CommRingCat.of ℂ)) :=
    ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩
  let openMapXX : StackOver.Hom UXXStack X2Stack :=
    StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun _ a =>
      Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)
  let Uβ := StackOver.twoFibreProduct ev openMapXX
  let jβ := StackOver.twoFibreProductFst ev openMapXX
  let structureInc := UopenP5.ι ≫ toBaseProd
  let IβStack : StackOver (Spec (CommRingCat.of ℂ)) :=
    ⟨schemeStack Iβ.toScheme, schemeStackMap (Iβ.ι ≫ I.subschemeι ≫ structureInc)⟩
  -- Step A: Commute open restriction with closed pushforward along `i2` / `i2U`, then pass to stack pullback.
  rw [restriction_commutes_with_pushforward i2 UopenP5 i2U hi2U_fac 6]
  rw [scheme_open_restrict_eq_stack_flat_pullback X2 UXX hX2 hUXX hOpenFlat hOpenPure]
  -- Step B: Flat-proper base change on `ev` and `openMapXX`.
  obtain ⟨hU', hp'Proper, hBaseChange⟩ := flatProperBaseChange hM hX2 hUXX
    ev hEvProper openMapXX hOpenFlat 0 hOpenPure hFlat hPure 6
  have hBCApp := LinearMap.congr_fun hBaseChange (vfc 6)
  simp only [LinearMap.comp_apply] at hBCApp
  rw [hBCApp, rationalChowReindex_six UXXStack.X, chowProperPushforward_add_zero]
  have hOrdU :
      rationalChowFlatPullback hU' hM jβ hFlat 0 hPure 6 (vfc 6) =
        closedSubstackFundamentalChowClass Uβ hU' (top_isClosedSubstack Uβ.X).choose 6 :=
    (rationalChowReindex_six Uβ.X _).symm.trans hVirtU
  rw [hOrdU]
  -- Step C: Pull back along the isomorphism `Φ : IβStack ⟶ Uβ`, then identify with scheme pushforward.
  have hΦEquiv : StackInGroupoids.Hom.IsFiberwiseEquiv Φ.left := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    exact hΦEquivAll
  have hΦProper : IsProperMorphismDMStacks hIβ hU' Φ :=
    proper_of_finiteRep hIβ hU' Φ (IsRepresentableWith.of_fiberwiseEquiv Φ.left hΦEquiv FiniteRep finiteRep_id)
  rw [← closedSubstackFundamentalChow_pushforward_iso hIβ hU' Φ hΦProper hΦEquiv 6]
  let ΦSnd : StackOver.toOver IβStack ⟶ StackOver.toOver UXXStack :=
    (Φ : StackOver.toOver IβStack ⟶ StackOver.toOver Uβ) ≫
      (StackOver.twoFibreProductSnd ev openMapXX : StackOver.toOver Uβ ⟶ StackOver.toOver UXXStack)
  let fIβ : Iβ.toScheme ⟶ UXX.toScheme := yoneda.preimage (homOfStrongTrans ΦSnd.left)
  have hfIβ_hom : homOfStrongTrans ΦSnd.left = yoneda.map fIβ := (yoneda.map_preimage _).symm
  have hLHS_pt := eval_comp_pt_eq ev openMapXX i2 hi2 (Iβ.ι ≫ I.subschemeι ≫ UopenP5.ι)
    (by simp only [Category.assoc]) Φ hEqProd
  have hfIβ_comp : fIβ ≫ i2U = Iβ.ι ≫ I.subschemeι := by
    apply (cancel_mono UopenP5.ι).mp
    rw [Category.assoc, hi2U_fac, Category.assoc]
    let u0 := (Φ.left.app ⟨op Iβ.toScheme⟩).toFunctor.obj ⟨⟨𝟙 Iβ.toScheme⟩⟩
    have hu0_iso : pt (yoneda.obj X2.left)
          ((ev.left.app ⟨op Iβ.toScheme⟩).toFunctor.obj u0.fst) =
        pt (yoneda.obj UXX.toScheme) u0.snd ≫ UXX.ι :=
      hom_eq (yoneda.obj X2.left) u0.iso.hom
    have hu0_snd : pt (yoneda.obj UXX.toScheme) u0.snd = fIβ := by
      have h := congrArg (fun φ : yoneda.obj Iβ.toScheme ⟶ yoneda.obj UXX.toScheme =>
        φ.app (op Iβ.toScheme) (𝟙 Iβ.toScheme)) hfIβ_hom
      exact h.trans (Category.id_comp fIβ)
    calc fIβ ≫ UXX.ι ≫ i2
        = (fIβ ≫ UXX.ι) ≫ i2 := (Category.assoc _ _ _).symm
      _ = (pt (yoneda.obj UXX.toScheme) u0.snd ≫ UXX.ι) ≫ i2 := by rw [hu0_snd]
      _ = pt (yoneda.obj X2.left) ((ev.left.app ⟨op Iβ.toScheme⟩).toFunctor.obj u0.fst) ≫ i2 := by
            rw [← hu0_iso]
      _ = Iβ.ι ≫ I.subschemeι ≫ UopenP5.ι := hLHS_pt
  have hfIβ_closed : IsClosedImmersion fIβ :=
    MorphismProperty.of_postcomp (W := @AlgebraicGeometry.IsClosedImmersion) (W' := @IsSeparated) fIβ i2U
      inferInstance (by rw [hfIβ_comp]; infer_instance)
  have : IsFinite fIβ := inferInstance
  have : IsProper fIβ := inferInstance
  have hfIβ_over : fIβ ≫ (UXX.ι ≫ X2.hom) = Iβ.ι ≫ I.subschemeι ≫ structureInc := by
    calc fIβ ≫ (UXX.ι ≫ X2.hom)
        = fIβ ≫ i2U ≫ structureInc := by
          congr 1
          change UXX.ι ≫ X2.hom = i2U ≫ UopenP5.ι ≫ toBaseProd
          rw [← Category.assoc, hi2U_fac, Category.assoc, hi2]
      _ = (fIβ ≫ i2U) ≫ structureInc := (Category.assoc _ _ _).symm
      _ = (Iβ.ι ≫ I.subschemeι) ≫ structureInc := by rw [hfIβ_comp]
      _ = Iβ.ι ≫ I.subschemeι ≫ structureInc := Category.assoc _ _ _
  let fIβStack : StackOver.Hom IβStack UXXStack :=
    StackOver.Hom.mk' (schemeStackMap fIβ) (fun _ a =>
      (Category.assoc (pt (yoneda.obj Iβ.toScheme) a) fIβ (UXX.ι ≫ X2.hom)).trans
        (congrArg (pt (yoneda.obj Iβ.toScheme) a ≫ ·) hfIβ_over))
  have hfIβProper : IsProperMorphismDMStacks hIβ hUXX fIβStack :=
    proper_of_finiteRep hIβ hUXX fIβStack (scheme_finiteRep fIβ)
  have hCompIso : Nonempty (((show IβStack.X.toSchPseudofunctor ⟶ Uβ.X.toSchPseudofunctor from
        Φ.left) ≫
      (show Uβ.X.toSchPseudofunctor ⟶ UXXStack.X.toSchPseudofunctor from
        (StackOver.twoFibreProductSnd ev openMapXX).left)) ≅
      (show IβStack.X.toSchPseudofunctor ⟶ UXXStack.X.toSchPseudofunctor from fIβStack.left)) := by
    have hObjEq : ∀ (b : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : IβStack.X.toSchPseudofunctor.obj b),
        ((Φ.left ≫ (StackOver.twoFibreProductSnd ev openMapXX).left).app b).toFunctor.obj x =
          (fIβStack.left.app b).toFunctor.obj x := by
      intro b x
      have h := congrArg (fun φ : yoneda.obj Iβ.toScheme ⟶ yoneda.obj UXX.toScheme =>
        φ.app b.as (pt (yoneda.obj Iβ.toScheme) x)) hfIβ_hom
      have h1 : pt (yoneda.obj UXX.toScheme)
            (((Φ.left ≫ (StackOver.twoFibreProductSnd ev openMapXX).left).app b).toFunctor.obj x) =
          pt (yoneda.obj UXX.toScheme) ((fIβStack.left.app b).toFunctor.obj x) := h
      rcases hL : ((Φ.left ≫ (StackOver.twoFibreProductSnd ev openMapXX).left).app b).toFunctor.obj x with ⟨⟨a₁⟩⟩
      rcases hR : (fIβStack.left.app b).toFunctor.obj x with ⟨⟨a₂⟩⟩
      rw [hL, hR] at h1
      change a₁ = a₂ at h1
      subst h1; rfl
    refine ⟨Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => eqToIso (hObjEq b x)) (fun _ => Discrete.hom_eq))) (fun {b b'} u => by
        ext x; exact Discrete.hom_eq)⟩
  have hPushComp := chowProperPushforward_comp_eq_of_iso hIβ hU' hUXX
    Φ (StackOver.twoFibreProductSnd ev openMapXX) fIβStack hΦProper hp'Proper hfIβProper hCompIso 6
  have hPushApp := LinearMap.congr_fun hPushComp
    (closedSubstackFundamentalChowClass IβStack hIβ (top_isClosedSubstack IβStack.X).choose 6)
  simp only [LinearMap.comp_apply] at hPushApp
  rw [← hPushApp]
  let IβOver : Over (Spec (CommRingCat.of ℂ)) := Over.mk (Iβ.ι ≫ I.subschemeι ≫ structureInc)
  let UXXOver : Over (Spec (CommRingCat.of ℂ)) := Over.mk (UXX.ι ≫ X2.hom)
  let : Iβ.toScheme.Over (Spec (CommRingCat.of ℂ)) := ⟨IβOver.hom⟩
  let : fIβ.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hfIβ_over⟩
  have : SmoothOfRelativeDimension 6 IβOver.hom := by
    change SmoothOfRelativeDimension 6 (Iβ.ι ≫ I.subschemeι ≫ structureInc)
    simpa only [Category.assoc, Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := 6) Iβ.ι (I.subschemeι ≫ structureInc))
  have : Smooth IβOver.hom := SmoothOfRelativeDimension.smooth 6 IβOver.hom
  have : LocallyOfFiniteType (Iβ.toScheme ↘ Spec (CommRingCat.of ℂ)) :=
    (inferInstance : LocallyOfFiniteType IβOver.hom)
  have : IsLocallyNoetherian IβOver.left := LocallyOfFiniteType.isLocallyNoetherian IβOver.hom
  have : IsLocallyNoetherian Iβ.toScheme := ‹IsLocallyNoetherian IβOver.left›
  have : IsLocallyNoetherian UXXOver.left := inferInstanceAs (IsLocallyNoetherian UXX.toScheme)
  have : LocallyOfFiniteType UXXOver.hom := inferInstanceAs (LocallyOfFiniteType (UXX.ι ≫ X2.hom))
  have : IsSeparated UXXOver.hom := inferInstanceAs (IsSeparated (UXX.ι ≫ X2.hom))
  have : QuasiCompact UXXOver.hom := inferInstanceAs (QuasiCompact (UXX.ι ≫ X2.hom))
  have : LocallyOfFiniteType IβOver.hom := inferInstance
  have : IsSeparated IβOver.hom := by change IsSeparated (Iβ.ι ≫ I.subschemeι ≫ structureInc); rw [← hfIβ_over]; infer_instance
  have : QuasiCompact IβOver.hom := by change QuasiCompact (Iβ.ι ≫ I.subschemeι ≫ structureInc); rw [← hfIβ_over]; infer_instance
  let pIβ : IβOver ⟶ UXXOver := Over.homMk fIβ hfIβ_over
  have : IsProper pIβ.left := inferInstanceAs (IsProper fIβ)
  have hSchemePush := schemeStack_chowProperPushforward ℂ
    IβOver UXXOver pIβ 6 hIβ hUXX fIβStack rfl hfIβProper
    (closedSubstackFundamentalChowClass IβStack hIβ (top_isClosedSubstack IβStack.X).choose 6)
  rw [hSchemePush]
  have hFundIβ : LinearMap.lTensor ℚ
        (exists_addEquiv_chowGroup_schemeStack ℂ Iβ.toScheme 6).choose.toAddMonoidHom.toIntLinearMap
        (ordinaryFundamentalClass IβStack 6 hIβ.1 hIβ.2.1 hIβ.2.2 hSmoothI) =
      (1 : ℚ) ⊗ₜ[ℤ] cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Iβ.toScheme) 6) :=
    incidence_correlator_count_smooth_scheme_fundamental_class IβOver 6 hIβ hSmoothI
  change LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ i2U).toIntLinearMap
      (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ fIβ).toIntLinearMap
        (LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ Iβ.toScheme 6).choose.toAddMonoidHom.toIntLinearMap
          (ordinaryFundamentalClass IβStack 6 hIβ.1 hIβ.2.1 hIβ.2.2 hSmoothI))) = _
  rw [hFundIβ, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
  congr 1
  change HodgeAtoms.Chow.ChowGroup.map ℂ i2U
      (HodgeAtoms.Chow.ChowGroup.map ℂ fIβ
        (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Iβ.toScheme) 6))) = _
  rw [HodgeAtoms.Chow.ChowGroup.map_eq_pushforward, HodgeAtoms.Chow.ChowGroup.map_eq_pushforward,
    ChowGroup.pushforward_cycleClass, ChowGroup.pushforward_cycleClass,
    ← HodgeAtoms.Chow.closedSubschemeCycle_comp, ← HodgeAtoms.Chow.closedSubschemeCycle_comp]
  simp only [Category.id_comp, hfIβ_comp]

end EvalCycleRestr

end HodgeAtoms
end
