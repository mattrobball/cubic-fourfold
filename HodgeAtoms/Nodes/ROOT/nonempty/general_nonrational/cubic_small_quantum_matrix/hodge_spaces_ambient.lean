module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component.api.mem_hodgeComponentULift_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.rational_complex_finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.top_degree_vanishing
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.GCDMonoid.PUnit
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Graded
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Order.PUnit
import Mathlib.Algebra.Order.Ring.Prod
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Comma.Final
import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Galois.FullSubcategory
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.CategoryTheory.Monoidal.Ring
import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.Computability.Primrec.List
import Mathlib.Condensed.Discrete.Characterization
import Mathlib.Data.FinEnum
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Nat.Upto
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Sigma.Interval
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.TensorProduct.Graded.External
import Mathlib.ModelTheory.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Category.OmegaCompletePartialOrder
import Mathlib.Order.Grade
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.Algebra.Algebra.Rat
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.LowerUpperTopology
import Mathlib.Topology.Order.Separable
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Closeds
import Std.Sat.CNF.Basic
import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.RelativeSpec.Functor
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.CategoryTheory.Linear.Int
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.Topology.Algebra.Module.Complexification
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical ContDiff Manifold

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem cubicSmallQuantumHodgeSpacesAmbient_span
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth :
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Yoh := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Yoh.left
        isIntegral := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
        structureMap := Yoh.hom
        smooth := hsmooth
        projective := cubicHypersurface_isProjective F hF hhom hsmooth }
    letI : Smooth Yoh.hom := hsmooth
    letI : SmoothOfRelativeDimension 4 Yoh.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Yoh.hom := cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Yoh.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : QuasiSeparated Yoh.hom := inferInstance
    letI : QuasiSeparatedSpace Yoh.left := quasiSeparatedSpace_of_quasiSeparated Yoh.hom
    letI : ConnectedSpace Yoh.left := inferInstance
    letI : IsProper (Yoh.left ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Yoh.hom)
    letI : IsProjective V.over.hom := V.projective
    letI : Smooth V.over.hom := V.smooth
    letI : IsProper V.over.hom := IsProjective.isProper (f := V.structureMap)
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    let i : X ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : Smooth X.hom := hsmooth
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass X i
    let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
    let powerU : ∀ a : ℕ,
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * a)).obj (Opposite.op (TopCat.of V.analyticPoint)) :=
      fun a => (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * a)).inv.hom (power a)
    HodgeStructure.Pure.hodgeClasses 2 (pureHodgeStructureDegree V 2) =
        Submodule.span ℚ {powerU 2} →
      (hodgeClassSpaces V).1.1 = Submodule.span ℂ (Set.range fun j : Fin 5 =>
        DirectSum.of _ (2 * j.val)
          ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val))) := by
  intro Yoh V X i P power powerU hHodge
  classical
  let T := TopCat.of V.analyticPoint
  let HQ (n : ℕ) : ModuleCat ℚ :=
    T.singularCohomology (ModuleCat.of ℚ (ULift ℚ)) ℚ (ModuleCat.of ℚ (ULift ℚ)) n
  let HC (n : ℕ) : Type :=
    T.singularCohomology (ModuleCat.of ℂ (ULift ℂ)) ℂ (ModuleCat.of ℂ (ULift ℂ)) n
  let _ : ∀ n, Module ℂ (HC n) := fun n =>
    (T.singularCohomology (ModuleCat.of ℂ (ULift ℂ)) ℂ (ModuleCat.of ℂ (ULift ℂ)) n).isModule
  let _ : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  have hTower (n : ℕ) : IsScalarTower ℚ ℂ (HC n) :=
    IsScalarTower.of_compHom ℚ ℂ (HC n)
  let j (n : ℕ) : HQ n →ₗ[ℚ] HC n := (complexCoefficients V.analyticPoint n).1.1
  let v (a : Fin 5) : DirectSum ℕ HC := DirectSum.lof ℂ ℕ HC (2 * a.val)
    (j (2 * a.val) (powerU a.val))
  have : Smooth X.hom := hsmooth
  have : IsProjective X.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  have : IsProper X.hom := IsProjective.isProper (f := X.hom)
  have : AlgebraicGeometry.IsIntegral X.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  have : SmoothOfRelativeDimension 4 X.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  have : Smooth V.over.hom := V.smooth
  have : IsProjective V.over.hom := V.projective
  have : IsProper V.over.hom := IsProjective.isProper (f := V.over.hom)
  have assemble (D : ∀ p, Submodule ℚ (HQ (2 * p)))
      (hg : (hodgeClassSpaces V).1.1 = ⨆ p, (Submodule.span ℂ
        (Set.range fun x : D p => j (2 * p) x)).map (DirectSum.lof ℂ ℕ HC (2 * p)))
      (hl : ∀ a : Fin 5, D a.val = Submodule.span ℚ {powerU a.val}) :
      (hodgeClassSpaces V).1.1 = Submodule.span ℂ (Set.range v) := by
    rw [hg]
    apply le_antisymm
    · refine iSup_le fun a => ?_
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      change DirectSum.lof ℂ ℕ HC (2 * a) (j (2 * a) x) ∈ Submodule.span ℂ (Set.range v)
      by_cases ha : a < 5
      · rw [hl ⟨a, ha⟩] at hx
        obtain ⟨q, hq⟩ :=
          (@Submodule.mem_span_singleton ℚ (HQ (2 * a)) _ _ (HQ (2 * a)).isModule _ _).mp hx
        have hcx : j (2 * a) x = (q : ℂ) • j (2 * a) (powerU a) := by
          rw [← hq]
          exact (j (2 * a)).map_smul q _
        rw [hcx, (DirectSum.lof ℂ ℕ HC (2 * a)).map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
      · have hzero := ((top_degree_vanishing F hF hhom hsmooth).1 (2 * a) (by omega)).1
        have hone : Subsingleton (HQ (2 * a)) := ModuleCat.subsingleton_of_isZero
          (hzero.of_iso (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * a)))
        have hz : x = 0 := hone.elim _ _
        rw [hz, map_zero, map_zero]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      apply Submodule.mem_iSup_of_mem a.val
      change DirectSum.lof ℂ ℕ HC (2 * a.val) (j _ (powerU a.val)) ∈ _
      apply Submodule.mem_map_of_mem
      apply Submodule.subset_span
      have hx : powerU a.val ∈ D a.val := by
        rw [hl a]
        exact @Submodule.mem_span_singleton_self ℚ (HQ (2 * a.val)) _ _
          (HQ (2 * a.val)).isModule _
      exact ⟨⟨_, hx⟩, rfl⟩
  apply assemble _ (hodgeClassSpaces V).2.1
  intro a
  by_cases hm : a.val = 2
  · obtain ⟨a, ha⟩ := a
    change a = 2 at hm
    subst a
    exact hHodge
  have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 3 ∨ a.val = 4 := by omega
  have hd := lowDegreeHodgeDimensions F hF hhom hsmooth a.val ha
  have hl := lowDegreeHodgeClasses F hF hhom hsmooth a.val ha
  have hpiece4 := hd.2
  dsimp only at hpiece4 hl
  rw [hpiece4] at hl
  let H (n : ℕ) : ModuleCat ℚ := T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
  have castSpan (m n : ℕ) (e : m = n) (x : H m) :
      Submodule.span ℚ {(e ▸ x : H n)} = ⊤ ↔ Submodule.span ℚ {x} = ⊤ := by
    cases e
    rfl
  have hsp : Submodule.span ℚ {power a.val} = ⊤ := by
    apply (castSpan _ _ (two_mul a.val) (power a.val)).mp
    exact hl.symm.trans (eq_top_iff.mpr fun _ _ => Submodule.mem_top)
  have hspU : Submodule.span ℚ {powerU a.val} = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    let e : HQ (2 * a.val) ≃ₗ[ℚ] H (2 * a.val) :=
      (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * a.val)).toLinearEquiv
    have hx : e x ∈ Submodule.span ℚ {power a.val} := by rw [hsp]; trivial
    obtain ⟨q, hq⟩ :=
      (@Submodule.mem_span_singleton ℚ (H (2 * a.val)) _ _ (H (2 * a.val)).isModule _ _).mp hx
    apply (@Submodule.mem_span_singleton ℚ (HQ (2 * a.val)) _ _ (HQ (2 * a.val)).isModule _ _).mpr
    refine ⟨q, e.injective ?_⟩
    change e (q • e.symm (power a.val)) = e x
    exact (e.map_smul q _).trans ((congrArg (fun y => q • y) (e.apply_symm_apply _)).trans hq)
  rw [hspU]
  let d := TopologicalSpace.dim X.left
  have : SmoothOfRelativeDimension d X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
  have : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ∞ (ComplexPoint X))
  have : CompactSpace (ComplexPoint X) := (analytic_manifold_orientation_fundamental_class 4 X).1.1
  have : T2Space (ComplexPoint X) := (analytic_manifold_orientation_fundamental_class 4 X).1.2.2.1
  have hd4 : d = 4 := SmoothOfRelativeDimension.dim_eq (f := X.hom) 4
  have htransport (k : ℕ) (hk : k = 4) [SmoothOfRelativeDimension k X.hom]
      [IsManifold 𝓘(ℝ, Fin k → ℂ) ∞ (ComplexPoint X)] :
      (deRhamClass (E := Fin k → ℂ) (ComplexPoint X)).2 a.val a.val = ⊤ := by
    subst k
    exact hd.2
  have hcomponent : hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint X) a.val a.val = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rw [mem_hodgeComponentULift_iff, htransport d hd4]
    trivial
  have hcast (n : ℕ) (e : a.val + a.val = n) :
      (e ▸ hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint X) a.val a.val :
        Submodule ℂ (HC n)) = ⊤ := by
    cases e
    exact hcomponent
  have hpiece := pureHodgeStructureDegree_piece V a.val
  refine (@pureHodgeClass_eq_inverseImage _ _ _ _ _ _ _ (hTower (2 * a.val))
    a.val (j (2 * a.val)) _ _ hpiece).trans ?_
  apply eq_top_iff.mpr
  intro x _
  exact (hcast (2 * a.val) (two_mul a.val).symm).ge
    (show j (2 * a.val) x ∈ (⊤ : Submodule ℂ (HC (2 * a.val))) from trivial)

private theorem cubicSmallQuantumHodgeSpacesAmbient_independent
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth :
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Yoh := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Yoh.left
        isIntegral := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
        structureMap := Yoh.hom
        smooth := hsmooth
        projective := cubicHypersurface_isProjective F hF hhom hsmooth }
    letI : Smooth Yoh.hom := hsmooth
    letI : SmoothOfRelativeDimension 4 Yoh.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Yoh.hom := cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Yoh.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : QuasiSeparated Yoh.hom := inferInstance
    letI : QuasiSeparatedSpace Yoh.left := quasiSeparatedSpace_of_quasiSeparated Yoh.hom
    letI : ConnectedSpace Yoh.left := inferInstance
    letI : IsProper (Yoh.left ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Yoh.hom)
    letI : IsProjective V.over.hom := V.projective
    letI : Smooth V.over.hom := V.smooth
    letI : IsProper V.over.hom := IsProjective.isProper (f := V.structureMap)
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    let i : X ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : Smooth X.hom := hsmooth
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass X i
    let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
    let powerU : ∀ a : ℕ,
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * a)).obj (Opposite.op (TopCat.of V.analyticPoint)) :=
      fun a => (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * a)).inv.hom (power a)
    let T := TopCat.of V.analyticPoint
    let HC : ℕ → Type := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
    letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
    LinearIndependent ℂ (fun j : Fin 5 => DirectSum.of (β := fun n => HC n) (2 * j.val)
      ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val))) := by
  intro Yoh V X i P power powerU T HC
  classical
  have : Smooth X.hom := hsmooth
  have : IsProjective X.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  have : IsProper X.hom := IsProjective.isProper (f := X.hom)
  have : SmoothOfRelativeDimension 4 X.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  have : AlgebraicGeometry.IsIntegral X.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  let hgeo := analytic_manifold_orientation_fundamental_class 4 X
  have : CompactSpace (ComplexPoint X) := hgeo.1.1
  have : T2Space (ComplexPoint X) := hgeo.1.2.2.1
  let HQ : ℕ → Type := fun n =>
    T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
  let _ : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  have htop : power 4 ≠ 0 := by
    have hd := lowDegreeHodgeDimensions F hF hhom hsmooth 4 (by decide)
    have hline := lowDegreeHodgeClasses F hF hhom hsmooth 4 (by decide)
    have hpiece := hd.2
    dsimp only at hpiece hline
    rw [hpiece] at hline
    have hspan : Submodule.span ℚ {power 4} = ⊤ := by
      exact hline.symm.trans (eq_top_iff.mpr fun _ _ => trivial)
    let M := (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * 4)
    have hdim : Module.finrank ℚ M = 1 :=
      (singularCohomology_finrank_rat_eq_complex (ComplexPoint X) (E := Fin 4 → ℂ) 8).trans hd.1
    have : Nontrivial M := Module.nontrivial_of_finrank_eq_succ hdim
    obtain ⟨y, hy⟩ := exists_ne (0 : M)
    have hysp : y ∈ Submodule.span ℚ {power 4} := by rw [hspan]; trivial
    obtain ⟨q, hq⟩ := (@Submodule.mem_span_singleton ℚ M _ _ M.isModule _ _).mp hysp
    intro hz
    exact hy (hq.symm.trans ((congrArg (fun z : M => q • z) hz).trans (smul_zero q)))
  have hpow (a : Fin 5) : power a.val ≠ 0 := by
    intro hzero
    have h := (singularCohomologyCupPower T P).2.2.2.1
    have ha : DirectSum.of HQ 2 P ^ a.val = 0 := by
      exact (h a.val).symm.trans ((congrArg (DirectSum.of HQ _) hzero).trans
        (DirectSum.of HQ _).map_zero)
    have hfour := pow_eq_zero_of_le (Nat.le_of_lt_succ a.isLt) ha
    apply htop
    apply DirectSum.of_injective (β := HQ) 8
    exact ((h 4).trans hfour).trans (DirectSum.of HQ 8).map_zero.symm
  have : Smooth V.over.hom := V.smooth
  have : IsProjective V.over.hom := V.projective
  have : IsProper V.over.hom := IsProjective.isProper (f := V.over.hom)
  have : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ∞ (ComplexPoint X))
  have hfin : ∀ n : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology n) :=
    fun n => finiteDimensional_singularHomology_of_compactManifold
      𝓘(ℝ, Fin 4 → ℂ) n (ComplexPoint X)
  let u (a : Fin 5) : HC (2 * a.val) :=
    (complexCoefficients V.analyticPoint (2 * a.val)).1.1 (powerU a.val)
  have hu (a : Fin 5) : u a ≠ 0 := by
    have hj := ((complexCoefficients V.analyticPoint (2 * a.val)).2.2.2.1 hfin).2.1
    let he := (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * a.val)).symm.toLinearEquiv
    have hn : powerU a.val ≠ 0 := by
      change he (power a.val) ≠ 0
      exact he.map_ne_zero_iff.mpr (hpow a)
    intro hv
    apply hn
    have hj' : Function.Injective (complexCoefficients V.analyticPoint (2 * a.val)).1.1 := by
      rw [congrArg Prod.fst (complexCoefficients V.analyticPoint (2 * a.val)).2.1]
      exact hj
    exact hj' (hv.trans (complexCoefficients V.analyticPoint (2 * a.val)).1.1.map_zero.symm)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  have h := congrArg (DirectSum.component ℂ ℕ HC (2 * a.val)) hc
  change DirectSum.component ℂ ℕ HC (2 * a.val)
      (∑ b, c b • DirectSum.lof ℂ ℕ HC (2 * b.val) (u b)) = _ at h
  rw [map_sum, map_zero, Finset.sum_eq_single a] at h
  · simpa only [map_smul, DirectSum.component.lof_self, smul_eq_zero,
      or_iff_left (hu a)] using h
  · intro b _ hba
    have hab : 2 * b.val ≠ 2 * a.val := by
      intro heq
      exact hba (Fin.ext (by omega))
    simp [DirectSum.component.of, hab]
  · simp

/-- For a smooth cubic fourfold `X` over `ℂ` whose rational `(2,2)` classes are the multiples of
`P^2`, the space `A_X` has dimension five with basis the images of `1, P, P^2, P^3, P^4`. -/
@[blueprint "hodge_spaces_ambient"]
theorem cubicSmallQuantumHodgeSpacesAmbient
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth :
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Yoh := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Yoh.left
        isIntegral := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
        structureMap := Yoh.hom
        smooth := hsmooth
        projective := cubicHypersurface_isProjective F hF hhom hsmooth }
    letI : AlgebraicGeometry.Smooth Yoh.hom := hsmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Yoh.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Yoh.hom :=
      cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Yoh.left :=
      (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : QuasiSeparated Yoh.hom := inferInstance
    letI : QuasiSeparatedSpace Yoh.left := quasiSeparatedSpace_of_quasiSeparated Yoh.hom
    letI : ConnectedSpace Yoh.left := inferInstance
    letI : IsProper (Yoh.left ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Yoh.hom)
    letI hSmoothOver : Smooth (Yoh.left ↘ Spec (.of ℂ)) := hsmooth
    letI : IsProjective V.over.hom := V.projective
    letI : Smooth V.over.hom := V.smooth
    letI : IsProper V.over.hom := IsProjective.isProper (f := V.structureMap)
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    let i : X ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : Smooth X.hom := hsmooth
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass X i
    let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
    let powerU : ∀ a : ℕ,
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * a)).obj (Opposite.op (TopCat.of V.analyticPoint)) :=
      fun a => (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * a)).inv.hom (power a)
    let OX : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme :=
      ⟨HodgeAtoms.restrictedSerreBundle F hF hhom hsmooth,
        by
          dsimp [HodgeAtoms.restrictedSerreBundle]
          let hAmbient : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
              (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) :=
            HodgeAtoms.restrictedSerreBundle_ambientTwist_isInvertible
          exact @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
            _ _ (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) hAmbient⟩
    HodgeStructure.Pure.hodgeClasses 2 (pureHodgeStructureDegree V 2) =
        Submodule.span ℚ {powerU 2} →
      (Module.finrank ℂ (hodgeClassSpaces V).1.1 = 5) ∧
      (∃ (b : Module.Basis (Fin 5) ℂ (hodgeClassSpaces V).1.1),
        ∀ j : Fin 5, (b j).val = DirectSum.of _ (2 * j.val)
          ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val))) := by
  intro Yoh V X i P power powerU _ hHodge
  let A := (hodgeClassSpaces V).1.1
  let T := TopCat.of V.analyticPoint
  letI : AlgebraicGeometry.IsIntegral V.scheme := V.isIntegral
  let d := TopologicalSpace.dim V.scheme
  let HQ : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
  let HC : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
  letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  let j : ∀ n, HQ n →ₗ[ℚ] HC n := fun n => (complexCoefficients V.analyticPoint n).1.1
  letI : Smooth V.structureMap := V.smooth
  letI : IsProjective V.structureMap := V.projective
  letI : IsProper V.structureMap := IsProjective.isProper (f := V.structureMap)
  letI : SmoothOfRelativeDimension d V.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.structureMap)
  letI : SmoothOfRelativeDimension d V.over.hom := by
    change SmoothOfRelativeDimension d V.structureMap
    infer_instance
  letI : ChartedSpace (Fin d → ℂ) V.analyticPoint := inferInstance
  letI : SmoothOfRelativeDimension 4 Yoh.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  have hgeo := analytic_manifold_orientation_fundamental_class 4 Yoh
  letI : CompactSpace V.analyticPoint := hgeo.1.1
  letI : T2Space V.analyticPoint :=
    @AlgebraicGeometry.IsProjective.complexPoint_t2Space V.over
      (inferInstanceAs (IsProjective V.structureMap))
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ V.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ V.analyticPoint)
  let component : ∀ p q : ℕ, Submodule ℂ (HC (p + q)) := fun p q =>
    hodgeComponentULift (E := Fin d → ℂ) V.analyticPoint p q
  let diagonal : ∀ p : ℕ, Submodule ℂ (HC (2 * p)) := fun p =>
    (two_mul p).symm ▸ component p p
  have hHdg (p : ℕ) :
      HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree V p) =
        ((diagonal p).restrictScalars ℚ).comap (j (2 * p)) := by
    apply pureHodgeClass_eq_inverseImage
    simpa only [j, diagonal, component] using
      (pureHodgeStructureDegree_piece V p)
  let v : Fin 5 → DirectSum ℕ HC := fun j => DirectSum.of _ (2 * j.val)
    ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val))
  have hspan : A = Submodule.span ℂ (Set.range v) := by
    simpa only [v, A] using
      (cubicSmallQuantumHodgeSpacesAmbient_span F hF hhom hsmooth hHodge)
  have hli : LinearIndependent ℂ v := by
    simpa only [v] using cubicSmallQuantumHodgeSpacesAmbient_independent F hF hhom hsmooth
  have hv_mem : ∀ j, v j ∈ A := by
    intro j
    rw [hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  let vA : Fin 5 → A := fun j => ⟨v j, hv_mem j⟩
  have hliA : LinearIndependent ℂ vA := by
    apply LinearIndependent.of_comp (Submodule.subtype A)
    change LinearIndependent ℂ (fun j => (vA j).val)
    simpa only [vA] using hli
  have hspanA : Submodule.span ℂ (Set.range vA) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff A hv_mem).2 hspan.symm
  let b : Module.Basis (Fin 5) ℂ A :=
    Module.Basis.mk hliA (le_of_eq hspanA.symm)
  have hdim : Module.finrank ℂ A = 5 := by
    rw [Module.finrank_eq_card_basis b]
    simp
  refine ⟨hdim, ⟨b, ?_⟩⟩
  intro j
  change (b j).val = v j
  rw [Module.Basis.mk_apply]

end HodgeAtoms
