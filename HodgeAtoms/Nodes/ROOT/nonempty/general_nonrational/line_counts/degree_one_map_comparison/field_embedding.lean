module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.hyperplane_kronecker_chern
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant.field_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Power
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_embedding.irreducible_genus_zero_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_embedding.projective_line_degree_one_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_embedding.projective_line_degree_one_linear_forms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.field_linear_forms
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.MvPolynomial.Invertible
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Sigma.Interval
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.TensorAlgebra.Basis
import Mathlib.Order.CompletePartialOrder
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Oka.AlgebraicGeometry.Modules.AffineVanishing
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An irreducible field-valued degree-one stable map is an embedded projective line. -/
@[blueprint "degree_one_stable_map_field_embedding"]
theorem degreeOneStableMapFieldEmbedding
    (N : ℕ) (V : SmoothProjectiveComplexVariety)
    (i : V.over ⟶ (standardProjectiveO1 N).1) [AlgebraicGeometry.IsClosedImmersion i.left]
    (UXX : (schemePower V.over 2).left.Opens) :
    let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint V.over)
    let HQ : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let P : HC 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ Ttop).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Ttop).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ Ttop).1).hom).hom
        (hyperplaneClass V.over i : HQ 2)
    let degOne (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        Prop :=
      (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint V.over) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) = 1
    let X2 := schemePower V.over 2
    let X2Stack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack X2.left, schemeStackMap X2.hom⟩
    let UXXStack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩
    let openMapXX : StackOver.Hom UXXStack X2Stack :=
      StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun T a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)
    let M (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver (Spec (CommRingCat.of ℂ)) :=
      stableMapDMRealization V 2 β
    let ev (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver.Hom (M β) X2Stack :=
      evaluationProductMorphism V 2 β
    let U (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver (Spec (CommRingCat.of ℂ)) :=
      StackOver.twoFibreProduct (ev β) openMapXX
    (∀ β (_ : degOne β) (K : Type) [Field K]
      (u : (U β).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let f := u.fst.1.fiber.obj.of.obj
      IrreducibleSpace f.curve.total →
      ∃ e : f.curve.total ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
        e.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) =
          f.curve.toBase ≫ eqToHom u.fst.2 ∧
        AlgebraicGeometry.IsClosedImmersion f.map ∧
        Nonempty
          ((Scheme.Modules.pullback
              (e.inv ≫ f.map ≫ pullback.fst V.structureMap u.fst.1.base.hom ≫ i.left)).obj
            (standardProjectiveO1 N).2.obj ≅
            Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)) := by
  intro Ttop HQ HC P degOne X2 X2Stack UXXStack openMapXX M ev U β hβ K _ u f hIrr
  have hu : u.fst.1.base.left = Spec (CommRingCat.of K) := u.fst.2
  let eBase : u.fst.1.base.left ≅ Spec (CommRingCat.of K) := eqToIso hu
  let C : Scheme.{0} := f.curve.total
  let π : C ⟶ Spec (CommRingCat.of K) := f.curve.toBase ≫ eBase.hom
  let _ : C.Over (Spec (CommRingCat.of K)) := ⟨π⟩
  let H : TauCeti.AlgebraicGeometry.InvertibleSheaf V.over.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
  let gV : C ⟶ V.over.left := f.map ≫ pullback.fst V.structureMap u.fst.1.base.hom
  let gP : C ⟶ (standardProjectiveO1 N).1.left := gV ≫ i.left
  -- Stage 1: degOne β -> fiber Euler degree of H is 1 on all geometric fibers and over K.
  have hDegOne :
      ∀ (K' : Type) [Field K'] [IsAlgClosed K'] (s : Spec (CommRingCat.of K') ⟶ u.fst.1.base.left),
        HilbertGraph.fiberEulerDegree f.curve.toBase gV H K' s = 1 := by
    let _ : SecondCountableTopology (ComplexPoint V.over) :=
      ComplexPoint.secondCountableTopology V.over
    let _ : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
    let _ : Smooth V.over.hom := V.smooth
    let _ : IsProjective V.over.hom := V.projective
    have hHyper :=
      HodgeAtoms.hyperplaneClass_kronecker_eq_chern_pairing V.over (TopologicalSpace.dim V.scheme)
        i β
    have hPairInt :
        (Ttop.integralKronecker 2
          ((Ttop.integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ Ttop 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass V.over (TopologicalSpace.dim V.scheme) H))))
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β) = 1 := by
      have hCast :
          (((Ttop.integralKronecker 2
            ((Ttop.integralCohomologyEquiv 2).symm
              ((HodgeAtoms.cochainModelComparison ℤ Ttop 2).hom
                (HodgeAtoms.algebraicLineBundleFirstChernClass V.over (TopologicalSpace.dim V.scheme) H))))
            (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β) : ℤ) : ℂ) = 1 := by
        simpa [Ttop, P, degOne, H] using hHyper.symm.trans hβ
      exact_mod_cast hCast
    have hSing :
        (Ttop.singularKronecker ℤ 2
          ((HodgeAtoms.cochainModelComparison ℤ Ttop 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass V.over (TopologicalSpace.dim V.scheme)
              H))).hom
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β) = 1 := by
      rw [← HodgeAtoms.IntegralKronecker.pairing_eq_singularKronecker]
      exact hPairInt
    have hNum :=
      HilbertGraph.homologicalDegreeComponent_numerical.{0} V 2 β N i u.fst.1.base u.fst.1.fiber
    intro K' _ _ s
    have hs := hNum K' s
    simpa [Ttop, H, gV, f, hSing] using hs
  have hProper : IsProper π := by
    have _ : IsProper f.curve.toBase := f.curve.prestableFamily.toIsProper
    dsimp [π]
    infer_instance
  have hEulerK :
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gP).obj (standardProjectiveO1 N).2) = 1 := by
    let Kbar := AlgebraicClosure K
    let φ : CommRingCat.of K ⟶ CommRingCat.of Kbar := CommRingCat.ofHom (algebraMap K Kbar)
    let sK : Spec (CommRingCat.of K) ⟶ u.fst.1.base.left := eBase.inv
    have _ : IsProper f.curve.toBase := f.curve.prestableFamily.toIsProper
    have hExt :
        HilbertGraph.fiberEulerDegree f.curve.toBase gV H K sK = 1 := by
      rw [← HilbertGraph.fiberEulerDegree_fieldExtension f.curve.toBase gV H φ sK]
      exact hDegOne Kbar (Spec.map φ ≫ sK)
    have hPull :
        HilbertGraph.fiberEulerDegree f.curve.toBase gV H K sK =
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gP).obj
              (standardProjectiveO1 N).2) := by
      let _ : (pullback f.curve.toBase sK).Over (Spec (CommRingCat.of K)) :=
        ⟨pullback.snd f.curve.toBase sK⟩
      have _ : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace π
      have _ : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated π
      have hSq : IsPullback (pullback.fst f.curve.toBase sK)
          (pullback f.curve.toBase sK ↘ Spec (CommRingCat.of K))
          (C ↘ Spec (CommRingCat.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
        have hId : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K)) := by
          change Spec.map (𝟙 (CommRingCat.of K)) = 𝟙 _
          exact Spec.map_id _
        rw [hId]
        have hpb := IsPullback.of_hasPullback f.curve.toBase sK
        refine IsPullback.of_iso hpb (Iso.refl _) (Iso.refl _) (Iso.refl _) eBase ?_ ?_ ?_ ?_
        · simp
        · simp; rfl
        · simp; rfl
        · simp [sK]
      have hcomp :
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (pullback.fst f.curve.toBase sK ≫ gV)).obj H).obj ≅
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (pullback.fst f.curve.toBase sK)).obj
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gP).obj
              (standardProjectiveO1 N).2)).obj := by
        dsimp [H, gP]
        exact ((Scheme.Modules.pullbackComp (pullback.fst f.curve.toBase sK) gV).app _).symm ≪≫
          (Scheme.Modules.pullback (pullback.fst f.curve.toBase sK)).mapIso
            ((Scheme.Modules.pullbackComp gV i.left).app _)
      exact (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr K hcomp).trans
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_pullback hSq
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gP).obj (standardProjectiveO1 N).2))
    exact hPull.symm.trans hExt
  -- Stage 2: Smooth π, H¹(C, O_C) = 0, and e : C ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) over Spec K.
  have hPrestable : TauCeti.AlgebraicGeometry.PrestableFamily π := by
    have hSq : IsPullback (𝟙 C) π f.curve.toBase eBase.inv := by
      refine IsPullback.of_horiz_isIso ⟨by simp [π]⟩
    exact MorphismProperty.of_isPullback hSq f.curve.prestableFamily
  have hH1 : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) := by
    let Kbar := AlgebraicClosure K
    let φ : CommRingCat.of K ⟶ CommRingCat.of Kbar := CommRingCat.ofHom (algebraMap K Kbar)
    let sK : Spec (CommRingCat.of K) ⟶ u.fst.1.base.left := eBase.inv
    let sKbar : Spec (CommRingCat.of Kbar) ⟶ u.fst.1.base.left := Spec.map φ ≫ sK
    have hGenBar : Subsingleton
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (SheafOfModules.unit (pullback f.curve.toBase sKbar).ringCatSheaf) 1) :=
      u.fst.1.fiber.obj.of.property Kbar sKbar
    let _ : (pullback f.curve.toBase sKbar).Over (Spec (CommRingCat.of Kbar)) :=
      ⟨pullback.snd f.curve.toBase sKbar⟩
    have _ : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace π
    have _ : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated π
    have hSq : IsPullback (pullback.fst f.curve.toBase sKbar)
        (pullback f.curve.toBase sKbar ↘ Spec (CommRingCat.of Kbar))
        (C ↘ Spec (CommRingCat.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K Kbar))) := by
      have hpb := IsPullback.of_hasPullback f.curve.toBase sKbar
      refine IsPullback.of_iso hpb (Iso.refl _) (Iso.refl _) (Iso.refl _) eBase ?_ ?_ ?_ ?_
      · simp
      · simp; rfl
      · simp; rfl
      · simp [sKbar, sK, φ]
    have hBij := TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange hSq
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1
    have hPullTriv :
        (Scheme.Modules.pullback (pullback.fst f.curve.toBase sKbar)).obj
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj ≅
          SheafOfModules.unit (pullback f.curve.toBase sKbar).ringCatSheaf :=
      (Scheme.Modules.pullback (pullback.fst f.curve.toBase sKbar)).mapIso
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit C) ≪≫
        Scheme.Modules.pullbackObjUnitIso (pullback.fst f.curve.toBase sKbar)
    have hSubPull : Subsingleton
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback (pullback.fst f.curve.toBase sKbar)).obj
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj) 1) :=
      @Equiv.subsingleton _ _
        ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor
            (pullback f.curve.toBase sKbar) 1).mapIso
          hPullTriv).addCommGroupIsoToAddEquiv.toEquiv hGenBar
    have hSubTens : Subsingleton
        (TensorProduct K Kbar
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1)) :=
      Function.Injective.subsingleton hBij.1
    refine ⟨fun x y => ?_⟩
    have hxy : (1 : Kbar) ⊗ₜ[K] x = (1 : Kbar) ⊗ₜ[K] y := Subsingleton.elim _ _
    have hinj : Function.Injective
        (LinearMap.rTensor
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1)
          (Algebra.linearMap K Kbar)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap K Kbar).injective
    have h1 : (1 : K) ⊗ₜ[K] x = (1 : K) ⊗ₜ[K] y := hinj (by simpa using hxy)
    have h2 := congrArg (TensorProduct.lid K _) h1
    simpa using h2
  let baseK : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ) := eBase.inv ≫ u.fst.1.base.hom
  let φCK : ℂ →+* K :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ baseK.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom
  let _ : Algebra ℂ K := φCK.toAlgebra
  have hBaseK : baseK = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
    have _ : IsIso (Spec (CommRingCat.of ℂ)).toSpecΓ := by
      rw [← SpecMap_ΓSpecIso_hom]
      infer_instance
    rw [← cancel_mono (Spec (CommRingCat.of ℂ)).toSpecΓ, Scheme.toSpecΓ_naturality,
      Scheme.toSpecΓ_naturality]
    congr 2
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ K))
    have happ : (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
          CommRingCat.ofHom (algebraMap ℂ K) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
      rw [← Iso.inv_comp_eq, ← hnat]
    rw [happ]
    change baseK.appTop = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ baseK.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv
    simp [Category.assoc]
  have hSmooth : Smooth π := by
    have _ : TauCeti.AlgebraicGeometry.PrestableFamily π := hPrestable
    have _ : IrreducibleSpace C := hIrr
    have hGenus : Stack.GenusZero π := by
      intro K' _ _ s
      let s' : Spec (CommRingCat.of K') ⟶ u.fst.1.base.left := s ≫ eBase.inv
      have hGen' : Subsingleton
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (SheafOfModules.unit (pullback f.curve.toBase s').ringCatSheaf) 1) :=
        u.fst.1.fiber.obj.of.property K' s'
      have hSq' : IsPullback (pullback.fst f.curve.toBase s') (pullback.snd f.curve.toBase s') π s := by
        have hpb := IsPullback.of_hasPullback f.curve.toBase s'
        refine IsPullback.of_iso hpb (Iso.refl _) (Iso.refl _) (Iso.refl _) eBase ?_ ?_ ?_ ?_
        · simp
        · simp
        · simp [π]
        · simp [s']
      let D' : Scheme.{0} := pullback f.curve.toBase s'
      let ePB : D' ≅ pullback π s := hSq'.isoPullback
      let _ : D'.Over (Spec (CommRingCat.of K')) :=
        ⟨pullback.snd f.curve.toBase s'⟩
      let _ : (pullback π s).Over (Spec (CommRingCat.of K')) :=
        ⟨pullback.snd π s⟩
      have _ : IsProper (pullback.snd f.curve.toBase s') :=
        (TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd f.curve.toBase s').toIsProper
      have _ : CompactSpace D' :=
        QuasiCompact.compactSpace_of_compactSpace (pullback.snd f.curve.toBase s')
      have _ : QuasiSeparatedSpace D' :=
        quasiSeparatedSpace_of_quasiSeparated (pullback.snd f.curve.toBase s')
      have hSqPB : IsPullback ePB.inv
          (pullback π s ↘ Spec (CommRingCat.of K'))
          (D' ↘ Spec (CommRingCat.of K'))
          (Spec.map (CommRingCat.ofHom (algebraMap K' K'))) := by
        have hId : Spec.map (CommRingCat.ofHom (algebraMap K' K')) = 𝟙 (Spec (CommRingCat.of K')) := by
          change Spec.map (𝟙 (CommRingCat.of K')) = 𝟙 _
          exact Spec.map_id _
        rw [hId]
        refine IsPullback.of_horiz_isIso ⟨?_⟩
        rw [Category.comp_id]
        change ePB.inv ≫ pullback.snd f.curve.toBase s' = pullback.snd π s
        rw [← hSq'.isoPullback_hom_snd, Iso.inv_hom_id_assoc]
      have hBij := TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange hSqPB
        (SheafOfModules.unit D'.ringCatSheaf) 1
      have hSubPull : Subsingleton
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            ((Scheme.Modules.pullback ePB.inv).obj
              (SheafOfModules.unit D'.ringCatSheaf)) 1) := by
        refine ⟨fun x y => ?_⟩
        obtain ⟨a, rfl⟩ := hBij.2 x
        obtain ⟨b, rfl⟩ := hBij.2 y
        congr 1
        have ha : a = 0 := by
          induction a with
          | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
          | add u v hu hv => rw [hu, hv, add_zero]
        have hb : b = 0 := by
          induction b with
          | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
          | add u v hu hv => rw [hu, hv, add_zero]
        exact ha.trans hb.symm
      exact @Equiv.subsingleton _ _
        ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor (pullback π s) 1).mapIso
          (Scheme.Modules.pullbackObjUnitIso ePB.inv)).symm.addCommGroupIsoToAddEquiv.toEquiv
        hSubPull
    let s₀ : Spec (CommRingCat.of K) ⟶ C := eBase.inv ≫ f.curve.marking 0
    have hs₀ : s₀ ≫ π = 𝟙 (Spec (CommRingCat.of K)) := by
      dsimp only [s₀, π]
      rw [Category.assoc, f.curve.marking_comp_toBase_assoc, Iso.inv_hom_id]
    have hs₀Smooth : Set.range s₀ ⊆ π.smoothLocus := by
      have _ : LocallyOfFinitePresentation π :=
        hPrestable.atWorstNodalOfRelativeDimensionOne.syntomic.locallyOfFinitePresentation
      have hSmoothLocus : π.smoothLocus = f.curve.toBase.smoothLocus := by
        have hAux : ∀ {S₁ S₂ : Scheme.{0}} (h : S₁ = S₂) (g : C ⟶ S₁)
            [LocallyOfFinitePresentation g] [LocallyOfFinitePresentation (g ≫ eqToHom h)],
            (g ≫ eqToHom h).smoothLocus = g.smoothLocus := by
          rintro S _ rfl g _ _
          simp
        exact hAux hu f.curve.toBase
      rw [hSmoothLocus]
      rintro x ⟨t, rfl⟩
      exact f.curve.range_marking_subset_smoothLocus 0 ⟨eBase.inv t, rfl⟩
    exact irreducibleGenusZeroPrestableSmooth K C π hGenus s₀ hs₀ hs₀Smooth
  have hIsoPL :
      ∃ e₀ : C ≅ TauCeti.AlgebraicGeometry.projectiveLine K,
        e₀.hom.IsOver (Spec (CommRingCat.of K)) := by
    have _ : IsProper (C ↘ Spec (CommRingCat.of K)) := hProper
    have _ : Smooth (C ↘ Spec (CommRingCat.of K)) := hSmooth
    have _ : IrreducibleSpace C := hIrr
    have _ : ∀ x : C, IsDomain (C.presheaf.stalk x) := fun x => isDomain_stalk_of_smooth π x
    have _ : AlgebraicGeometry.IsReduced C := isReduced_of_isReduced_stalk C
    have _ : AlgebraicGeometry.IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced C
    have _ : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 (C ↘ Spec (CommRingCat.of K)) :=
      hPrestable.atWorstNodalOfRelativeDimensionOne.syntomic
    have _ : TauCeti.AlgebraicGeometry.PureRelativeDimension 1 (C ↘ Spec (CommRingCat.of K)) :=
      inferInstance
    have _ : SmoothOfRelativeDimension 1 (C ↘ Spec (CommRingCat.of K)) :=
      (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).2
        ⟨hSmooth, inferInstance⟩
    have _ := Scheme.IsCurveOver.of_smooth K C
    have _ := TauCeti.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth (X := C) K
    let s₀ : Spec (CommRingCat.of K) ⟶ C := eBase.inv ≫ f.curve.marking 0
    have hs₀ : s₀ ≫ (C ↘ Spec (CommRingCat.of K)) = 𝟙 (Spec (CommRingCat.of K)) := by
      dsimp only [s₀]
      change (eBase.inv ≫ f.curve.marking 0) ≫ (f.curve.toBase ≫ eBase.hom) = 𝟙 _
      rw [Category.assoc, f.curve.marking_comp_toBase_assoc, Iso.inv_hom_id]
    exact C.exists_iso_projectiveLine_of_genus_eq_zero_of_section
      (k := K) Module.finrank_zero_of_subsingleton hs₀
  rcases hIsoPL with ⟨e₀, he₀⟩
  let b := basisProjComparison K (Fin 2 → K) (Fin 2) (Pi.basisFun K (Fin 2))
  let e : C ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) := e₀ ≪≫ b.symm
  have hb : b.hom ≫ (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) := by
    change (basisProjComparison K (Fin 2 → K) (Fin 2) (Pi.basisFun K (Fin 2))).hom ≫
      TauCeti.SymmetricAlgebra.projToSpec K (Fin 2 → K) = _
    let E := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2))
    let fE : TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin 2) K :=
      ⟨E.toRingEquiv.toRingHom, fun h =>
        (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Fin 2 → K)
          (Pi.basisFun K (Fin 2)) _ _).2 h⟩
    have hsurj : Function.Surjective fE := E.surjective
    have hmap : (basisProjComparison K (Fin 2 → K) (Fin 2) (Pi.basisFun K (Fin 2))).hom =
        Proj.map fE (HomogeneousIdeal.irrelevant_le_map_of_surjective fE hsurj) :=
      Proj.mapIso_hom fE _ _ _
    rw [hmap, TauCeti.SymmetricAlgebra.projToSpec_def,
      AlgebraicGeometry.Proj.map_toSpecZero_assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg (fun φ => Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom φ))
      (RingHom.ext fun r => Subtype.ext ?_)
    exact E.commutes r
  have he :
      e.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) = π := by
    have hcomp := he₀.comp_over
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hb, Iso.inv_hom_id_assoc]
    exact hcomp
  -- Stage 3: Pullback of O_{P^N}(1) along e.inv ≫ gP is isomorphic to O_{P^1}(1).
  have hTwist : Nonempty
      ((Scheme.Modules.pullback (e.inv ≫ gP)).obj (standardProjectiveO1 N).2.obj ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) := by
    let L₀ : TauCeti.AlgebraicGeometry.InvertibleSheaf (TauCeti.AlgebraicGeometry.projectiveLine K) :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (e₀.inv ≫ gP)).obj
        (standardProjectiveO1 N).2
    have hL₀Deg : L₀.eulerDegree K = 1 := by
      have _ : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace π
      have _ : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated π
      have hSq : IsPullback e₀.inv
          (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (CommRingCat.of K))
          (C ↘ Spec (CommRingCat.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
        have hId : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K)) := by
          change Spec.map (𝟙 (CommRingCat.of K)) = 𝟙 _
          exact Spec.map_id _
        rw [hId]
        refine IsPullback.of_horiz_isIso ⟨?_⟩
        rw [Category.comp_id]
        have hcomp := he₀.comp_over
        rw [← hcomp, Iso.inv_hom_id_assoc]
      have hcomp : L₀.obj ≅
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e₀.inv).obj
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gP).obj
              (standardProjectiveO1 N).2)).obj := by
        dsimp [L₀]
        exact ((Scheme.Modules.pullbackComp e₀.inv gP).app _).symm
      exact (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr K hcomp).trans
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_pullback hSq
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gP).obj
            (standardProjectiveO1 N).2)).trans hEulerK)
    obtain ⟨α₀⟩ :=
      (TauCeti.AlgebraicGeometry.projectiveLine.nonempty_iso_twistingSheaf_iff K L₀ 1).2 hL₀Deg
    let E := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2))
    let fE : TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin 2) K :=
      ⟨E.toRingEquiv.toRingHom, fun h =>
        (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Fin 2 → K)
          (Pi.basisFun K (Fin 2)) _ _).2 h⟩
    have hsurj : Function.Surjective fE := E.surjective
    have hmap : b.hom =
        Proj.map fE (HomogeneousIdeal.irrelevant_le_map_of_surjective fE hsurj) :=
      Proj.mapIso_hom fE _ _ _
    have hPullTwist :
        (Scheme.Modules.pullback b.hom).obj
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1) ≅
          Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1 := by
      rw [hmap]
      exact Proj.pullbackTwistingSheafIso fE _
        (fun j : Fin 2 => TauCeti.AlgebraicGeometry.projectiveLine.coord K j)
        (fun j => TauCeti.AlgebraicGeometry.projectiveLine.coord_mem K j)
        (TauCeti.AlgebraicGeometry.projectiveLine.iSup_basicOpen_coord_eq_top K) 1
    refine ⟨?_⟩
    have heinv : e.inv ≫ gP = b.hom ≫ (e₀.inv ≫ gP) := by
      simp [e, Category.assoc]
    rw [heinv]
    exact ((Scheme.Modules.pullbackComp b.hom (e₀.inv ≫ gP)).app _).symm ≪≫
      (Scheme.Modules.pullback b.hom).mapIso α₀ ≪≫ hPullTwist
  -- Stage 4: IsClosedImmersion f.map.
  have hClosed : AlgebraicGeometry.IsClosedImmersion f.map := by
    let 𝒜C := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let 𝒜K := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K
    let ℬK := MvPolynomial.homogeneousSubmodule (Fin 2) K
    let fCKAlg : MvPolynomial (Fin (N + 1)) ℂ →+* MvPolynomial (Fin (N + 1)) K :=
      MvPolynomial.map (algebraMap ℂ K)
    let fCK : 𝒜C →+*ᵍ 𝒜K :=
      { toRingHom := fCKAlg
        map_mem := fun {n p} hp => by
          rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
          exact MvPolynomial.IsHomogeneous.map hp (algebraMap ℂ K) }
    have hfCKR : ∀ c : ℂ, fCK (algebraMap ℂ (MvPolynomial (Fin (N + 1)) ℂ) c) =
        algebraMap ℂ (MvPolynomial (Fin (N + 1)) K) c := fun c => by
      change MvPolynomial.map (algebraMap ℂ K) (MvPolynomial.C c) =
        MvPolynomial.C (algebraMap ℂ K c)
      exact MvPolynomial.map_C _ _
    let fCKHom : MvPolynomial (Fin (N + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (N + 1)) K :=
      { fCK.toRingHom with commutes' := hfCKR }
    have hBC : IsBaseChange K fCKHom.toLinearMap := by
      let toPoly : TensorProduct ℂ K (MvPolynomial (Fin (N + 1)) ℂ) →ₐ[K]
          MvPolynomial (Fin (N + 1)) K :=
        Algebra.TensorProduct.lift (Algebra.ofId K (MvPolynomial (Fin (N + 1)) K))
          fCKHom (fun _ _ => Commute.all _ _)
      let fromPoly : MvPolynomial (Fin (N + 1)) K →ₐ[K]
          TensorProduct ℂ K (MvPolynomial (Fin (N + 1)) ℂ) :=
        MvPolynomial.aeval (fun j : Fin (N + 1) =>
          (1 : K) ⊗ₜ[ℂ] (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) ℂ))
      let ePoly : TensorProduct ℂ K (MvPolynomial (Fin (N + 1)) ℂ) ≃ₗ[K]
          MvPolynomial (Fin (N + 1)) K :=
        LinearEquiv.ofLinearMap toPoly.toLinearMap fromPoly.toLinearMap
          (by
            apply LinearMap.ext
            intro p
            change toPoly (fromPoly p) = p
            exact AlgHom.congr_fun
              (show toPoly.comp fromPoly = AlgHom.id K _ from
                MvPolynomial.algHom_ext fun j => by simp [toPoly, fromPoly, fCK, fCKHom, fCKAlg]) p)
          (by
            have hcomp : (fromPoly.comp toPoly).restrictScalars ℂ =
                (AlgHom.id K _).restrictScalars ℂ := by
              apply Algebra.TensorProduct.ext
              · ext c; simp [toPoly, fromPoly]
              · apply MvPolynomial.algHom_ext
                intro j; simp [toPoly, fromPoly, fCK, fCKHom, fCKAlg]
            apply LinearMap.ext
            intro x
            exact AlgHom.congr_fun hcomp x)
      refine IsBaseChange.of_equiv ePoly fun p => ?_
      simp [ePoly, toPoly]
    have hIrrelCK : HomogeneousIdeal.irrelevant 𝒜K ≤ (HomogeneousIdeal.irrelevant 𝒜C).map fCK :=
      HomogeneousIdeal.irrelevant_le_map_of_isBaseChange 𝒜C fCK hfCKR hBC
    have hProjPB : IsPullback (Proj.map fCK hIrrelCK) (Proj.toSpecCoeff 𝒜K) (Proj.toSpecCoeff 𝒜C)
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) :=
      Proj.isPullback_map_of_isBaseChange 𝒜C fCK hfCKR hBC
    have hStdHom : (standardProjectiveO1 N).1.hom = Proj.toSpecCoeff 𝒜C := rfl
    have hProjPB' : IsPullback (Proj.map fCK hIrrelCK) (Proj.toSpecCoeff 𝒜K)
        (standardProjectiveO1 N).1.hom baseK := by
      rwa [hStdHom, hBaseK]
    let iK : pullback V.structureMap u.fst.1.base.hom ⟶ Proj 𝒜K :=
      hProjPB'.lift (pullback.fst V.structureMap u.fst.1.base.hom ≫ i.left)
        (pullback.snd V.structureMap u.fst.1.base.hom ≫ eBase.hom) (by
          calc (pullback.fst V.structureMap u.fst.1.base.hom ≫ i.left) ≫ (standardProjectiveO1 N).1.hom
              = pullback.fst V.structureMap u.fst.1.base.hom ≫ (i.left ≫ (standardProjectiveO1 N).1.hom) :=
                Category.assoc _ _ _
            _ = pullback.fst V.structureMap u.fst.1.base.hom ≫ V.structureMap := by
                rw [i.w]; rfl
            _ = pullback.snd V.structureMap u.fst.1.base.hom ≫ u.fst.1.base.hom :=
                pullback.condition
            _ = (pullback.snd V.structureMap u.fst.1.base.hom ≫ eBase.hom) ≫ baseK := by
                simp [baseK])
    have hiKFst : iK ≫ Proj.map fCK hIrrelCK =
        pullback.fst V.structureMap u.fst.1.base.hom ≫ i.left := hProjPB'.lift_fst _ _ _
    have hiKSnd : iK ≫ Proj.toSpecCoeff 𝒜K =
        pullback.snd V.structureMap u.fst.1.base.hom ≫ eBase.hom := hProjPB'.lift_snd _ _ _
    have hiKClosed : AlgebraicGeometry.IsClosedImmersion iK := by
      have hVK : IsPullback (pullback.fst V.structureMap u.fst.1.base.hom)
          (pullback.snd V.structureMap u.fst.1.base.hom ≫ eBase.hom)
          V.structureMap baseK := by
        have hpb := IsPullback.of_hasPullback V.structureMap u.fst.1.base.hom
        refine IsPullback.of_iso hpb (Iso.refl _) (Iso.refl _) eBase (Iso.refl _) ?_ ?_ ?_ ?_
        · simp
        · simp
        · simp
        · simp [baseK]
      have hSqI : IsPullback (pullback.fst V.structureMap u.fst.1.base.hom) iK
          i.left (Proj.map fCK hIrrelCK) :=
        IsPullback.of_bot (by rw [hiKSnd, i.w]; exact hVK) hiKFst.symm hProjPB'
      exact MorphismProperty.of_isPullback hSqI inferInstance
    let q : Proj ℬK ⟶ Proj 𝒜C := e.inv ≫ gP
    let h0 : Proj ℬK ⟶ Proj 𝒜K := e.inv ≫ f.map ≫ iK
    have h0Over : h0 ≫ Proj.toSpecCoeff 𝒜K = Proj.toSpecCoeff ℬK := by
      dsimp only [h0]
      rw [Category.assoc, Category.assoc, hiKSnd, ← Category.assoc f.map, f.w]
      change e.inv ≫ π = Proj.toSpecCoeff ℬK
      rw [← he, Iso.inv_hom_id_assoc, Proj.toSpecCoeff_def]
    have h0Comp : h0 ≫ Proj.map fCK hIrrelCK = q := by
      dsimp only [h0, q, gP, gV]
      rw [Category.assoc, Category.assoc, hiKFst, Category.assoc]
      rfl
    have hq : q ≫ Proj.toSpecCoeff 𝒜C =
        Proj.toSpecCoeff ℬK ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
      calc
        q ≫ Proj.toSpecCoeff 𝒜C
            = (h0 ≫ Proj.map fCK hIrrelCK) ≫ Proj.toSpecCoeff 𝒜C := by rw [h0Comp]
        _ = h0 ≫ (Proj.map fCK hIrrelCK ≫ Proj.toSpecCoeff 𝒜C) := by
              rw [Category.assoc]
        _ = h0 ≫ (Proj.toSpecCoeff 𝒜K ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) := by
              rw [hProjPB.w]
        _ = (h0 ≫ Proj.toSpecCoeff 𝒜K) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
              simp only [Category.assoc, h0]
        _ = Proj.toSpecCoeff ℬK ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
              rw [h0Over]
    have hTwistq : Nonempty
        ((Scheme.Modules.pullback q).obj (Proj.twistingSheaf 𝒜C 1) ≅
          Proj.twistingSheaf ℬK 1) := by
      have h1 : (standardProjectiveO1 N).2.obj =
          Proj.twistingSheaf 𝒜C 1 := by
        simpa [𝒜C] using standardProjectiveO1_snd_obj N
      have hq_eq : q = e.inv ≫ gP := rfl
      exact hq_eq.symm ▸ (h1 ▸ hTwist)
    obtain ⟨h, hOver, hProj, hTwistH⟩ :=
      exists_projLift_of_field_map K N q hq hTwistq
    have hfCK_eq : fCK = Proj.gradedMap (σ := Fin (N + 1)) ℂ K := by
      apply GradedRingHom.ext
      intro x
      rfl
    have hProj_eq_fCK : Proj.projMap (Fin (N + 1)) ℂ K =
        Proj.map fCK hIrrelCK := by
      change Proj.map (Proj.gradedMap (σ := Fin (N + 1)) ℂ K)
        (Proj.irrelevant_le_map_gradedMap (Fin (N + 1)) ℂ K) = _
      exact Proj.map_congr hfCK_eq.symm
        (Proj.irrelevant_le_map_gradedMap (Fin (N + 1)) ℂ K) hIrrelCK
    have hProj_fCK : h ≫ Proj.map fCK hIrrelCK = q := by
      rw [← hProj_eq_fCK]
      exact hProj
    have h0Proj_fCK : h0 ≫ Proj.map fCK hIrrelCK = q := h0Comp
    have h_eq_h0 : h = h0 := by
      apply hProjPB'.hom_ext
      · exact hProj_fCK.trans h0Proj_fCK.symm
      · exact hOver.trans h0Over.symm
    have hClosedH : AlgebraicGeometry.IsClosedImmersion h :=
      projectiveLineDegreeOneClosedImmersion K N h hOver hTwistH
    have _ : AlgebraicGeometry.IsClosedImmersion (f.map ≫ iK) := by
      have heq : e.hom ≫ h0 = f.map ≫ iK := by
        dsimp only [h0]
        calc
          e.hom ≫ (e.inv ≫ f.map ≫ iK)
              = (e.hom ≫ e.inv) ≫ (f.map ≫ iK) := by
                  simp only [Category.assoc]
          _ = f.map ≫ iK := by rw [Iso.hom_inv_id, Category.id_comp]
      have : f.map ≫ iK = e.hom ≫ h := by
        rw [h_eq_h0, heq]
      rw [this]
      haveI : AlgebraicGeometry.IsClosedImmersion h := hClosedH
      exact IsClosedImmersion.comp e.hom h
    exact IsClosedImmersion.of_comp_isClosedImmersion f.map iK
  refine ⟨e, he, hClosed, ?_⟩
  simpa only [gP, gV, Category.assoc] using hTwist

end HodgeAtoms
