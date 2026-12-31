module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.induced_pullback_naturality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.integer_cohomology_pullback_ext_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.complex_point_disjoint_open_cover_homeomorph
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison
import Hironaka.Manifold.DisjointUnion.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.Topology.Instances.ENat
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Algebra.Homology.Bifunctor.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.PathComponent

/-!
# Helper lemmas for the analytic pullback Chern class theorem and its global gluing step
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Naturality of the composite `integralCoefficientMap ∘ cochainModelComparison ℤ` in every
degree `n` along any continuous map between topological spaces. -/
theorem integralCoefficientMap_cochainModelComparison_natural (n : ℕ)
    {A B : TopCat.{0}} (g : A ⟶ B)
    (a : AlgebraicTopology.Singular.Cohomology ℤ B n) :
    (integralCoefficientMap A n).hom
        ((cochainModelComparison ℤ A n).hom
          (AlgebraicTopology.Singular.cohomologyMap ℤ n g a)) =
      ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) g n)).hom
        ((integralCoefficientMap B n).hom
          ((cochainModelComparison ℤ B n).hom a)) := by
  rw [integralCochainModelComparison_naturality n g a]
  have uliftNat : ∀ (K : Type) [CommRing K] {A' B' : TopCat.{0}} (g' : A' ⟶ B'),
      TopCat.singularCochainComplexMap (R := ModuleCat.of K (ULift.{0} K)) (k := K)
          (M := ModuleCat.of K (ULift.{0} K)) g' ≫ (HodgeAtoms.singularCochainULiftIso K A').1.hom =
        (HodgeAtoms.singularCochainULiftIso K B').1.hom ≫
          TopCat.singularCochainComplexMap (R := ModuleCat.of K K) (k := K)
            (M := ModuleCat.of K K) g' := by
    intro K _ A' B' g'
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change ((HodgeAtoms.singularCochainULiftIso K A').1.hom.f n).hom
        ((SSet.chainComplexMap (TopCat.toSSet.map g') (ModuleCat.of K (ULift.{0} K))).f n ≫ c) =
      (SSet.chainComplexMap (TopCat.toSSet.map g') (ModuleCat.of K K)).f n ≫
        ((HodgeAtoms.singularCochainULiftIso K B').1.hom.f n).hom c
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have h1 := (HodgeAtoms.singularCochainULiftIso K A').2 n
      ((SSet.chainComplexMap (TopCat.toSSet.map g') (ModuleCat.of K (ULift.{0} K))).f n ≫ c) σ
    have h2 := (HodgeAtoms.singularCochainULiftIso K B').2 n c ((TopCat.toSSet.map g').app _ σ)
    change (SSet.ιChainComplex (R := ModuleCat.of K K) (TopCat.toSSet.obj A') σ ≫
        ((HodgeAtoms.singularCochainULiftIso K A').1.hom.f n).hom
          ((SSet.chainComplexMap (TopCat.toSSet.map g') (ModuleCat.of K (ULift.{0} K))).f n ≫ c)).hom 1 =
      (SSet.ιChainComplex (R := ModuleCat.of K K) (TopCat.toSSet.obj A') σ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map g') (ModuleCat.of K K)).f n ≫
          ((HodgeAtoms.singularCochainULiftIso K B').1.hom.f n).hom c).hom 1
    rw [h1]
    erw [SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc]
    exact h2.symm
  let res := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
  let rH := res.mapHomologicalComplex (ComplexShape.up ℕ)
  let EZ := HodgeAtoms.singularCochainULiftIso ℤ
  let EQ := HodgeAtoms.singularCochainULiftIso ℚ
  let G := HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℚ)
  have hZ : TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) g ≫ (EZ A).1.inv =
      (EZ B).1.inv ≫ TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g := by
    rw [Iso.comp_inv_eq, Category.assoc, uliftNat ℤ g, Iso.inv_hom_id_assoc]
  have hG := (HodgeAtoms.singularCoefficientChange_naturality (Int.castRingHom ℚ) g).1
  have hQ : rH.map (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
        (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g) ≫ rH.map (EQ A).1.hom =
      rH.map (EQ B).1.hom ≫ rH.map (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ ℚ)
        (k := ℚ) (M := ModuleCat.of ℚ ℚ) g) := by
    rw [← Functor.map_comp, ← Functor.map_comp, uliftNat ℚ g]
  have hc : TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) g ≫ ((EZ A).1.inv ≫ (G A).1.1 ≫ rH.map (EQ A).1.hom) =
      ((EZ B).1.inv ≫ (G B).1.1 ≫ rH.map (EQ B).1.hom) ≫
        rH.map (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) g) := by
    rw [reassoc_of% hZ, reassoc_of% hG, hQ]
    simp only [Category.assoc]
    rfl
  have hnat := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).map
      (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) g)) res
  have e1 : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) g n ≫
      HomologicalComplex.homologyMap ((EZ A).1.inv ≫ (G A).1.1 ≫ rH.map (EQ A).1.hom) n =
      HomologicalComplex.homologyMap ((EZ B).1.inv ≫ (G B).1.1 ≫ rH.map (EQ B).1.hom) n ≫
        HomologicalComplex.homologyMap (rH.map (TopCat.singularCochainComplexMap
          (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) g)) n := by
    refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
    refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n)
    exact congrArg (fun h => HomologicalComplex.homologyMap h n) hc
  have hmor : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) g n ≫ HodgeAtoms.integralCoefficientMap A n =
      HodgeAtoms.integralCoefficientMap B n ≫
        res.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) g n) := by
    unfold HodgeAtoms.integralCoefficientMap
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (eq_whisker e1 _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact whisker_eq _ hnat
  exact congrArg (fun φ => φ.hom ((cochainModelComparison ℤ B n).hom a)) hmor

/-- Holomorphically isomorphic holomorphic line bundles over a Hausdorff, second-countable
complex manifold have the same integral singular first Chern class. -/
theorem integralFirstChernClass_of_bundleEquiv
    (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    (E₁ E₂ : M → Type)
    [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [ContMDiffVectorBundle ω ℂ E₁ 𝓘(ℂ, Fin n → ℂ)]
    [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module ℂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    [ContMDiffVectorBundle ω ℂ E₂ 𝓘(ℂ, Fin n → ℂ)]
    (e_fib : ∀ x : M, E₁ x ≃L[ℂ] E₂ x)
    (hΦinv : ContMDiff ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ)) ω
      (fun q : Bundle.TotalSpace ℂ E₂ =>
        (⟨q.proj, (e_fib q.proj).symm q.snd⟩ : Bundle.TotalSpace ℂ E₁))) :
    integralFirstChernClass n M E₁ = integralFirstChernClass n M E₂ := by
  suffices hClass : lineBundleClass n M E₁ = lineBundleClass n M E₂ by
    unfold integralFirstChernClass exponentialChernClass
    rw [hClass]
  let F₁ : FrameExtension n M E₁ :=
    Classical.choice (frameExtension_class_well_defined n M E₁).1
  let pullFrame : ∀ (U : Opens M), LocalFrame n M E₂ U → LocalFrame n M E₁ U := fun U s =>
    LocalFrame.mk (fun x => (e_fib x.1).symm (s.toSection x)) (
      LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := n) (E := E₁) (fun x : U => (e_fib x.1).symm (s.toSection x))
        (fun x h0 => s.ne_zero x ((e_fib x.1).symm.injective (by simpa using h0)))
        (hΦinv.comp s.contMDiff))
  let F₂ : FrameExtension n M E₂ :=
    { extension := F₁.extension
      frameSection := fun U s => F₁.frameSection U (pullFrame U s)
      degree_one := fun U s => F₁.degree_one U (pullFrame U s)
      restrict_frame := fun U V h s t hst =>
        F₁.restrict_frame U V h (pullFrame U s) (pullFrame V t) (fun x => by
          dsimp [pullFrame]
          rw [hst x])
      scale_frame := fun U s t u hst =>
        F₁.scale_frame U (pullFrame U s) (pullFrame U t) u (fun x => by
          dsimp [pullFrame]
          rw [hst x, map_smul])
      manifold := inferInstance
      vectorBundle := inferInstance
      holomorphicVectorBundle := inferInstance }
  exact (lineBundleClass_eq_extClass n M E₁ F₁).trans
    (lineBundleClass_eq_extClass n M E₂ F₂).symm

/-- Pullback naturality of `integralFirstChernClass` along a holomorphic map between Hausdorff,
second-countable complex manifolds. -/
theorem integralFirstChernClass_pullback
    (e d : ℕ) (M N : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin e → ℂ) M] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω N]
    (g : ContMDiffMap 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin d → ℂ) M N ω)
    (E : N → Type) [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    [∀ y, TopologicalSpace (E y)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)] :
    integralFirstChernClass e M ((g : M → N) *ᵖ E) =
      AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom ⟨(g : M → N), g.contMDiff.continuous⟩)
        (integralFirstChernClass d N E) := by
  let M' : TopCat.{0} := TopCat.of M
  let N' : TopCat.{0} := TopCat.of N
  let gTop : M' ⟶ N' := TopCat.ofHom ⟨(g : M → N), g.contMDiff.continuous⟩
  let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} gTop
  have := instIsContinuousOpensCarrierMapGrothendieckTopology gTop
  have := instRepresentablyFlatOpensCarrierMap gTop
  have : Limits.PreservesFiniteLimits F :=
    Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
      (Opens.map gTop) AddCommGrpCat.{0} _ _
  have : Limits.PreservesFiniteColimits F :=
    Limits.preservesFiniteColimits_of_preservesFiniteColimitsOfSize F
      (fun (J : Type 0) [SmallCategory J] (_ : FinCategory J) =>
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} gTop).leftAdjoint_preservesColimits
          |>.preservesColimitsOfShape)
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let adj₁ := (constantSheafAdj (Opens.grothendieckTopology N') AddCommGrpCat.{0}
    Limits.isTerminalTop).comp (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} gTop)
  let adj₂ := constantSheafAdj (Opens.grothendieckTopology M') AddCommGrpCat.{0}
    Limits.isTerminalTop
  have hAdjEq : adj₁.ofNatIsoRight (Iso.refl _) = adj₁ := by
    apply Adjunction.ext
    ext X
    simp [Adjunction.ofNatIsoRight]
  let eAdj := Adjunction.leftAdjointUniq (adj₁.ofNatIsoRight (Iso.refl _)) adj₂
  let eAdj' := Adjunction.leftAdjointUniq adj₁ adj₂
  have heAdj : eAdj = eAdj' := by
    dsimp only [eAdj, eAdj']
    rw [hAdjEq]
  let ιM : TopCat.Sheaf.const M' (AddCommGrpCat.of (ULift ℤ)) ⟶
      TopCat.Sheaf.const M' (AddCommGrpCat.of ℤ) :=
    (TopCat.Sheaf.constantFunctor M').map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  let ιN : TopCat.Sheaf.const N' (AddCommGrpCat.of (ULift ℤ)) ⟶
      TopCat.Sheaf.const N' (AddCommGrpCat.of ℤ) :=
    (TopCat.Sheaf.constantFunctor N').map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  let a : CategoryTheory.Sheaf.H (TopCat.Sheaf.const N' (AddCommGrpCat.of ℤ)) 2 :=
    (Abelian.Ext.mk₀ ιN).postcomp _ (add_zero 2) (exponentialChernClass d N E)
  have hnat := (sheafSingularComparison e M 2).2 d N (g : M → N)
    (g.contMDiff.mdifferentiable (by simp)) a
  dsimp only at hnat
  have hind := inducedPullbackNaturality d e N M g E
  have hext := integer_cohomology_pullback_ext_formula gTop 2 (exponentialChernClass d N E)
  have hExpEq : exponentialChernClass e M ((g : M → N) *ᵖ E) =
      ((Abelian.Ext.mk₀ (eAdj.app (AddCommGrpCat.of (ULift ℤ))).inv).comp
        ((exponentialChernClass d N E).mapExactFunctor F) (zero_add 2)).comp
        (Abelian.Ext.mk₀ (eAdj.app (AddCommGrpCat.of (ULift ℤ))).hom) (add_zero 2) := by
    dsimp only at hind hext
    refine hind.symm.trans (hext.trans ?_)
    rw [heAdj]
    rfl
  have hPostEq :
      (Abelian.Ext.mk₀ ιM).postcomp _ (add_zero 2)
          (exponentialChernClass e M ((g : M → N) *ᵖ E)) =
        (Abelian.Ext.mk₀ (eAdj.app (AddCommGrpCat.of ℤ)).hom).postcomp _ (add_zero 2)
          ((Abelian.Ext.mk₀ (eAdj.app (AddCommGrpCat.of (ULift ℤ))).inv).precomp _ (zero_add 2)
            (F.mapExtAddHom _ (TopCat.Sheaf.const N' (AddCommGrpCat.of ℤ)) 2 a)) := by
    rw [hExpEq]
    let uHom : AddCommGrpCat.of (ULift ℤ) ⟶ AddCommGrpCat.of ℤ :=
      (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    have hcomm : (eAdj.app (AddCommGrpCat.of (ULift ℤ))).hom ≫ ιM =
        F.map ιN ≫ (eAdj.app (AddCommGrpCat.of ℤ)).hom :=
      (eAdj.hom.naturality uHom).symm
    let αInv := Abelian.Ext.mk₀ (eAdj.app (AddCommGrpCat.of (ULift ℤ))).inv
    let αHom := Abelian.Ext.mk₀ (eAdj.app (AddCommGrpCat.of (ULift ℤ))).hom
    let βHom := Abelian.Ext.mk₀ (eAdj.app (AddCommGrpCat.of ℤ)).hom
    let ξ := exponentialChernClass d N E
    change ((αInv.comp (ξ.mapExactFunctor F) (zero_add 2)).comp αHom (add_zero 2)).comp
        (Abelian.Ext.mk₀ ιM) (add_zero 2) =
      (αInv.comp ((ξ.comp (Abelian.Ext.mk₀ ιN) (add_zero 2)).mapExactFunctor F) (zero_add 2)).comp
        βHom (add_zero 2)
    calc
      ((αInv.comp (ξ.mapExactFunctor F) (zero_add 2)).comp αHom (add_zero 2)).comp
          (Abelian.Ext.mk₀ ιM) (add_zero 2)
        = (αInv.comp (ξ.mapExactFunctor F) (zero_add 2)).comp
            (αHom.comp (Abelian.Ext.mk₀ ιM) (add_zero 0)) (add_zero 2) :=
          Abelian.Ext.comp_assoc_of_third_deg_zero _ αHom (Abelian.Ext.mk₀ ιM) (add_zero 2)
      _ = (αInv.comp (ξ.mapExactFunctor F) (zero_add 2)).comp
            (Abelian.Ext.mk₀ ((eAdj.app (AddCommGrpCat.of (ULift ℤ))).hom ≫ ιM)) (add_zero 2) :=
          congrArg (fun m => (αInv.comp (ξ.mapExactFunctor F) (zero_add 2)).comp m (add_zero 2))
            (Abelian.Ext.mk₀_comp_mk₀ _ _)
      _ = (αInv.comp (ξ.mapExactFunctor F) (zero_add 2)).comp
            (Abelian.Ext.mk₀ (F.map ιN ≫ (eAdj.app (AddCommGrpCat.of ℤ)).hom)) (add_zero 2) :=
          congrArg (fun m => (αInv.comp (ξ.mapExactFunctor F) (zero_add 2)).comp
            (Abelian.Ext.mk₀ m) (add_zero 2)) hcomm
      _ = (αInv.comp (ξ.mapExactFunctor F) (zero_add 2)).comp
            ((Abelian.Ext.mk₀ (F.map ιN)).comp βHom (add_zero 0)) (add_zero 2) :=
          congrArg (fun m => (αInv.comp (ξ.mapExactFunctor F) (zero_add 2)).comp m (add_zero 2))
            (Abelian.Ext.mk₀_comp_mk₀ _ _).symm
      _ = ((αInv.comp (ξ.mapExactFunctor F) (zero_add 2)).comp
            (Abelian.Ext.mk₀ (F.map ιN)) (add_zero 2)).comp βHom (add_zero 2) :=
          (Abelian.Ext.comp_assoc_of_third_deg_zero _ (Abelian.Ext.mk₀ (F.map ιN)) βHom
            (add_zero 2)).symm
      _ = (αInv.comp ((ξ.mapExactFunctor F).comp
            (Abelian.Ext.mk₀ (F.map ιN)) (add_zero 2)) (zero_add 2)).comp βHom (add_zero 2) :=
          congrArg (fun m => m.comp βHom (add_zero 2))
            (Abelian.Ext.comp_assoc_of_third_deg_zero αInv (ξ.mapExactFunctor F)
              (Abelian.Ext.mk₀ (F.map ιN)) (zero_add 2))
      _ = (αInv.comp ((ξ.comp (Abelian.Ext.mk₀ ιN) (add_zero 2)).mapExactFunctor F)
            (zero_add 2)).comp βHom (add_zero 2) :=
          congrArg (fun m => (αInv.comp m (zero_add 2)).comp βHom (add_zero 2))
            ((congrArg (fun m => (ξ.mapExactFunctor F).comp m (add_zero 2))
              (Abelian.Ext.mapExactFunctor_mk₀ (F := F) ιN).symm).trans
              (Abelian.Ext.mapExactFunctor_comp (F := F) ξ (Abelian.Ext.mk₀ ιN) (add_zero 2)).symm)
  change (AddEquiv.ofBijective (SheafSingular.singularToConstantSheafCohomology e M 2)
      (SheafSingular.singularToConstantSheafCohomology_bijective e M 2)).symm
      ((Abelian.Ext.mk₀ ιM).postcomp _ (add_zero 2)
        (exponentialChernClass e M ((g : M → N) *ᵖ E))) =
    AlgebraicTopology.Singular.cohomologyMap ℤ 2 gTop
      ((AddEquiv.ofBijective (SheafSingular.singularToConstantSheafCohomology d N 2)
        (SheafSingular.singularToConstantSheafCohomology_bijective d N 2)).symm a)
  rw [hPostEq]
  exact hnat

/-- A morphism between smooth complex schemes of constant relative dimensions induces a
holomorphic map on their spaces of complex points. -/
theorem complexPoint_map_contMDiff
    (A B : Over (Spec ↧ℂ)) (g : A ⟶ B) (e d : ℕ)
    [SmoothOfRelativeDimension e A.hom] [SmoothOfRelativeDimension d B.hom] :
    ContMDiff 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (Point.map g) := by
  intro z
  refine (contMDiffAt_iff (I := 𝓘(ℂ, Fin e → ℂ)) (I' := 𝓘(ℂ, Fin d → ℂ))).2
    ⟨(Point.continuous_map g).continuousAt, ?_⟩
  have hz := ComplexPoint.mem_localChart_source A e z
  have ha := ComplexPoint.analyticAt_localChart_symm_map A B g e d z
    ((ComplexPoint.localChart A e z).map_source hz)
    (by
      rw [(ComplexPoint.localChart A e z).left_inv hz]
      exact ComplexPoint.mem_localChart_source B d (Point.map g z))
  have hSource : chartAt (Fin e → ℂ) z = ComplexPoint.localChart A e z := rfl
  have hTarget : chartAt (Fin d → ℂ) (Point.map g z) =
    ComplexPoint.localChart B d (Point.map g z) := rfl
  convert ha.contDiffAt.contDiffWithinAt
  · rw [extChartAt_coe, extChartAt_coe_symm, hSource, hTarget]
    simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
  · rw [extChartAt_coe, hSource]
    simp [modelWithCornersSelf_coe]

/-- Restriction of integral singular cohomology in degree 2 to the pieces of a finite disjoint
clopen cover of a complex scheme is bijective. -/
theorem singularCohomology_clopen_partition_bijective
    (Z : Over (Spec ↧ℂ)) (n : ℕ) (U : Fin n → Z.left.Opens)
    (hclopen : ∀ i, IsClopen (U i).carrier)
    (hpair : Pairwise fun i j => Disjoint (U i).carrier (U j).carrier)
    (hcover : (⋃ i, (U i).carrier) = Set.univ) :
    Function.Bijective
      (fun c : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Z)) 2 =>
        fun i : Fin n =>
          AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Z (U i)))) c) := by
  let S : Fin n → TopCat.{0} := fun i =>
    TopCat.of (ComplexPoint (ComplexPoint.openScheme Z (U i)))
  let inc : ∀ i : Fin n, S i ⟶ TopCat.of (ComplexPoint Z) := fun i =>
    TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Z (U i)))
  obtain ⟨eHomeo, hInclusion⟩ := complexPoint_disjointOpenCover_homeomorph Z U hpair hcover
  let eTop : TopCat.of (Σ i : Fin n, S i) ≅ TopCat.of (ComplexPoint Z) :=
    TopCat.isoOfHomeo eHomeo
  have heComp : ∀ i : Fin n, TopCat.sigmaι S i ≫ eTop.hom = inc i := by
    intro i
    ext x : 1
    exact hInclusion i x
  let isLimSigma := TauCeti.isLimitFanSingularCohomology S (ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2
  let eCoh : (TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 ≅
      (TopCat.of (Σ i : Fin n, S i)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2).mapIso eTop.op
  have heProj : ∀ i : Fin n,
      eCoh.hom ≫ TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) (TopCat.sigmaι S i) 2 =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) (inc i) 2 := by
    intro i
    change ((TauCeti.singularCohomologyFunctor _ _ _ 2).map eTop.hom.op ≫
      (TauCeti.singularCohomologyFunctor _ _ _ 2).map (TopCat.sigmaι S i).op) = _
    rw [← Functor.map_comp, ← op_comp, heComp i]
    rfl
  let F : Limits.Fan fun i : Fin n =>
      (S i).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
    Limits.Fan.mk
      ((TopCat.of (ComplexPoint Z)).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)
      (fun i => TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) (inc i) 2)
  let coneIso :
      (Limits.Fan.mk
          ((TopCat.of (Σ i : Fin n, S i)).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)
          (fun i => TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) (TopCat.sigmaι S i) 2) :
        Limits.Fan fun i : Fin n =>
          (S i).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) ≅ F :=
    { hom :=
        { hom := eCoh.inv
          w := fun ⟨j⟩ => by
            change eCoh.inv ≫ TopCat.singularCohomologyMap (inc j) 2 =
              TopCat.singularCohomologyMap (TopCat.sigmaι S j) 2
            rw [Iso.inv_comp_eq]
            exact (heProj j).symm }
      inv :=
        { hom := eCoh.hom
          w := fun ⟨j⟩ => heProj j }
      hom_inv_id := Limits.ConeMorphism.ext _ _ eCoh.inv_hom_id
      inv_hom_id := Limits.ConeMorphism.ext _ _ eCoh.hom_inv_id }
  let isLimZ : Limits.IsLimit F := Limits.IsLimit.ofIsoLimit isLimSigma coneIso
  have hTCBij : Function.Bijective
      (fun c : (TopCat.of (ComplexPoint Z)).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 =>
        fun i : Fin n =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) (inc i) 2).hom c) := by
    constructor
    · intro x y hxy
      have hm : (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt x) : ModuleCat.of ℤ ℤ ⟶ F.pt) =
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt y) : ModuleCat.of ℤ ℤ ⟶ F.pt) := by
        apply isLimZ.hom_ext
        intro ⟨i⟩
        have hxyi : (F.π.app ⟨i⟩).hom x = (F.π.app ⟨i⟩).hom y := by
          rw [show F.π.app ⟨i⟩ =
            TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
              (M := ModuleCat.of ℤ ℤ) (inc i) 2 from rfl]
          have h := congrFun hxy i
          dsimp only at h
          exact h
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        have hx : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt x) : ModuleCat.of ℤ ℤ ⟶ F.pt).hom (1 : ℤ)) = x := by
          show (LinearMap.toSpanSingleton ℤ F.pt x) 1 = x
          exact LinearMap.toSpanSingleton_apply_one ℤ _ x
        have hy : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt y) : ModuleCat.of ℤ ℤ ⟶ F.pt).hom (1 : ℤ)) = y := by
          show (LinearMap.toSpanSingleton ℤ F.pt y) 1 = y
          exact LinearMap.toSpanSingleton_apply_one ℤ _ y
        calc (((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt x) : ModuleCat.of ℤ ℤ ⟶ F.pt) ≫ F.π.app ⟨i⟩).hom (1 : ℤ))
            = (F.π.app ⟨i⟩).hom x := by
              calc (((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt x) : ModuleCat.of ℤ ℤ ⟶ F.pt) ≫ F.π.app ⟨i⟩).hom (1 : ℤ))
                  = (F.π.app ⟨i⟩).hom ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt x) : ModuleCat.of ℤ ℤ ⟶ F.pt).hom (1 : ℤ)) := rfl
                _ = (F.π.app ⟨i⟩).hom x := by rw [hx]
          _ = (F.π.app ⟨i⟩).hom y := hxyi
          _ = (((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt y) : ModuleCat.of ℤ ℤ ⟶ F.pt) ≫ F.π.app ⟨i⟩).hom (1 : ℤ)) := by
              calc (F.π.app ⟨i⟩).hom y = (F.π.app ⟨i⟩).hom ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt y) : ModuleCat.of ℤ ℤ ⟶ F.pt).hom (1 : ℤ)) := by rw [hy]
                _ = (((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt y) : ModuleCat.of ℤ ℤ ⟶ F.pt) ≫ F.π.app ⟨i⟩).hom (1 : ℤ)) := rfl
      have h1 : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt x) : ModuleCat.of ℤ ℤ ⟶ F.pt).hom (1 : ℤ)) =
          ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt y) : ModuleCat.of ℤ ℤ ⟶ F.pt).hom (1 : ℤ)) :=
        congrArg (fun f => f.hom (1 : ℤ)) hm
      have hxout : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt x) : ModuleCat.of ℤ ℤ ⟶ F.pt).hom (1 : ℤ)) = x := by
        show (LinearMap.toSpanSingleton ℤ F.pt x) 1 = x
        exact LinearMap.toSpanSingleton_apply_one ℤ _ x
      have hyout : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ F.pt y) : ModuleCat.of ℤ ℤ ⟶ F.pt).hom (1 : ℤ)) = y := by
        show (LinearMap.toSpanSingleton ℤ F.pt y) 1 = y
        exact LinearMap.toSpanSingleton_apply_one ℤ _ y
      rw [hxout, hyout] at h1
      exact h1
    · intro t
      let cone : Limits.Fan fun i : Fin n =>
          (S i).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
        Limits.Fan.mk (ModuleCat.of ℤ ℤ) fun i =>
          ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (t i))
      refine ⟨(isLimZ.lift cone).hom (1 : ℤ), funext fun i => ?_⟩
      have hcone : (cone.π.app ⟨i⟩).hom (1 : ℤ) = t i := by
        show (LinearMap.toSpanSingleton ℤ ((S i).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) (t i)) 1 = t i
        exact LinearMap.toSpanSingleton_apply_one ℤ _ (t i)
      have hfac := isLimZ.fac cone ⟨i⟩
      have happ := congrArg (fun f => f.hom (1 : ℤ)) hfac
      rw [hcone] at happ
      have happ2 : ((isLimZ.lift cone ≫ F.π.app ⟨i⟩).hom (1 : ℤ)) =
          (F.π.app ⟨i⟩).hom ((isLimZ.lift cone).hom (1 : ℤ)) := rfl
      rw [happ2] at happ
      have hmap : F.π.app ⟨i⟩ =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) (inc i) 2 := rfl
      have hgoal : (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) (inc i) 2).hom ((isLimZ.lift cone).hom (1 : ℤ)) = t i := by
        rw [← hmap]
        exact happ
      exact hgoal
  let cmpZ := cochainModelComparison ℤ (TopCat.of (ComplexPoint Z)) 2
  let cmpS (i : Fin n) := cochainModelComparison ℤ (S i) 2
  constructor
  · intro x y hxy
    have h1 : cmpZ.hom x = cmpZ.hom y := hTCBij.1 (funext fun i => by
      dsimp only [cmpZ]
      have hxy_i : AlgebraicTopology.Singular.cohomologyMap ℤ 2 (inc i) x =
          AlgebraicTopology.Singular.cohomologyMap ℤ 2 (inc i) y := congrFun hxy i
      rw [← integralCochainModelComparison_naturality 2 (inc i) x,
        ← integralCochainModelComparison_naturality 2 (inc i) y, hxy_i])
    have hx : cmpZ.inv (cmpZ.hom x) = x := ConcreteCategory.congr_hom cmpZ.hom_inv_id x
    have hy : cmpZ.inv (cmpZ.hom y) = y := ConcreteCategory.congr_hom cmpZ.hom_inv_id y
    exact hx.symm.trans ((congrArg cmpZ.inv h1).trans hy)
  · intro t
    obtain ⟨cTC, hcTC⟩ := hTCBij.2 (fun i => (cmpS i).hom (t i))
    refine ⟨cmpZ.inv cTC, funext fun i => ?_⟩
    have hnat := integralCochainModelComparison_naturality 2 (inc i) (cmpZ.inv cTC)
    have hinv : cmpZ.hom (cmpZ.inv cTC) = cTC := ConcreteCategory.congr_hom cmpZ.inv_hom_id cTC
    rw [hinv] at hnat
    have hEq : (cmpS i).hom (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (inc i) (cmpZ.inv cTC)) =
        (cmpS i).hom (t i) := hnat.trans (congrFun hcTC i)
    have h1 := ConcreteCategory.congr_hom (cmpS i).hom_inv_id
      (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (inc i) (cmpZ.inv cTC))
    have h2 := ConcreteCategory.congr_hom (cmpS i).hom_inv_id (t i)
    exact h1.symm.trans ((congrArg (cmpS i).inv hEq).trans h2)

end HodgeAtoms
