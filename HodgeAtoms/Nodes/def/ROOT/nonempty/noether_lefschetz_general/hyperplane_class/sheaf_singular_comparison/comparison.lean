module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Sheaves.Functors
public import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueExtendNat
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainResolution
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Compactness.Paracompact
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_compatibility_continuous
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
public import Oka.Topology.Sheaves.Cohomology.Pullback

/-!
# The integral constant-sheaf/singular-cochain comparison on complex manifolds

Let `Y` be a Hausdorff, second-countable complex manifold modelled on `ℂⁿ` and `C^•` the
sheafified singular-cochain complex of `Y` with integer coefficients. The map
`σ_Y : H^k_sing(Y; ℤ) → H^k(Y, ℤ_Y)` is the composite of
* the map from ordinary singular cochains to global sections of `C^•`;
* the identification of global sections with morphisms `ℤ_Y[0] → C^•` in the derived category;
* the inverse of the augmentation `ℤ_Y[0] → C^•`, a quasi-isomorphism because chart balls give
  `Y` a basis of contractible open sets.

The map `σ_Y` is bijective, and the comparison `H^k(Y, ℤ_Y) ≃+ H^k_sing(Y; ℤ)` is its inverse.
Pullback along a holomorphic map `f : Y → Z` on constant-sheaf cohomology is `Ext`-functoriality
of the exact inverse-image functor of sheaves, together with `f^* ℤ_Z ≅ ℤ_Y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff


open HodgeAtoms.SheafSingular


/-- For a holomorphic map `f : Y → Z` of Hausdorff, second-countable complex manifolds, the
canonical maps `σ` commute with pullback: on `H^k(Z, ℤ_Z) = Ext^k(ℤ_Z, ℤ_Z)` the pullback is
`Ext`-functoriality of the exact inverse-image functor `f^*`, composed on both sides with the
canonical isomorphism `f^* ℤ_Z ≅ ℤ_Y` of left adjoints of `Γ(Y, -) = Γ(Z, f_* -)`. The instances
for `Opens.map g` are named because instance search does not see through the `let`-bound `g`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural"]
theorem HodgeAtoms.SheafSingular.singularToConstantSheafCohomology_natural (n : ℕ) (Y : Type)
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] (m : ℕ) (Z : Type) [TopologicalSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [ChartedSpace (Fin m → ℂ) Z] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Z]
    (f : Y → Z) (hf : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) f) (k : ℕ)
    (a : Cohomology ℤ (TopCat.of Z) k) :
    let Y' : TopCat.{0} := TopCat.of Y
    let Z' : TopCat.{0} := TopCat.of Z
    let g : Y' ⟶ Z' := TopCat.ofHom ⟨f, hf.continuous⟩
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
    haveI := instIsContinuousOpensCarrierMapGrothendieckTopology g
    haveI := instRepresentablyFlatOpensCarrierMap g
    haveI : PreservesFiniteLimits F :=
      Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
        (Opens.map g) AddCommGrpCat.{0} _ _
    haveI : PreservesFiniteColimits F :=
      Limits.preservesFiniteColimits_of_preservesFiniteColimitsOfSize F
        (fun (J : Type 0) [SmallCategory J] (_ : FinCategory J) =>
          (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g).leftAdjoint_preservesColimits
            |>.preservesColimitsOfShape)
    haveI : F.Additive := Functor.additive_of_preserves_binary_products F
    -- `f^* ∘ const_Z ≅ const_Y`.
    let e := Adjunction.leftAdjointUniq
      (((constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat.{0} isTerminalTop).comp
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g)).ofNatIsoRight (Iso.refl _))
      (constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat.{0} isTerminalTop)
    let α : Abelian.Ext.{0} (TopCat.Sheaf.const Y' (AddCommGrpCat.of (ULift ℤ)))
        (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))) 0 :=
      Abelian.Ext.mk₀ (e.app (AddCommGrpCat.of (ULift ℤ))).inv
    let β : Abelian.Ext.{0} (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))
        (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)) 0 :=
      Abelian.Ext.mk₀ (e.app (AddCommGrpCat.of ℤ)).hom
    β.postcomp _ (add_zero k) (α.precomp _ (zero_add k)
        (F.mapExtAddHom _ (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) k
          (singularToConstantSheafCohomology m Z k a))) =
      singularToConstantSheafCohomology n Y k (cohomologyMap ℤ k g a) := by
  intro Y' Z' g F e α β
  have h_composite_pullback_compatibility :
      haveI := instIsContinuousOpensCarrierMapGrothendieckTopology g
      haveI := instRepresentablyFlatOpensCarrierMap g
      haveI : PreservesFiniteLimits F :=
        Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
          (Opens.map g) AddCommGrpCat.{0} _ _
      haveI : PreservesFiniteColimits F :=
        Limits.preservesFiniteColimits_of_preservesFiniteColimitsOfSize F
          (fun (J : Type 0) [SmallCategory J] (_ : FinCategory J) =>
            (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g).leftAdjoint_preservesColimits
              |>.preservesColimitsOfShape)
      haveI : F.Additive := Functor.additive_of_preserves_binary_products F
      β.postcomp _ (add_zero k) (α.precomp _ (zero_add k)
        (F.mapExtAddHom _ (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) k
          (singularToConstantSheafCohomology m Z k a))) =
        singularToConstantSheafCohomology n Y k (cohomologyMap ℤ k g a) := by
    exact ext_pullback_compatibility_continuous n Y m Z g k a
  exact h_composite_pullback_compatibility

/-- For every Hausdorff, second-countable complex manifold `Y` modelled on `ℂⁿ` and every `k`, the
canonical comparison `H^k(Y, ℤ_Y) ≃+ H^k_sing(Y; ℤ)` is the inverse of the map `σ_Y` induced by the
singular-cochain resolution of `ℤ_Y`, and it is natural under holomorphic maps, where pullback on
constant-sheaf cohomology is `Ext`-functoriality of the exact inverse-image functor composed with
`f^* ℤ_Z ≅ ℤ_Y`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison"]
theorem HodgeAtoms.sheafSingularComparison (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] (k : ℕ) :
    let comparison : CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) k ≃+
        Cohomology ℤ (TopCat.of Y) k :=
      (AddEquiv.ofBijective (singularToConstantSheafCohomology n Y k)
        (singularToConstantSheafCohomology_bijective n Y k)).symm
    comparison.symm.toAddMonoidHom = singularToConstantSheafCohomology n Y k ∧
    ∀ (m : ℕ) (Z : Type) [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
      [ChartedSpace (Fin m → ℂ) Z] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Z] (f : Y → Z)
      (hf : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) f)
      (a : CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of Z) (AddCommGrpCat.of ℤ)) k),
      let comparisonZ : CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of Z) (AddCommGrpCat.of ℤ)) k ≃+
          Cohomology ℤ (TopCat.of Z) k :=
        (AddEquiv.ofBijective (singularToConstantSheafCohomology m Z k)
          (singularToConstantSheafCohomology_bijective m Z k)).symm
      let Y' : TopCat.{0} := TopCat.of Y
      let Z' : TopCat.{0} := TopCat.of Z
      let g : Y' ⟶ Z' := TopCat.ofHom ⟨f, hf.continuous⟩
      let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
      haveI := instIsContinuousOpensCarrierMapGrothendieckTopology g
      haveI := instRepresentablyFlatOpensCarrierMap g
      haveI : PreservesFiniteLimits F :=
        Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
          (Opens.map g) AddCommGrpCat.{0} _ _
      haveI : PreservesFiniteColimits F :=
        Limits.preservesFiniteColimits_of_preservesFiniteColimitsOfSize F
          (fun (J : Type 0) [SmallCategory J] (_ : FinCategory J) =>
            (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g).leftAdjoint_preservesColimits
              |>.preservesColimitsOfShape)
      haveI : F.Additive := Functor.additive_of_preserves_binary_products F
      -- `f^* ∘ const_Z ≅ const_Y`.
      let e := Adjunction.leftAdjointUniq
        (((constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat.{0} isTerminalTop).comp
          (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g)).ofNatIsoRight
            (Iso.refl _))
        (constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat.{0} isTerminalTop)
      let α : Abelian.Ext.{0} (TopCat.Sheaf.const Y' (AddCommGrpCat.of (ULift ℤ)))
          (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))) 0 :=
        Abelian.Ext.mk₀ (e.app (AddCommGrpCat.of (ULift ℤ))).inv
      let β : Abelian.Ext.{0} (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))
          (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)) 0 :=
        Abelian.Ext.mk₀ (e.app (AddCommGrpCat.of ℤ)).hom
      comparison (β.postcomp _ (add_zero k) (α.precomp _ (zero_add k)
          (F.mapExtAddHom _ (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) k a))) =
        cohomologyMap ℤ k g (comparisonZ a) := by
  intro comparison
  refine ⟨AddMonoidHom.ext fun _ ↦ rfl, ?_⟩
  intro m Z _ _ _ _ _ f hf a comparisonZ Y' Z' g F e α β
  have key := singularToConstantSheafCohomology_natural n Y m Z f hf k (comparisonZ a)
  have ha : singularToConstantSheafCohomology m Z k (comparisonZ a) = a :=
    (AddEquiv.ofBijective _ (singularToConstantSheafCohomology_bijective m Z k)).apply_symm_apply a
  rw [ha] at key
  exact (AddEquiv.symm_apply_eq _).mpr key

end
