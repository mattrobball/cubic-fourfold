module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Sheaves.Functors
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainResolution
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_homcomplex_cocycles
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_sigma_hom_description
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_step
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_augmentation_square
public import Oka.Topology.Sheaves.Cohomology.Pullback
@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular

/-- For Hausdorff, second-countable complex manifolds `Y` and `Z` and an arbitrary continuous map
`g : Y → Z`, the comparison map `σ : H^k_sing(-; ℤ) → H^k(-, ℤ)` is natural: applying the exact
inverse-image functor `g^*` (together with the canonical identification `g^* ℤ_Z ≅ ℤ_Y`) to the
class `σ_Z a` agrees with `σ_Y` applied to the map `g` induces on singular cohomology. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_compatibility_continuous"]
theorem HodgeAtoms.SheafSingular.ext_pullback_compatibility_continuous (n : ℕ) (Y : Type)
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] (m : ℕ) (Z : Type) [TopologicalSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [ChartedSpace (Fin m → ℂ) Z]
    [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Z] (g : TopCat.of Y ⟶ TopCat.of Z) (k : ℕ)
    (a : Cohomology ℤ (TopCat.of Z) k) :
    let Y' : TopCat.{0} := TopCat.of Y
    let Z' : TopCat.{0} := TopCat.of Z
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
  intro Y' Z' F e α β
  have := instIsContinuousOpensCarrierMapGrothendieckTopology g
  have := instRepresentablyFlatOpensCarrierMap g
  have : PreservesFiniteLimits F :=
    Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
      (Opens.map g) AddCommGrpCat.{0} _ _
  have : PreservesFiniteColimits F :=
    Limits.preservesFiniteColimits_of_preservesFiniteColimitsOfSize F
      (fun (J : Type 0) [SmallCategory J] (_ : FinCategory J) =>
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g).leftAdjoint_preservesColimits
          |>.preservesColimitsOfShape)
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let CY := TopCat.Sheaf AddCommGrpCat.{0} Y'
  let CZ := TopCat.Sheaf AddCommGrpCat.{0} Z'
  let : HasDerivedCategory CY := HasDerivedCategory.standard _
  let : HasDerivedCategory CZ := HasDerivedCategory.standard _
  let SY := (singularCochainSheafComplex ℤ Y').extend ComplexShape.embeddingUpNat
  let SZ := (singularCochainSheafComplex ℤ Z').extend ComplexShape.embeddingUpNat
  let AY := (CochainComplex.singleFunctor CY 0).obj (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))
  let AZ := (CochainComplex.singleFunctor CZ 0).obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
  let εY : AY ⟶ SY :=
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
      (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
      HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℤ Y')
        ComplexShape.embeddingUpNat
  let εZ : AZ ⟶ SZ :=
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
      (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
      HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℤ Z')
        ComplexShape.embeddingUpNat
  obtain ⟨zZ, zY, hzZ, hzY, hshift⟩ := homComplex_pullback_cohomologyClass g k a
  have hbasis (d : ℕ) (W : Type) [TopologicalSpace W] [ChartedSpace (Fin d → ℂ) W]
      [IsManifold 𝓘(ℂ, Fin d → ℂ) ω W] :
      ∀ (x : TopCat.of W) (V : Opens (TopCat.of W)), x ∈ V →
        ∃ U : Opens (TopCat.of W), x ∈ U ∧ ContractibleSpace U ∧ U ≤ V := by
    intro x V hxV
    let c := chartAt (Fin d → ℂ) (x : W)
    have hx : (x : W) ∈ c.source := mem_chart_source _ _
    have hU : c.target ∩ c.symm ⁻¹' (V : Set W) ∈ nhds (c x) := by
      refine Filter.inter_mem (c.open_target.mem_nhds (c.map_source hx)) ?_
      refine c.continuousAt_symm (c.map_source hx) ?_
      rw [c.left_inv hx]
      exact V.isOpen.mem_nhds hxV
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hsub : Metric.ball (c x) r ⊆ c.target := fun y hy => (hball hy).1
    refine ⟨⟨c.symm '' Metric.ball (c x) r,
      c.isOpen_image_symm_of_subset_target Metric.isOpen_ball hsub⟩,
      ⟨c x, Metric.mem_ball_self hr, c.left_inv hx⟩, ?_, ?_⟩
    · exact (c.symm.homeomorphOfImageSubsetSource hsub rfl).contractibleSpace_iff.mp
        ((convex_ball (c x) r).contractibleSpace (Metric.nonempty_ball.mpr hr))
    · rintro _ ⟨y, hy, rfl⟩
      exact (hball hy).2
  have hεY : QuasiIso εY := by
    have := constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℤ (hbasis n Y)
    have : QuasiIso (HomologicalComplex.extendMap
        (constantsToSingularCochainSheafComplex ℤ Y') ComplexShape.embeddingUpNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr this
    dsimp only [εY]
    infer_instance
  have hεZ : QuasiIso εZ := by
    have := constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℤ (hbasis m Z)
    have : QuasiIso (HomologicalComplex.extendMap
        (constantsToSingularCochainSheafComplex ℤ Z') ComplexShape.embeddingUpNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr this
    dsimp only [εZ]
    infer_instance
  have : IsIso (DerivedCategory.Q.map εY) := Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso CY (ComplexShape.up ℤ)) εY ((HomologicalComplex.mem_quasiIso_iff εY).2 hεY)
  have : IsIso (DerivedCategory.Q.map εZ) := Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso CZ (ComplexShape.up ℤ)) εZ ((HomologicalComplex.mem_quasiIso_iff εZ).2 hεZ)
  apply Abelian.Ext.homAddEquiv.injective
  change (β.postcomp _ (add_zero k) (α.precomp _ (zero_add k)
      (F.mapExtAddHom _ (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) k
        (singularToConstantSheafCohomology m Z k a)))).hom =
    (singularToConstantSheafCohomology n Y k (cohomologyMap ℤ k g a)).hom
  have hσZ := singularToConstantSheafCohomology_hom m Z k a zZ hzZ
  have hσY := singularToConstantSheafCohomology_hom n Y k (cohomologyMap ℤ k g a) zY hzY
  rw [hσY]
  change ((α.comp (Abelian.Ext.mapExactFunctor F (singularToConstantSheafCohomology m Z k a))
      (zero_add k)).comp β (add_zero k)).hom = _
  rw [Abelian.Ext.comp_hom, Abelian.Ext.comp_hom, Abelian.Ext.mapExactFunctor_hom, hσZ]
  dsimp only [α, β]
  rw [Abelian.Ext.mk₀_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp]
  simp only [Category.assoc]
  have heq : e = TopCat.Sheaf.pullbackConstantSheafIso g := by
    let adjM := (constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat.{0} isTerminalTop).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g)
    let adjN := constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat.{0} isTerminalTop
    show Adjunction.leftAdjointUniq (adjM.ofNatIsoRight (Iso.refl _)) adjN =
      Adjunction.leftAdjointUniq adjM adjN
    apply Iso.ext
    apply NatTrans.ext
    funext A
    apply ((adjM.ofNatIsoRight (Iso.refl _)).homEquiv _ _).injective
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app (adjM.ofNatIsoRight (Iso.refl _)) adjN A,
      Adjunction.homEquiv_ofNatIsoRight_apply adjM (Iso.refl _)]
    exact ((Category.comp_id _).trans
      (Adjunction.homEquiv_leftAdjointUniq_hom_app adjM adjN A)).symm
  have hAug := ext_pullback_augmentation_square g
  rw [heq]
  simpa only [ShiftedHom, F, Y', Z'] using ext_pullback_derived_step g k zZ zY hAug hshift

end
