module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass

public section

open Bundle CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "ℤₗ" => ModuleCat.of ℤ (ULift ℤ)

/-- **Fibre test pullback of a class restricting to the Thom class.** If `a` pulls back
along `τ` to the oriented Thom class of `N`, then along the inverse-trivialized fibre
test map at `b` it equals the model Thom generator of the mapped fibre orientation. -/
@[blueprint "oriented_tube_thom_poincare_dual_absolute_dual_class_fiber_pull"]
theorem orientedTubeThomPoincareDual_absoluteDualClass_fiberPull
    {B : Type} [TopologicalSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {N : B → Type} [∀ b, AddCommGroup (N b)] [∀ b, Module ℝ (N b)]
    [∀ b, TopologicalSpace (N b)] [TopologicalSpace (TotalSpace F N)]
    [FiberBundle F N] [VectorBundle ℝ F N]
    (oN : TauCeti.VectorBundleOrientation F N (Fin 2))
    (hF : Module.finrank ℝ F = 1 + 1)
    {M : Type} [TopologicalSpace M] {S : Set M}
    (τ : TauCeti.thomPair F N ⟶ TopPair.ofSubset (Sᶜ : Set (TopCat.of M)))
    (a : (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularCohomology ℤₗ ℤ ℤₗ 2)
    (ha : TopPair.singularCohomologyMap (R := ℤₗ) (k := ℤ) (M := ℤₗ) τ 2 a =
      oN.thomClass hF)
    (b : B) (hb : b ∈ (trivializationAt F N b).baseSet)
    (hg : Continuous fun v : F =>
      ((TopPair.Hom.fst τ)
        (TotalSpace.mk' F b ((trivializationAt F N b).symmL ℝ b v)) : M))
    (hMaps : ∀ v : F, v ∈ ({0}ᶜ : Set F) →
      ((TopPair.Hom.fst τ)
        (TotalSpace.mk' F b ((trivializationAt F N b).symmL ℝ b v)) : M) ∈ Sᶜ) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of F) (Y := TopCat.of M)
          (TopCat.ofHom ⟨fun v : F =>
            ((TopPair.Hom.fst τ)
              (TotalSpace.mk' F b ((trivializationAt F N b).symmL ℝ b v)) : M), hg⟩)
          (B := {0}ᶜ) (B' := Sᶜ) hMaps) 2 a =
      Orientation.modelThomGenerator
        ((trivializationAt F N b).mapOrientation (Fin 2) hb (oN b)) hF := by
  let e := (trivializationAt F N b).continuousLinearEquivAt ℝ b hb
  have hsymmL : (trivializationAt F N b).symmL ℝ b = (e.symm : F →L[ℝ] N b) :=
    (Bundle.Trivialization.symm_continuousLinearEquivAt_eq' (hb := hb)).symm
  -- Factor the fibre test map as e.symm.complZeroPairIso.hom ≫ fiberThomPairMap ≫ τ.
  have hfactor :
      TopPair.ofSubsetMap (X := TopCat.of F) (Y := TopCat.of M)
          (TopCat.ofHom ⟨fun v : F =>
            ((TopPair.Hom.fst τ)
              (TotalSpace.mk' F b ((trivializationAt F N b).symmL ℝ b v)) : M), hg⟩)
          (B := {0}ᶜ) (B' := Sᶜ) hMaps =
        e.symm.complZeroPairIso.hom ≫ TauCeti.fiberThomPairMap F N b ≫ τ := by
    apply TopPair.hom_ext_of_fst
    refine ConcreteCategory.hom_ext _ _ ?_
    intro v
    -- Pointwise: ofSubsetMap applies its packaged map; RHS factors through e.symm and the fibre.
    -- Reduce the composite pair map on the right down to τ.fst (TotalSpace.mk b (e.symm v)).
    have hRHS : TopPair.Hom.fst
        (e.symm.complZeroPairIso.hom ≫ TauCeti.fiberThomPairMap F N b ≫ τ) v =
      TopPair.Hom.fst τ (TotalSpace.mk b (e.symm v)) := by
      rw [TopPair.Hom.fst_comp, CategoryTheory.comp_apply, TopPair.Hom.fst_comp,
        CategoryTheory.comp_apply]
      -- Innermost: e.symm.complZeroPairIso.hom sends v to e.symm v.
      have hcle : TopPair.Hom.fst e.symm.complZeroPairIso.hom v = e.symm v :=
        ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply e.symm v
      rw [hcle]
      -- Fibre inclusion: fiberThomPairMap.fst (e.symm v) = TotalSpace.mk b (e.symm v).
      exact congrArg (TopPair.Hom.fst τ)
        (TauCeti.fiberThomPairMap_fst_apply (F := F) (E := N) b (e.symm v))
    -- Left side is the packaged ofSubsetMap.
    have hLHS : TopPair.Hom.fst
        (TopPair.ofSubsetMap (X := TopCat.of F) (Y := TopCat.of M)
          (TopCat.ofHom ⟨fun w : F =>
            ((TopPair.Hom.fst τ)
              (TotalSpace.mk' F b ((trivializationAt F N b).symmL ℝ b w)) : M), hg⟩)
          (B := {0}ᶜ) (B' := Sᶜ) hMaps) v =
      TopPair.Hom.fst τ
        (TotalSpace.mk' F b ((trivializationAt F N b).symmL ℝ b v)) :=
      TopPair.ofSubsetMap_fst_apply _ _ v
    -- Identify via symmL = ↑e.symm and ContinuousLinearEquiv.coe_coe.
    rw [hLHS, hRHS, hsymmL]
    simp only [ContinuousLinearEquiv.coe_coe]
  rw [hfactor, TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_comp_apply, ha,
    ← TauCeti.VectorBundleOrientation.canonicalThomClass_eq_thomClass oN hF]
  rw [oN.singularCohomologyMap_fiberThomPairMap_canonicalThomClass hF
    (trivializationAt F N b) hb]
  -- Cancel e.symm.complZeroPairIso.hom ≫ e.complZeroPairIso.hom = 𝟙.
  have hid : e.symm.complZeroPairIso.hom ≫ e.complZeroPairIso.hom = 𝟙 _ := by
    rw [ContinuousLinearEquiv.complZeroPairIso_symm]
    exact e.complZeroPairIso.inv_hom_id
  rw [← TopPair.singularCohomologyMap_comp_apply, hid, TopPair.singularCohomologyMap_id]
  rfl

end HodgeAtoms
