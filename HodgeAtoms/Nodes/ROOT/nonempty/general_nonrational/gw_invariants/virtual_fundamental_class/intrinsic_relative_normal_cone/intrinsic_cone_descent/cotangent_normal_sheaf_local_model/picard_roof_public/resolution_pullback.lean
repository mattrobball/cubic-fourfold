module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import StacksFrontier.Algebra.Homology.MappingConeDegreewiseIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions

public section

open CategoryTheory Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- A resolution in nonpositive degrees mapped to a flat module in degree zero
gives a cone on which degreewise pullback computes derived pullback. -/
theorem isIso_twoTermResolutionPullback
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    [P.IsStrictlyLE 0] [P.IsKFlat] (hp : ∀ i, PreservesFiniteLimits (tensorLeft (P.X i)))
    (G : SheafOfModules.{w} (ringCatSheaf R)) [PreservesFiniteLimits (tensorLeft G)]
    (f : P ⟶ (CochainComplex.singleFunctor _ 0).obj G) :
    IsIso ((Sheaf.ringedToposPullbackCochainComparison R S v).app
      (CochainComplex.mappingCone f)) := by
  have : CochainComplex.IsKFlat ((CochainComplex.singleFunctor _ 0).obj G) :=
    CochainComplex.isKFlat_single_of_flat G 0
  refine Sheaf.cochainComparison_isIso_of_flat_kflat R S v _ ?_
    (CochainComplex.isKFlat_mappingCone f)
  have transport {X Y : SheafOfModules.{w} (ringCatSheaf R)} (e : X ≅ Y)
      [PreservesFiniteLimits (tensorLeft X)] : _root_.Flat R Y := by
    have : PreservesFiniteLimits (tensorLeft Y) :=
      preservesFiniteLimits_of_natIso ((tensoringLeft _).mapIso e)
    exact ⟨inferInstance, inferInstance⟩
  intro i
  by_cases hi : i = 0
  · subst i
    have := Stacks.CochainComplex.mappingCone.isIso_inr_f f 0
      ((CochainComplex.isStrictlyLE_iff P 0).mp inferInstance _ (by decide))
    exact transport ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).symm ≪≫
      asIso ((CochainComplex.mappingCone.inr f).f 0))
  · have he : i + 1 + (-1) = i := by omega
    have := Stacks.CochainComplex.mappingCone.isIso_inl_v f (i + 1) i he
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 G i hi)
    have := hp (i + 1)
    exact transport (asIso ((CochainComplex.mappingCone.inl f).v (i + 1) i he))

end HodgeAtoms.Stack
