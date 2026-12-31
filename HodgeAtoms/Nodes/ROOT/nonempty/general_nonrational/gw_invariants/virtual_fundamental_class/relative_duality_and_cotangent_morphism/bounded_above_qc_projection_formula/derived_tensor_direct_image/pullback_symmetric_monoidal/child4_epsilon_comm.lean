module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

@[expose] public section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R), the degree-zero ordinary pullback unit morphism into the pulled-back cochain tensor unit has zero composition with the outgoing differential. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_epsilon_comm"]
theorem flatKFlatCochainPullbackEpsilonComm
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (k : ℤ) (hk : (ComplexShape.up ℤ).Rel 0 k) :
    letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
    (Functor.LaxMonoidal.ε (modulePullback R S φ) ≫
      (modulePullback R S φ).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).inv) ≫
      (modulePullback R S φ).map
        (((HomologicalComplex.single (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ) 0).obj
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).d 0 k) = 0 := by
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI : (SheafOfModules.pushforward α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  letI : (modulePullback R S φ).Additive := by
    have hInv : (moduleInverseImage φ.geometric R).Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (moduleInverseImage_exact φ.geometric R).2
    have hPull : (SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
    have hInv := hInv
    have hPull := hPull
    change ((moduleInverseImage φ.geometric R) ⋙
      SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive
    infer_instance
  simp

end CategoryTheory.Sheaf
