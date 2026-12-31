module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartConormalModuleMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartConormalModuleMap
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

attribute [local irreducible] SheafOfModules.pullback
attribute [local irreducible] SheafOfModules.pullbackPushforwardAdjunction
attribute [local irreducible] Sheaf.modulePullbackDirectImageAdjunction

/-- Two heterogeneous equalities with heterogeneously equal endpoints are equivalent. -/
theorem heq_iff_of_heq {α₁ α₂ β₁ β₂ : Sort _} {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂}
    (h₁ : HEq a₁ a₂) (h₂ : HEq b₁ b₂) : HEq a₁ b₁ ↔ HEq a₂ b₂ :=
  ⟨fun h => h₁.symm.trans (h.trans h₂), fun h => h₁.trans (h.trans h₂.symm)⟩

/-- Changing propositional sheafification and sheaf-composition instances preserves the underlying
adjoint mate up to `HEq`. -/
theorem modulePullbackMate_heq_of_instances_class
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {a₁ a₂ : J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})}
    {b₁ b₂ : K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})}
    {c₁ c₂ : HasWeakSheafify K AddCommGrpCat.{u + 1}}
    {d₁ d₂ : K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}}
    {hJ₁ : J.HasSheafCompose (forget AddCommGrpCat.{u + 1})}
    {hK₁ : K.HasSheafCompose (forget AddCommGrpCat.{u + 1})}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {g₁ g₂ : Sheaf.RingedToposMorphism R S} (hg : g₁ = g₂)
    {I₁ : SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ R a₁)}
    {I₂ : SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ R a₂)} (hI : HEq I₁ I₂)
    {Q₁ : SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ S b₁)}
    {Q₂ : SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ S b₂)} (hQ : HEq Q₁ Q₂)
    {m₁ : (@Sheaf.modulePullback.{u + 1} _ _ _ _ J K a₁ b₁ c₁ d₁ R S g₁).obj I₁ ⟶ Q₁}
    {m₂ : (@Sheaf.modulePullback.{u + 1} _ _ _ _ J K a₂ b₂ c₂ d₂ R S g₂).obj I₂ ⟶ Q₂}
    (hm : HEq m₁ m₂)
    {hEq : @Sheaf.moduleDirectImage _ _ _ _ J K R S g₁ ⋙
        (SheafOfModules.toSheaf (@ringCatSheaf _ _ _ R a₁) ⋙
          @sheafCompose _ _ _ _ _ _ J (forget AddCommGrpCat.{u + 1}) hJ₁) =
      ((SheafOfModules.toSheaf (@ringCatSheaf _ _ _ S b₁) ⋙
          @sheafCompose _ _ _ _ _ _ K (forget AddCommGrpCat.{u + 1}) hK₁) ⋙
        g₁.geometric.R)} :
    HEq
      ((SheafOfModules.toSheaf (@ringCatSheaf _ _ _ R a₁) ⋙
          @sheafCompose _ _ _ _ _ _ J (forget AddCommGrpCat.{u + 1}) hJ₁).map
        ((@Sheaf.modulePullbackDirectImageAdjunction.{u + 1} _ _ _ _ J K a₁ b₁ c₁ d₁ R S g₁).homEquiv
          I₁ Q₁ m₁) ≫
        (eqToIso hEq).hom.app Q₁)
      (@Sheaf.modulePullbackMateOnTypes _ _ _ _ J K a₂ b₂ c₂ d₂ R S g₂ I₂ Q₂ m₂) := by
  have ha : a₁ = a₂ := Subsingleton.elim _ _
  have hb : b₁ = b₂ := Subsingleton.elim _ _
  have hc : c₁ = c₂ := Subsingleton.elim _ _
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  subst ha hb hc hd hg
  cases eq_of_heq hI
  cases eq_of_heq hQ
  cases eq_of_heq hm
  have : J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1}) := a₁
  have : K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1}) := b₁
  have : HasWeakSheafify K AddCommGrpCat.{u + 1} := c₁
  have : K.WEqualsLocallyBijective AddCommGrpCat.{u + 1} := d₁
  exact heq_of_eq (Sheaf.modulePullbackMateOnTypes_apply g₁ I₁ Q₁ m₁).symm

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.ringedInverseImage
  structureSheafCommRing SheafOfModules.pushforward SheafOfModules.toSheaf
  Sheaf.moduleDirectImage Sheaf.modulePullback

/-- `isChartConormalModuleMap` is equivalent to heterogeneous equality of
`modulePullbackMateOnTypes`. -/
theorem isChartConormalModuleMap_iff_mateHeq {U P : Scheme.{u}} (i : U ⟶ P)
    (k : (Sheaf.modulePullback.{u + 1} _ _
        (⟨(inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).geometric, 𝟙 _⟩ :
          Sheaf.RingedToposMorphism (EtaleRing P)
            ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism (schemeStackMap i)
              (SDM P) (SDM U)).geometric).obj (EtaleRing P)))).obj
          ((normalChartEtaleModule P).obj i.ker.sheaf) ≅
      cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).structureMap)
    (m : (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj
            ((normalChartEtaleModule P).obj i.ker.sheaf) ⟶
      cotangentKernelInQuotientRing.{u + 1}
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).structureMap) :
    isChartConormalModuleMap i k m ↔
      let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
      let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
      let t : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
      let I := (normalChartEtaleModule P).obj i.ker.sheaf
      let L := cotangentKernelInSourceRing.{u + 1} g.structureMap
      let Q := cotangentKernelInQuotientRing.{u + 1} g.structureMap
      let ψ := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map g.structureMap ≫
        (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app (ringCatSheaf (EtaleRing U))
      letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
        PresheafOfModules.instIsRightAdjointPushforward _
      letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) ψ).IsRightAdjoint :=
        SheafOfModules.instIsRightAdjointPushforward _
      HEq (Sheaf.modulePullbackMateOnTypes g I Q m)
        (Sheaf.modulePullbackMateOnTypes t I ((SheafOfModules.pushforward ψ).obj Q)
          (k.hom ≫
            (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).unit.app L)) := by
  unfold isChartConormalModuleMap
  exact heq_iff_of_heq
    (modulePullbackMate_heq_of_instances_class rfl HEq.rfl HEq.rfl HEq.rfl)
    (modulePullbackMate_heq_of_instances_class rfl HEq.rfl HEq.rfl HEq.rfl)

/-- `isChartConormalModuleMap` implies heterogeneous equality of `modulePullbackMateOnTypes`. -/
theorem mateHeq_of_isChartConormalModuleMap {U P : Scheme.{u}} (i : U ⟶ P)
    (k : (Sheaf.modulePullback.{u + 1} _ _
        (⟨(inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).geometric, 𝟙 _⟩ :
          Sheaf.RingedToposMorphism (EtaleRing P)
            ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism (schemeStackMap i)
              (SDM P) (SDM U)).geometric).obj (EtaleRing P)))).obj
          ((normalChartEtaleModule P).obj i.ker.sheaf) ≅
      cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).structureMap)
    (m : (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj
            ((normalChartEtaleModule P).obj i.ker.sheaf) ⟶
      cotangentKernelInQuotientRing.{u + 1}
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).structureMap)
    (hm : isChartConormalModuleMap i k m) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let t : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let I := (normalChartEtaleModule P).obj i.ker.sheaf
    let L := cotangentKernelInSourceRing.{u + 1} g.structureMap
    let Q := cotangentKernelInQuotientRing.{u + 1} g.structureMap
    let ψ := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map g.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app (ringCatSheaf (EtaleRing U))
    letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) ψ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    HEq (Sheaf.modulePullbackMateOnTypes g I Q m)
      (Sheaf.modulePullbackMateOnTypes t I ((SheafOfModules.pushforward ψ).obj Q)
        (k.hom ≫
          (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).unit.app L)) :=
  (isChartConormalModuleMap_iff_mateHeq i k m).1 hm

end HodgeAtoms.Stack
