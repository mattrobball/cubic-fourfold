module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartConormalModuleMap
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointRange
/-!
# The étale conormal module of a kernel comparison
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local irreducible] SheafOfModules.pullback
attribute [local irreducible] SheafOfModules.pullbackPushforwardAdjunction
attribute [local irreducible] Sheaf.modulePullbackDirectImageAdjunction

/-- For an identity-site ring-sheaf morphism equal to the identity, the inverse of the
left-adjoint identity isomorphism agrees on underlying sheaves of types with the unit
of the adjunction. -/
private theorem leftAdjointIdIso_inv_underlying_eq_unit
    {D : Type (u + 1)} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    {A : Sheaf K CommRingCat.{u + 1}}
    (α : ringCatSheaf A ⟶
      ((Functor.id D).sheafPushforwardContinuous RingCat.{u + 1} K K).obj (ringCatSheaf A))
    (hα : α = 𝟙 (ringCatSheaf A))
    {F : SheafOfModules.{u + 1} (ringCatSheaf A) ⥤ SheafOfModules.{u + 1} (ringCatSheaf A)}
    (adj : F ⊣ SheafOfModules.pushforward (F := 𝟭 D) α)
    (Y : SheafOfModules.{u + 1} (ringCatSheaf A)) :
    let eα : SheafOfModules.pushforward (F := 𝟭 D) α ≅
        𝟭 (SheafOfModules.{u + 1} (ringCatSheaf A)) :=
      SheafOfModules.pushforwardCongr hα ≪≫ SheafOfModules.pushforwardId (ringCatSheaf A)
    let UA := SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})
    UA.map ((adj.leftAdjointIdIso eα).inv.app Y) = UA.map (adj.unit.app Y) := by
  intro eα UA
  subst hα
  refine Sheaf.hom_ext (NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun x => ?_))
  have h1 := congrArg (fun f : Y ⟶ F.obj Y => (f.val.app V).hom x)
    (Adjunction.leftAdjointIdIso_inv_app adj eα Y)
  exact h1.trans (SheafOfModules.pushforwardCongr_hom_app_val_app rfl (F.obj Y) V
    (((adj.unit.app Y).val.app V).hom x))

/-- Extending scalars along the structure map of a ringed-topos morphism turns an isomorphism
with the source cotangent kernel into an isomorphism with the quotient cotangent kernel whose
underlying adjoint mate matches the composition with the extension-of-scalars unit. -/
private theorem exists_modulePullback_cotangentKernelIso
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (g : Sheaf.RingedToposMorphism R S)
    (I : SheafOfModules.{u + 1} (ringCatSheaf R)) :
    let A := (Sheaf.ringedInverseImage g.geometric).obj R
    let t : Sheaf.RingedToposMorphism R A := ⟨g.geometric, 𝟙 A⟩
    let L := cotangentKernelInSourceRing.{u + 1} g.structureMap
    let Q := cotangentKernelInQuotientRing.{u + 1} g.structureMap
    let ψ := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map g.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app (ringCatSheaf S)
    letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 D) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 D) ψ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    ∀ (k : (Sheaf.modulePullback.{u + 1} R A t).obj I ≅ L),
      ∃ m : (Sheaf.modulePullback.{u + 1} R S g).obj I ≅ Q,
        HEq (Sheaf.modulePullbackMateOnTypes g I Q m.hom)
          (Sheaf.modulePullbackMateOnTypes t I
            ((SheafOfModules.pushforward (F := 𝟭 D) ψ).obj Q)
            (k.hom ≫
              (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 D) ψ).unit.app L)) := by
  intro A t L Q ψ k
  have : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 D) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  have : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 D) ψ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  let α := Sheaf.modulePullbackRingMap t
  have : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  have : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 D) α).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  let X := (Sheaf.moduleInverseImage g.geometric R).obj I
  let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{u + 1})
  let UA := SheafOfModules.toSheaf (ringCatSheaf A) ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})
  let US := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})
  let Pψ := SheafOfModules.pullback.{u + 1} (F := 𝟭 D) ψ
  let Rψ := SheafOfModules.pushforward.{u + 1} (F := 𝟭 D) ψ
  let E := SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 D) ψ
  let adjT := SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 D) α
  have hα : α = 𝟙 (ringCatSheaf A) := by
    ext V x
    simp only [α, Sheaf.modulePullbackRingMap, t]
    rfl
  let eα : SheafOfModules.pushforward (F := 𝟭 D) α ≅
      𝟭 (SheafOfModules.{u + 1} (ringCatSheaf A)) :=
    SheafOfModules.pushforwardCongr hα ≪≫ SheafOfModules.pushforwardId (ringCatSheaf A)
  let θF : SheafOfModules.pullback.{u + 1} (F := 𝟭 D) α ≅
      𝟭 (SheafOfModules.{u + 1} (ringCatSheaf A)) :=
    adjT.leftAdjointIdIso eα
  have hθF_under := leftAdjointIdIso_inv_underlying_eq_unit α hα adjT X
  let k' : (SheafOfModules.pullback.{u + 1} (F := 𝟭 D) α).obj X ≅ L := k
  let kIso : X ≅ L := (θF.app X).symm ≪≫ k'
  let mIso : (Sheaf.modulePullback.{u + 1} R S g).obj I ≅ Q := Pψ.mapIso kIso
  refine ⟨mIso, heq_of_eq ?_⟩
  let m' : (Sheaf.modulePullback.{u + 1} R A t).obj I ⟶ Rψ.obj Q := k.hom ≫ E.unit.app L
  rw [Sheaf.modulePullbackMateOnTypes_unit g I Q mIso.hom,
      Sheaf.modulePullbackMateOnTypes_unit t I (Rψ.obj Q) m',
      Sheaf.modulePullbackUnitOnTypes_geometricMate g I,
      Sheaf.modulePullbackUnitOnTypes_geometricMate t I,
      ← Adjunction.homEquiv_naturality_right (adj := g.geometric.adj),
      ← Adjunction.homEquiv_naturality_right (adj := g.geometric.adj)]
  have hUS_map : ∀ {Y₁ Y₂ : SheafOfModules.{u + 1} (ringCatSheaf S)} (f : Y₁ ⟶ Y₂),
      US.map f = UA.map (Rψ.map f) := fun _ => rfl
  have hab : Sheaf.modulePullbackUnitUnderlyingMap g I ≫ US.map mIso.hom =
      Sheaf.modulePullbackUnitUnderlyingMap t I ≫ UA.map m' := by
    have hnat : E.unit.app X ≫ Rψ.map (Pψ.map kIso.hom) = kIso.hom ≫ E.unit.app L := by
      simpa only [Functor.id_map, Functor.comp_map] using (E.unit.naturality kIso.hom).symm
    have hkIso : kIso.hom = θF.inv.app X ≫ k'.hom := rfl
    have hunit_g : Sheaf.modulePullbackUnitUnderlyingMap g I = UA.map (E.unit.app X) :=
      Sheaf.modulePullbackUnitUnderlyingMap_apply g I
    have hunit_t : Sheaf.modulePullbackUnitUnderlyingMap t I = UA.map (adjT.unit.app X) :=
      Sheaf.modulePullbackUnitUnderlyingMap_apply t I
    rw [hunit_g, hunit_t]
    refine (congrArg (UA.map (E.unit.app X) ≫ ·) (hUS_map mIso.hom)).trans ?_
    refine (UA.map_comp (E.unit.app X) (Rψ.map (Pψ.map kIso.hom))).symm.trans ?_
    rw [hnat, hkIso, Category.assoc, UA.map_comp, hθF_under]
    rfl
  exact congrArg (g.geometric.adj.homEquiv (UR.obj I) _) hab

/-- Changing the propositional sheafification and sheaf-composition instances and replacing
heterogeneously equal arguments preserves the underlying adjoint mate up to `HEq`. -/
private theorem modulePullbackMate_heq_of_instances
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

/-- Equality of underlying mates `modulePullbackMateOnTypes` implies `isChartConormalModuleMap`. -/
private theorem isChartConormalModuleMap_of_mateHeq {U P : Scheme.{u}} (i : U ⟶ P)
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
            ((normalChartEtaleModule P).obj i.ker.sheaf) ⟶ comparisonIdeal i)
    (hm :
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
            (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).unit.app L))) :
    isChartConormalModuleMap i k m := by
  unfold isChartConormalModuleMap
  exact (modulePullbackMate_heq_of_instances rfl HEq.rfl HEq.rfl HEq.rfl).trans
    (hm.trans (modulePullbackMate_heq_of_instances rfl HEq.rfl HEq.rfl HEq.rfl).symm)

/-- Extending scalars along the map of structure sheaves turns an identification of the étale
kernel into an identification of the étale conormal module. -/
theorem exists_chartConormalModuleIso {U P : Scheme.{u}} (i : U ⟶ P)
    (k : (Sheaf.modulePullback.{u + 1} _ _
        (⟨(inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).geometric, 𝟙 _⟩ :
          Sheaf.RingedToposMorphism (EtaleRing P)
            ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism (schemeStackMap i)
              (SDM P) (SDM U)).geometric).obj (EtaleRing P)))).obj
          ((normalChartEtaleModule P).obj i.ker.sheaf) ≅
      cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).structureMap) :
    ∃ m : (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj
            ((normalChartEtaleModule P).obj i.ker.sheaf) ≅ comparisonIdeal i,
      isChartConormalModuleMap i k m.hom := by
  obtain ⟨m, hm⟩ := exists_modulePullback_cotangentKernelIso
    (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))
    ((normalChartEtaleModule P).obj i.ker.sheaf) k
  exact ⟨m, isChartConormalModuleMap_of_mateHeq i k m.hom hm⟩

set_option cleanup.letToHave false in
/-- For fixed kernel comparison the adjunction determines the conormal map uniquely. -/
theorem isChartConormalModuleMap.unique {U P : Scheme.{u}} (i : U ⟶ P)
    (k : (Sheaf.modulePullback.{u + 1} _ _
        (⟨(inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).geometric, 𝟙 _⟩ :
          Sheaf.RingedToposMorphism (EtaleRing P)
            ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism (schemeStackMap i)
              (SDM P) (SDM U)).geometric).obj (EtaleRing P)))).obj
          ((normalChartEtaleModule P).obj i.ker.sheaf) ≅
      cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).structureMap)
    (m m' : (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj
            ((normalChartEtaleModule P).obj i.ker.sheaf) ⟶ cotangentKernelInQuotientRing.{u+1}
              (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).structureMap)
    (h : isChartConormalModuleMap i k m) (h' : isChartConormalModuleMap i k m') :
    m = m' := by
  let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
  let I := (normalChartEtaleModule P).obj i.ker.sheaf
  let Q := cotangentKernelInQuotientRing.{u+1} g.structureMap
  apply modulePullbackMateOnTypes_injective g I Q
  unfold isChartConormalModuleMap at h h'
  exact eq_of_heq (((modulePullbackMate_heq_of_instances rfl HEq.rfl HEq.rfl HEq.rfl).symm.trans
    (h.trans h'.symm)).trans
    (modulePullbackMate_heq_of_instances rfl HEq.rfl HEq.rfl HEq.rfl))

end HodgeAtoms.Stack
