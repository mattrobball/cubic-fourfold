module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.mate_equation
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.cube_value.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.reindexed_projection.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.combined_mate.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projected_cube.api
public section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

open CategoryTheory.Sheaf DerivedCategory
open TauCeti.AlgebraicGeometry.Spaces
attribute [local irreducible] modulePullback moduleDirectImage modulePullbackDirectImageAdjunction ringedToposTotalLeftPullback
attribute [local instance] CategoryTheory.uliftCategory
set_option synthInstance.maxSize 512
open CategoryTheory CategoryTheory.Sheaf Limits DerivedCategory MonoidalCategory MonoidalClosed
attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false in
/-- The chart has a normalized conormal projection inducing the given flat section. -/
def MarkedConormalSection {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D}
    (V : D) (T : Sheaf K CommRingCat.{1})
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type 1)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T.over V)))]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).Additive] :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let U := (normalSheafChartEtaleObject chart).object
    let := chart.isClosedImmersion
    let := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
    let := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    let : (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).Additive := ⟨by intros; rfl⟩
    ∀ (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (_square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (_restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (_restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    (L' : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))
    (_d : L' ⟶ A.cotangentObject hX hS)
    (M : SheafOfModules.{1} (ringCatSheaf (T.over V)))
    (D₁ : (DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T))),
    let := derived_monoidal_structure T
    let F := Sheaf.ringedToposTotalLeftPullback R T v
    let c := derivedSheafMonoidalClosedData T
    ∀ _hD : D₁ = F.op ⋙ (@MonoidalClosed.internalHom _ _ _ c).flip.obj (𝟙_ _),
    let Q := D₁.obj (op L')
    ∀ (_z : SheafOfModules.dual M ⟶ (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{1} (ringCatSheaf T)) 1).obj Q)),
    let B := (moduleDirectImage vSlice).obj M
    let L := normalChartSliceModules hX U
    ∀ _fixes : (uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        chart.i.conormal.obj.val ≅ schemeEtaleZariskiModulePresheaf chart.U (L.obj B)) → Prop,
    let Ω := (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf
    let _lift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj Ω.val ⟶
        uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj chart.i.conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf chart.U.ringCatSheaf.obj).map
          chart.i.conormalObjIsoPullbackKer.inv.val) AddCommGrpCat.uliftFunctor.{1, 0})
        (fun Q a x => congrArg ULift.up ((chart.i.conormalObjIsoPullbackKer.inv.val.app Q).hom.map_smul a x.down))
    Prop := by
  intro R U _ _ _ _ v rEt rFl vSlice square restrictionEt restrictionFl _ L' d M D₁
    _ F c hD Q z B L fixes Ω lift
  exact ∃ x, MarkedEtaleProjection hX hS A chart B
    (fun r => ∃ u, fixes u ∧ HEq r.hom (lift ≫ u.hom)) x ∧
    MarkedSectionAfterDescent U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L' d M D₁ hD z x
end HodgeAtoms.Stack
