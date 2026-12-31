module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.CategoryTheory.Abelian.FreydMitchell
public import Mathlib.Data.FinEnum.Option
public import Mathlib.RingTheory.Henselian
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.universal_square_base_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.bf_square_zero_lift_naturality_of_cotangent_hom
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.lift_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.square_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.universal_square_open_transform
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image





set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening






set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g



/-- Compatibility of an obstruction-group equivalence family with 2-isomorphisms
`α : g₁ ≅ g₂` between maps from an affine test scheme into the moduli stack. -/
@[blueprint "dm_obstruction_equiv_two_iso_compat"]
def dmObstructionEquivTwoIsoCompat
    {S Y : Scheme.{u}} {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (E : Der moduli.X) (TY : Modules (schemeStack Y))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY) : Prop :=
  let U := twoFibreProductStack p q
  let π : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  ∀ (T : Over S) [IsAffine T.left]
    (g₁ g₂ : StackOver.Hom (schemeOverStack T) moduli)
    (α : Cell(schemeStack T.left, moduli.X; g₁.left, g₂.left))
    (J : Modules (schemeStack T.left))
    (hJ : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T.left).toSchPseudofunctor)) J)
    (i : ℤ),
    let T' := schemeStack T.left
    let hT := schemeStack_isDeligneMumford T.left
    let idT : StackInGroupoids.Hom T' T' := Pseudofunctor.StrongTrans.id T'.toSchPseudofunctor
    let P₁ := twoFibreProductStack π g₁.left
    let P₂ := twoFibreProductStack π g₂.left
    let r₁ : StackInGroupoids.Hom P₁ U := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π g₁.left
    let r₂ : StackInGroupoids.Hom P₂ U := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π g₂.left
    let f₁ : StackInGroupoids.Hom P₁ (schemeStack Y) := r₁.vcomp F
    let f₂ : StackInGroupoids.Hom P₂ (schemeStack Y) := r₂.vcomp F
    let π₁ : StackInGroupoids.Hom P₁ T' := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π g₁.left
    let π₂ : StackInGroupoids.Hom P₂ T' := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π g₂.left
    let hP₁ := dmStackFibreProduct_isDeligneMumford π g₁.left hU hM hT
    let hP₂ := dmStackFibreProduct_isDeligneMumford π g₂.left hU hM hT
    ∀ (v : StackInGroupoids.Hom P₂ P₁)
      (er : Cell(P₂, U; v.vcomp r₁, r₂))
      (eπ : Cell(P₂, T'; v.vcomp π₁, π₂)),
      Bicategory.whiskerRight (B := SchPseudofunctor.{u}) er.hom π ≫
          (twoFibreProductComm.{u, u + 1} π g₂.left).hom =
        (Pseudofunctor.StrongTrans.associator v r₁ π).hom ≫
          Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) v
            (twoFibreProductComm.{u, u + 1} π g₁.left).hom ≫
          (Pseudofunctor.StrongTrans.associator v π₁ g₁.left).inv ≫
          Bicategory.whiskerRight (B := SchPseudofunctor.{u}) eπ.hom g₁.left ≫
          Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) π₂ α.hom →
      let ef : Cell(P₂, schemeStack Y; v.vcomp f₁, f₂) :=
        (Pseudofunctor.StrongTrans.associator v r₁ F).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) er F
      let eπ' : Cell(P₂, T'; v.vcomp π₁, π₂.vcomp idT) :=
        eπ ≪≫ (Pseudofunctor.StrongTrans.rightUnitor π₂).symm
      let idInv : dmModulePullbackObj hT hT idT J ⟶ J := (dmModulePullbackIdIso hT J).inv
      let π₂IdInv :
          dmModulePullbackObj hT hP₂ π₂ (dmModulePullbackObj hT hT idT J) ⟶
            dmModulePullbackObj hT hP₂ π₂ J :=
        (Sheaf.modulePullback.{u + 1}
          (structureSheafCommRing T'.toSchPseudofunctor)
          (structureSheafCommRing P₂.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism π₂ hT hP₂)).map idInv
      let coeffMap :
          dmModulePullbackObj (SDM Y) hP₂ f₂ TY ⊗
              dmModulePullbackObj hT hP₂ π₂ (dmModulePullbackObj hT hT idT J) ⟶
            dmModulePullbackObj (SDM Y) hP₂ f₂ TY ⊗ dmModulePullbackObj hT hP₂ π₂ J :=
        𝟙 (dmModulePullbackObj (SDM Y) hP₂ f₂ TY) ⊗ₘ π₂IdInv
      ∀ x : dmExtGroup hM hT g₁.left E J i,
        let twoM : (dmStackDerivedPullback g₂.left hM hT).obj E ⟶
            (dmStackDerivedPullback g₁.left hM hT).obj E :=
          (dmEtaleDerivedTwoMorphism hM hT α).inv.app E
        let x' : (dmStackDerivedPullback g₁.left hM hT).obj E ⟶
            (DerivedCategory.singleFunctor (Modules T') (-i)).obj J := x
        let z : 𝟙_ (Der P₂) ⟶
            (DerivedCategory.singleFunctor (Modules P₂) (-i)).obj
              (dmModulePullbackObj (SDM Y) hP₂ f₂ TY ⊗
                dmModulePullbackObj hT hP₂ π₂ (dmModulePullbackObj hT hT idT J)) :=
          dmCohomBaseChangeMap (SDM Y) hT hT hP₁ hP₂ idT f₁ f₂ π₁ π₂ v ef eπ'
            TY J i ((e.equivAt T g₁ J hJ i).toFun x)
        (e.equivAt T g₂ J hJ i).toFun
          (show dmExtGroup hM hT g₂.left E J i from twoM ≫ x') =
        (show dmCohomGroup (SDM Y) hT hP₂ f₂ π₂ TY J i from
          z ≫ (DerivedCategory.singleFunctor (Modules P₂) (-i)).map coeffMap)

end HodgeAtoms.Stack
