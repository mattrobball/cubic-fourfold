module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_iso_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.SignFamily.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.SignFamily.defs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false

local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Compatibility of an obstruction-group equivalence family with 2-isomorphisms of test
maps is preserved by postcomposing the family with a degreewise sign. -/
theorem dmObstructionEquivTwoIsoCompat_sign
    {S Y : Scheme.{u}} {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (E : Der moduli.X) (TY : Modules (schemeStack Y))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)) E TY)
    (neg : ℤ → Bool) :
    (let Compat : DmObstructionGroupEquivalences (moduli := moduli)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)) E TY → Prop :=
      fun e' =>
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
                dmModulePullbackObj (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)) hP₂ f₂ TY ⊗
                    dmModulePullbackObj hT hP₂ π₂ (dmModulePullbackObj hT hT idT J) ⟶
                  dmModulePullbackObj (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)) hP₂ f₂ TY ⊗ dmModulePullbackObj hT hP₂ π₂ J :=
              𝟙 (dmModulePullbackObj (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)) hP₂ f₂ TY) ⊗ₘ π₂IdInv
            ∀ x : dmExtGroup hM hT g₁.left E J i,
              let twoM : (dmStackDerivedPullback g₂.left hM hT).obj E ⟶
                  (dmStackDerivedPullback g₁.left hM hT).obj E :=
                (dmEtaleDerivedTwoMorphism hM hT α).inv.app E
              let x' : (dmStackDerivedPullback g₁.left hM hT).obj E ⟶
                  (DerivedCategory.singleFunctor (Modules T') (-i)).obj J := x
              let z : 𝟙_ (Der P₂) ⟶
                  (DerivedCategory.singleFunctor (Modules P₂) (-i)).obj
                    (dmModulePullbackObj (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)) hP₂ f₂ TY ⊗
                      dmModulePullbackObj hT hP₂ π₂ (dmModulePullbackObj hT hT idT J)) :=
                dmCohomBaseChangeMap (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)) hT hT hP₁ hP₂ idT f₁ f₂ π₁ π₂ v ef eπ'
                  TY J i ((e'.equivAt T g₁ J hJ i).toFun x)
              (e'.equivAt T g₂ J hJ i).toFun
                (show dmExtGroup hM hT g₂.left E J i from twoM ≫ x') =
              (show dmCohomGroup (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)) hT hP₂ f₂ π₂ TY J i from
                z ≫ (DerivedCategory.singleFunctor (Modules P₂) (-i)).map coeffMap);
    Compat e → Compat (e.sign neg)) := by
  intro Compat h
  dsimp only [Compat] at h ⊢
  intro T hTaff g₁ g₂ α J hJ i v er eπ hcoh x
  have hx := h T g₁ g₂ α J hJ i v er eπ hcoh x
  cases hni : neg i
  · simp only [hni, Bool.false_eq_true, ↓reduceIte, DmObstructionGroupEquivalences.sign_equivAt]
    exact hx
  · simp only [hni, ↓reduceIte, DmObstructionGroupEquivalences.sign_equivAt]
    rw [dmCohomBaseChangeMap_neg, Preadditive.neg_comp]
    rw [hx]

end HodgeAtoms.Stack
