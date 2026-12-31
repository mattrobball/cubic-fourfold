module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_tensor_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tensor_map_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_tensor_attach

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open Functor.LaxMonoidal Functor.OplaxMonoidal

set_option synthInstance.maxSize 512
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_tensor_square"]
theorem dmTraceKernel_tensor_square
    {Y T T₁ P P₁ : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (u : StackInGroupoids.Hom T₁ T)
    (f : StackInGroupoids.Hom P Y) (f₁ : StackInGroupoids.Hom P₁ Y)
    (t : StackInGroupoids.Hom P T) (t₁ : StackInGroupoids.Hom P₁ T₁)
    (v : StackInGroupoids.Hom P₁ P)
    (ef : Cell(P₁, Y; v.vcomp f, f₁)) (et : Cell(P₁, T; v.vcomp t, t₁.vcomp u))
    (TY : DifferentialStackModules Y) (J : DifferentialStackModules T) (i : ℤ) :
    let A := SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Ret[P]))
    let A₁ := SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Ret[P₁]))
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure (Ret[P])
    letI : MonoidalCategory (DerivedCategory A₁) := derived_monoidal_structure (Ret[P₁])
    let L := dmStackDerivedPullback t hT hP
    let L₁ := dmStackDerivedPullback t₁ hT₁ hP₁
    let φ := inducedEtaleRingedToposMorphism v hP hP₁
    let F := ringedToposTotalLeftPullback (Ret[P]) (Ret[P₁]) φ
    letI : F.Monoidal := (pullback_symmetric_monoidal _ _ φ).toMonoidal
    let J₁ := dmModulePullbackObj hT hT₁ u J
    let B := (DerivedCategory.singleFunctor (DifferentialStackModules T) (-i)).obj J
    let Z := dmModulePullbackObj hY hP f TY ⊗ dmModulePullbackObj hT hP t J
    let Z₁ := dmModulePullbackObj hY hP₁ f₁ TY ⊗ dmModulePullbackObj hT₁ hP₁ t₁ J₁
    let S := DerivedCategory.singleFunctor A (-i)
    let S₁ := DerivedCategory.singleFunctor A₁ (-i)
    let b := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism u hT hT₁) (-i) J
    let w := ringedToposSinglePullbackComparison φ (-i) Z ≫
      S₁.map (dmPullbackTensorBaseChangeMap hY hT hT₁ hP hP₁ u f f₁ t t₁ v ef et TY J)
    let s := (dmDerivedPullbackCompIso t v hT hP hP₁).symm ≪≫
      dmEtaleDerivedTwoMorphism hT hP₁ et ≪≫ dmDerivedPullbackCompIso u t₁ hT hT₁ hP₁
    let W := dmModulePullbackObj hY hP f TY
    let W₁ := dmModulePullbackObj hY hP₁ f₁ TY
    let V := (DerivedCategory.singleFunctor A 0).obj W
    let V₁ := (DerivedCategory.singleFunctor A₁ 0).obj W₁
    let α := (etaleModuleCompIso f v hY hP hP₁).inv.app TY ≫
      (etaleModuleTwoIso ef hY hP₁).hom.app TY
    let m := ringedToposSinglePullbackComparison φ 0 W ≫ (DerivedCategory.singleFunctor A₁ 0).map α
    let p := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hP) (-i) J
    let q := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t₁ hT₁ hP₁) (-i) J₁
    ∀ (hW : _root_.Flat.{1} (Ret[P]) W) (hW₁ : _root_.Flat.{1} (Ret[P₁]) W₁),
    F.map (flatSingleTensorCoefficientMap (Ret[P]) W hW (-i)
      (dmModulePullbackObj hT hP t J) p) ≫ w =
      δ F V (L.obj B) ≫ (m ⊗ₘ (s.hom.app B ≫ L₁.map b)) ≫
        flatSingleTensorCoefficientMap (Ret[P₁]) W₁ hW₁ (-i)
          (dmModulePullbackObj hT₁ hP₁ t₁ J₁) q := by
  refine fun hW hW₁ => ?_
  exact flatSingleTensorCoefficientMap_pullback (Ret[P]) (Ret[P₁])
    (inducedEtaleRingedToposMorphism v hP hP₁)
    (V := dmModulePullbackObj hY hP f TY) (V' := dmModulePullbackObj hY hP₁ f₁ TY)
    (N := dmModulePullbackObj hT hP t J)
    (N' := dmModulePullbackObj hT₁ hP₁ t₁ (dmModulePullbackObj hT hT₁ u J))
    hW hW₁ _ _ (-i)
    (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hP) (-i) J)
    (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t₁ hT₁ hP₁)
      (-i) (dmModulePullbackObj hT hT₁ u J))
    _ (dmPullbackTensorBaseChangeMap hY hT hT₁ hP hP₁ u f f₁ t t₁ v ef et TY J)
    (dmTraceKernel_tensor_map_eq hY hT hT₁ hP hP₁ u f f₁ t t₁ v ef et TY J)
    ((dmTraceKernel_single_square hT hT₁ hP hP₁ u t t₁ v et J (-i)).trans
      (Category.assoc _ _ _).symm)

end HodgeAtoms.Stack
