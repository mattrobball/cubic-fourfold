module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_degree
public noncomputable section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_single_square"]
theorem dmTraceKernel_single_square
    {T T₁ P P₁ : StackInGroupoids.{u}}
    (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (u : StackInGroupoids.Hom T₁ T)
    (t : StackInGroupoids.Hom P T) (t₁ : StackInGroupoids.Hom P₁ T₁)
    (v : StackInGroupoids.Hom P₁ P) (et : Cell(P₁, T; v.vcomp t, t₁.vcomp u))
    (J : Mod[T]) (j : ℤ) :
    let B := (DerivedCategory.singleFunctor (Mod[T]) j).obj J
    let S := DerivedCategory.singleFunctor (Mod[P₁]) j
    let m := (etaleModuleCompIso t v hT hP hP₁).inv.app J ≫
      (etaleModuleTwoIso et hT hP₁).hom.app J ≫ (etaleModuleCompIso u t₁ hT hT₁ hP₁).hom.app J
    let d := (dmDerivedPullbackCompIso t v hT hP hP₁).inv.app B ≫
      (dmEtaleDerivedTwoMorphism hT hP₁ et).hom.app B ≫
      (dmDerivedPullbackCompIso u t₁ hT hT₁ hP₁).hom.app B
    (K[v,hP,hP₁]).map (ringedToposSinglePullbackComparison E[t,hT,hP] j J) ≫
      ringedToposSinglePullbackComparison E[v,hP,hP₁] j
        ((modulePullback _ _ E[t,hT,hP]).obj J) ≫ S.map m =
    d ≫ (K[t₁,hT₁,hP₁]).map (ringedToposSinglePullbackComparison E[u,hT,hT₁] j J) ≫
      ringedToposSinglePullbackComparison E[t₁,hT₁,hP₁] j
        ((modulePullback _ _ E[u,hT,hT₁]).obj J) := by
  intro B S m d
  apply (cancel_epi ((dmDerivedPullbackCompIso t v hT hP hP₁).hom.app B)).mp
  dsimp only [d, m]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc _ _ (S.map _), ← Category.assoc _ _ (S.map _)]
  erw [dmTraceKernel_singleCompAtDegree t v hT hP hP₁ j J,
    dmTraceKernel_singleCompAtDegree u t₁ hT hT₁ hP₁ j J]
  simp only [Category.assoc, CategoryTheory.Functor.map_comp]
  erw [← Category.assoc _ (ringedToposSinglePullbackComparison E[t₁.vcomp u,hT,hP₁] j J),
    dmTraceKernel_singleTwoAtDegree hT hP₁ et j J]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app_assoc]
  erw [← S.map_comp, Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
