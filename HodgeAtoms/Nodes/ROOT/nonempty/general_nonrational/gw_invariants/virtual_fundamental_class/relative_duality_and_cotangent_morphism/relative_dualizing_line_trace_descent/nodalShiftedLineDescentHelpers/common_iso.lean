module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.transitionPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleLine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => schemeStack_isDeligneMumford T
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

private def cellOfEq {X Y : StackInGroupoids.{u}} {g₁ g₂ : StackInGroupoids.Hom X Y}
    (h : g₁ = g₂) : Cell(X, Y; g₁, g₂) :=
  @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
    (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) g₁ g₂ h

private theorem schemeStackMap_vcomp_eq {A B C : Scheme.{u}} {g : A ⟶ B} {h : B ⟶ C} {k : A ⟶ C}
    (hw : g ≫ h = k) :
    (schemeStackMap g).vcomp (schemeStackMap h) = schemeStackMap k :=
  (schemeStackMap_comp_eq g h).symm.trans (congrArg schemeStackMap hw)

private theorem etalePullback_leftUnit_cancel {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (L : Mod[X]) :
    (etalePullbackTwoIso hX hY (Bicategory.leftUnitor (a := Y.toSchPseudofunctor)
        (b := X.toSchPseudofunctor) g).symm).hom.app L ≫
      (etaleModuleCompIso g (Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor) hX hY hY).hom.app L ≫
      (etaleModuleIdIso Y hY).hom.app
        ((Sheaf.modulePullback.{u + 1} (Oet[X]) (Oet[Y]) E[g, hX, hY]).obj L) = 𝟙 _ := by
  have ht := etaleModule_leftUnit_cancel hX hY g L
  rw [etaleModuleTwoIso_eq] at ht
  rw [etalePullbackTwoIso_eq]
  exact ht

private theorem etalePullbackCell_schemeId_cancel {C T : Scheme.{u}}
    (k : T ⟶ C) (L : Mod[schemeStack C]) :
    (etalePullbackCell DM[C] DM[T] DM[T] (schemeStackMap k) (schemeStackMap (𝟙 T))
        (cellOfEq (schemeStackMap_vcomp_eq (Category.id_comp k)).symm)).hom.app L ≫
      (etalePullbackTwoIso DM[T] DM[T] (cellOfEq (schemeStackMap_id_eq T))).hom.app
        ((P(E[schemeStackMap k, DM[C], DM[T]])).obj L) ≫
      (etaleModuleIdIso (schemeStack T) DM[T]).hom.app
        ((P(E[schemeStackMap k, DM[C], DM[T]])).obj L) = 𝟙 _ := by
  have h1 := congrArg (fun α => α.hom.app L)
    (etalePullbackCompIso_whiskerRight DM[C] DM[T] DM[T] (schemeStackMap k)
      (cellOfEq (schemeStackMap_id_eq T)))
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app] at h1
  have hcell :
      (etalePullbackTwoIso DM[C] DM[T]
          (cellOfEq (schemeStackMap_vcomp_eq (Category.id_comp k)).symm)).hom.app L ≫
        (etalePullbackTwoIso DM[C] DM[T]
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (cellOfEq (schemeStackMap_id_eq T)) (schemeStackMap k))).hom.app L =
      (etalePullbackTwoIso DM[C] DM[T]
          (Bicategory.leftUnitor (schemeStackMap k)).symm).hom.app L := by
    rw [← NatTrans.comp_app, ← Iso.trans_hom, ← etalePullbackTwoIso_trans]
    congr 2
  rw [etalePullbackCell_hom_app, Category.assoc,
    ← Category.assoc ((etaleModuleCompIso _ _ _ _ _).hom.app L),
    ← h1, ← Category.assoc ((etalePullbackTwoIso _ _ _).hom.app L), ← Category.assoc, hcell, Category.assoc]
  exact etalePullback_leftUnit_cancel DM[C] DM[T] (schemeStackMap k) L

/-- The line transition is unchanged by a cartesian identification over the identity. -/
theorem transitionOfCommonPullback_of_iso {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {T : Scheme.{u}} {k : T ⟶ U.curve} {l : T ⟶ V.curve}
    (D D' : NodalCommonPullbackData U V T k l)
    (m : D'.curve ⟶ D.curve) (hmU : m ≫ D.toU = D'.toU) (hmV : m ≫ D.toV = D'.toV)
    (hsect : D'.sect ≫ m = 𝟙 T ≫ D.sect) (sqm : IsPullback m D'.proj D.proj (𝟙 T)) :
    (transitionOfCommonPullback D').hom = (transitionOfCommonPullback D).hom := by
  have hmap := transitionOfCommonPullback_of_map (𝟙 T) (Category.id_comp k)
    (Category.id_comp l) D D' m hmU hmV hsect sqm
  let I := etalePullbackTwoIso DM[T] DM[T] (cellOfEq (schemeStackMap_id_eq T)) ≪≫
    etaleModuleIdIso (schemeStack T) DM[T]
  have hu := etalePullbackCell_schemeId_cancel k U.etaleLine
  have hv := etalePullbackCell_schemeId_cancel l V.etaleLine
  have hnat := I.hom.naturality (transitionOfCommonPullback D).hom
  rw [hmap]
  apply (cancel_epi ((etalePullbackCell DM[U.curve] DM[T] DM[T] (schemeStackMap k)
    (schemeStackMap (𝟙 T)) (cellOfEq (schemeStackMap_vcomp_eq (Category.id_comp k)).symm)).inv.app U.etaleLine)).mp
  erw [Iso.inv_hom_id_app_assoc]
  have aux {A B : Mod[schemeStack T]} (e : A ≅ B) (b : B ⟶ A)
      (h : e.hom ≫ b = 𝟙 _) : e.inv = b := by
    rw [← Category.id_comp b, ← e.inv_hom_id, Category.assoc, h, Category.comp_id]
  have eu := aux ((etalePullbackCell DM[U.curve] DM[T] DM[T] (schemeStackMap k)
    (schemeStackMap (𝟙 T)) (cellOfEq (schemeStackMap_vcomp_eq (Category.id_comp k)).symm)).app U.etaleLine)
    (I.hom.app _) hu
  have ev := aux ((etalePullbackCell DM[V.curve] DM[T] DM[T] (schemeStackMap l)
    (schemeStackMap (𝟙 T)) (cellOfEq (schemeStackMap_vcomp_eq (Category.id_comp l)).symm)).app V.etaleLine)
    (I.hom.app _) hv
  simp only [Iso.app_inv] at eu ev
  erw [eu, ev]
  exact hnat
end HodgeAtoms
