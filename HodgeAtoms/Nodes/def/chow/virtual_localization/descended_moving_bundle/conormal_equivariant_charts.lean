module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_unique
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.naturality_of_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

/-!
# A conormal surjection presenting an equivariant map is equivariant on charts
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

instance pullbackEqCmp₁IsIso {F Q P : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {p : StackInGroupoids.Hom P F} {hF : IsDeligneMumford F} {hP : IsDeligneMumford P}
    {N : StackFiniteLocallyFreeModule Q} :
    IsIso (Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
        H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
          ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))))) (dmModulePullback_def p hF hP))
      (stackFiniteLocallyFree_etalePullbackComparison p hF hP (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) := by
  refine Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
      ∀ (hH : H = Sheaf.modulePullback (structureSheafCommRing F.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hF hP)),
        IsIso (Eq.mpr (congrArg (fun G : DifferentialStackModules F ⥤ DifferentialStackModules P =>
            G.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
              ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))))) hH)
          (stackFiniteLocallyFree_etalePullbackComparison p hF hP (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))))
    (dmModulePullback_def p hF hP)) ?_ (dmModulePullback_def p hF hP)
  intro hH
  exact stackFiniteLocallyFree_etalePullbackComparison_iso p hF hP _

instance pullbackEqCmp₂IsIso {F Q P : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {p : StackInGroupoids.Hom P F} {hF : IsDeligneMumford F} {hP : IsDeligneMumford P}
    {N : StackFiniteLocallyFreeModule Q} :
    IsIso (Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
        H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
          ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))))) (dmModulePullback_def p hF hP))
      (stackFiniteLocallyFree_etalePullbackComparison p hF hP (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) := by
  refine Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
      ∀ (hH : H = Sheaf.modulePullback (structureSheafCommRing F.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hF hP)),
        IsIso (Eq.mpr (congrArg (fun G : DifferentialStackModules F ⥤ DifferentialStackModules P =>
            G.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
              ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))))) hH)
          (stackFiniteLocallyFree_etalePullbackComparison p hF hP (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))))
    (dmModulePullback_def p hF hP)) ?_ (dmModulePullback_def p hF hP)
  intro hH
  exact stackFiniteLocallyFree_etalePullbackComparison_iso p hF hP _

/-- The two pulled-back maps in `pullback_eq_of_equivariant` agree under the carrier isomorphism
given by the label cell: transport by the comparison isomorphisms along `p₁` and `p₂` of the map
presented by the conormal surjection agree, using the linearization equation and equivariance of `q`. -/
theorem ConormalSurjectionPresents.pullback_eq_of_equivariant_agree
    {F X Q P Z : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {i : StackInGroupoids.Hom F X} {p₁ p₂ : StackInGroupoids.Hom P F}
    {j : StackInGroupoids.Hom P Z} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z} (N : StackFiniteLocallyFreeModule Q)
    {M : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))) ≅ M)
    (q : M ⟶ dmConormalModule i hX hF)
    (lin : (dmModulePullback p₁ hF hP).obj M ≅ (dmModulePullback p₂ hF hP).obj M)
    (c : (stackFiniteLocallyFree_pullback p₂
        (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))).carrier ⟶
      (stackFiniteLocallyFree_pullback p₁
        (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))).carrier)
    (hceq : (dmModulePullback p₁ hF hP).map ε.hom ≫ lin.hom ≫
        (dmModulePullback p₂ hF hP).map ε.inv ≫ (Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
        H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) ⟶
          ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂
            (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))))))
        (dmModulePullback_def p₂ hF hP))
      (stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP
        (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) ≫
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
          (stackFiniteLocallyFree_toEtaleMap c) = (Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
        H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) ⟶
          ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁
            (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))))))
        (dmModulePullback_def p₁ hF hP))
      (stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP
        (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))))
    {b₁ : (dmModulePullback p₁ hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    {b₂ : (dmModulePullback p₂ hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (equivariant : (dmModulePullback p₁ hF hP).map q ≫ b₁ =
      lin.hom ≫ (dmModulePullback p₂ hF hP).map q ≫ b₂) :
    (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap
          ((stackFiniteLocallyFree_pullbackCarrierIso p₂ (dualPullbackIso t N).symm).hom ≫ c ≫
            (stackFiniteLocallyFree_pullbackCarrierIso p₁ (dualPullbackIso t N)).hom)) ≫
        (inv (Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
      H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))))))
      (dmModulePullback_def p₁ hF hP))
    (stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ≫
          (dmModulePullback p₁ hF hP).map ((dualPullbackEtaleIso t N).inv ≫ ε.hom ≫ q) ≫ b₁) =
      (inv (Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
      H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))))))
      (dmModulePullback_def p₂ hF hP))
    (stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ≫
          (dmModulePullback p₂ hF hP).map ((dualPullbackEtaleIso t N).inv ≫ ε.hom ≫ q) ≫ b₂) := by
  set cmp₁ := Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
      H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))))))
      (dmModulePullback_def p₁ hF hP))
    (stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))) with hcmp₁def
  haveI : IsIso cmp₁ := by
    refine Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
        ∀ (hH : H = Sheaf.modulePullback (structureSheafCommRing F.toSchPseudofunctor)
            (structureSheafCommRing P.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism p₁ hF hP)),
          IsIso (Eq.mpr (congrArg (fun G : DifferentialStackModules F ⥤ DifferentialStackModules P =>
              G.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
                ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))))) hH)
            (stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))))
      (dmModulePullback_def p₁ hF hP)) ?_ (dmModulePullback_def p₁ hF hP)
    intro hH
    exact stackFiniteLocallyFree_etalePullbackComparison_iso p₁ hF hP _
  set cmp₂ := Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
      H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))))))
      (dmModulePullback_def p₂ hF hP))
    (stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))) with hcmp₂def
  haveI : IsIso cmp₂ := by
    refine Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
        ∀ (hH : H = Sheaf.modulePullback (structureSheafCommRing F.toSchPseudofunctor)
            (structureSheafCommRing P.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism p₂ hF hP)),
          IsIso (Eq.mpr (congrArg (fun G : DifferentialStackModules F ⥤ DifferentialStackModules P =>
              G.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
                ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))))) hH)
            (stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))))
      (dmModulePullback_def p₂ hF hP)) ?_ (dmModulePullback_def p₂ hF hP)
    intro hH
    exact stackFiniteLocallyFree_etalePullbackComparison_iso p₂ hF hP _
  set cmpD₁ := Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
      H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) ⟶
        ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁
          (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))))))
      (dmModulePullback_def p₁ hF hP))
    (stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP
      (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))) with hcmpD₁def
  haveI : IsIso cmpD₁ := by
    refine Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
        ∀ (hH : H = Sheaf.modulePullback (structureSheafCommRing F.toSchPseudofunctor)
            (structureSheafCommRing P.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism p₁ hF hP)),
          IsIso (Eq.mpr (congrArg (fun G : DifferentialStackModules F ⥤ DifferentialStackModules P =>
              G.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) ⟶
                ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁
          (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))))) hH)
            (stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))))
      (dmModulePullback_def p₁ hF hP)) ?_ (dmModulePullback_def p₁ hF hP)
    intro hH
    exact stackFiniteLocallyFree_etalePullbackComparison_iso p₁ hF hP _
  set cmpD₂ := Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
      H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) ⟶
        ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂
          (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))))))
      (dmModulePullback_def p₂ hF hP))
    (stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP
      (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))) with hcmpD₂def
  haveI : IsIso cmpD₂ := by
    refine Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
        ∀ (hH : H = Sheaf.modulePullback (structureSheafCommRing F.toSchPseudofunctor)
            (structureSheafCommRing P.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism p₂ hF hP)),
          IsIso (Eq.mpr (congrArg (fun G : DifferentialStackModules F ⥤ DifferentialStackModules P =>
              G.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) ⟶
                ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂
          (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))))) hH)
            (stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))))
      (dmModulePullback_def p₂ hF hP)) ?_ (dmModulePullback_def p₂ hF hP)
    intro hH
    exact stackFiniteLocallyFree_etalePullbackComparison_iso p₂ hF hP _
  have nat1 : (dmModulePullback p₁ hF hP).map (dualPullbackEtaleIso t N).hom ≫ cmp₁ =
      cmpD₁ ≫ (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap p₁ (dualPullbackIso t N).hom)) := by
    have h := stackFiniteLocallyFree_etalePullbackComparison_naturality_of_eq p₁ hF hP
      (dmModulePullback p₁ hF hP) (dmModulePullback_def p₁ hF hP) (dualPullbackIso t N).hom
    rw [← dualPullbackEtaleIso_hom] at h
    exact h
  have nat2 : (dmModulePullback p₂ hF hP).map (dualPullbackEtaleIso t N).hom ≫ cmp₂ =
      cmpD₂ ≫ (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap p₂ (dualPullbackIso t N).hom)) := by
    have h := stackFiniteLocallyFree_etalePullbackComparison_naturality_of_eq p₂ hF hP
      (dmModulePullback p₂ hF hP) (dmModulePullback_def p₂ hF hP) (dualPullbackIso t N).hom
    rw [← dualPullbackEtaleIso_hom] at h
    exact h
  have step1 : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap p₁ (dualPullbackIso t N).hom)) ≫ inv cmp₁ =
      inv cmpD₁ ≫ (dmModulePullback p₁ hF hP).map (dualPullbackEtaleIso t N).hom := by
    calc (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
            (stackFiniteLocallyFree_toEtaleMap
              (stackFiniteLocallyFree_pullbackMap p₁ (dualPullbackIso t N).hom)) ≫ inv cmp₁
        = inv cmpD₁ ≫ cmpD₁ ≫ (SheafOfModules.restrictScalars
            (structureSheafComparison P).hom).map
            (stackFiniteLocallyFree_toEtaleMap
              (stackFiniteLocallyFree_pullbackMap p₁ (dualPullbackIso t N).hom)) ≫ inv cmp₁ := by
          rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      _ = inv cmpD₁ ≫ (dmModulePullback p₁ hF hP).map (dualPullbackEtaleIso t N).hom ≫
            cmp₁ ≫ inv cmp₁ := by
          rw [← reassoc_of% nat1]
      _ = inv cmpD₁ ≫ (dmModulePullback p₁ hF hP).map (dualPullbackEtaleIso t N).hom := by
          simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hRR2 : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap p₂ (dualPullbackIso t N).hom)) ≫
      (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap p₂ (dualPullbackIso t N).inv)) = 𝟙 _ := by
    rw [← stackFiniteLocallyFree_pullbackCarrierIso_hom,
      ← stackFiniteLocallyFree_pullbackCarrierIso_inv, ← Functor.map_comp,
      ← stackFiniteLocallyFree_toEtaleMap_comp, Iso.hom_inv_id,
      stackFiniteLocallyFree_toEtaleMap_id] <;> exact CategoryTheory.Functor.map_id _ _
  have hA2 : (dmModulePullback p₂ hF hP).map (dualPullbackEtaleIso t N).inv ≫ cmpD₂ ≫
      (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap p₂ (dualPullbackIso t N).hom)) = cmp₂ := by
    calc (dmModulePullback p₂ hF hP).map (dualPullbackEtaleIso t N).inv ≫ cmpD₂ ≫
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
            (stackFiniteLocallyFree_toEtaleMap
              (stackFiniteLocallyFree_pullbackMap p₂ (dualPullbackIso t N).hom))
        = (dmModulePullback p₂ hF hP).map (dualPullbackEtaleIso t N).inv ≫
            ((dmModulePullback p₂ hF hP).map (dualPullbackEtaleIso t N).hom ≫ cmp₂) := by
          rw [← nat2]
      _ = cmp₂ := by
          rw [← Category.assoc]
          have hs : (dmModulePullback p₂ hF hP).map (dualPullbackEtaleIso t N).inv ≫
              (dmModulePullback p₂ hF hP).map (dualPullbackEtaleIso t N).hom = 𝟙 _ := by
            rw [← Functor.map_comp, Iso.inv_hom_id] <;> exact CategoryTheory.Functor.map_id _ _
          rw [hs, Category.id_comp]
  have step2 : cmp₂ ≫ (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap p₂ (dualPullbackIso t N).inv)) =
      (dmModulePullback p₂ hF hP).map (dualPullbackEtaleIso t N).inv ≫ cmpD₂ := by
    rw [← hA2]
    simp only [Category.assoc, hRR2, Category.comp_id]
  have hpre : (dmModulePullback p₁ hF hP).map ε.hom ≫ lin.hom ≫
      (dmModulePullback p₂ hF hP).map ε.inv ≫ cmpD₂ ≫
      (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap c) = cmpD₁ := hceq
  have key : cmpD₂ ≫ (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap c) ≫ inv cmpD₁ ≫
        (dmModulePullback p₁ hF hP).map ε.hom ≫ (dmModulePullback p₁ hF hP).map q ≫ b₁ =
      (dmModulePullback p₂ hF hP).map ε.hom ≫ (dmModulePullback p₂ hF hP).map q ≫ b₂ := by
    apply (cancel_epi ((dmModulePullback p₁ hF hP).map ε.hom ≫ lin.hom ≫
      (dmModulePullback p₂ hF hP).map ε.inv)).1
    calc ((dmModulePullback p₁ hF hP).map ε.hom ≫ lin.hom ≫
          (dmModulePullback p₂ hF hP).map ε.inv) ≫
          (cmpD₂ ≫ (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
            (stackFiniteLocallyFree_toEtaleMap c) ≫ inv cmpD₁ ≫
            (dmModulePullback p₁ hF hP).map ε.hom ≫ (dmModulePullback p₁ hF hP).map q ≫ b₁)
        = (dmModulePullback p₁ hF hP).map ε.hom ≫ (dmModulePullback p₁ hF hP).map q ≫ b₁ := by
          simp only [Category.assoc]
          rw [reassoc_of% hpre, reassoc_of% (IsIso.hom_inv_id cmpD₁)] <;>
            simp only [Category.id_comp]
      _ = ((dmModulePullback p₁ hF hP).map ε.hom ≫ lin.hom ≫
            (dmModulePullback p₂ hF hP).map ε.inv) ≫
            ((dmModulePullback p₂ hF hP).map ε.hom ≫ (dmModulePullback p₂ hF hP).map q ≫
              b₂) := by
          rw [equivariant]
          have hε : (dmModulePullback p₂ hF hP).map ε.inv ≫
              (dmModulePullback p₂ hF hP).map ε.hom = 𝟙 _ := by
            rw [← Functor.map_comp, Iso.inv_hom_id] <;> exact CategoryTheory.Functor.map_id _ _
          simp only [Category.assoc]
          rw [reassoc_of% hε] <;> simp only [Category.id_comp]
  have hRHS : cmp₂ ≫ (inv cmp₂ ≫
        (dmModulePullback p₂ hF hP).map ((dualPullbackEtaleIso t N).inv ≫ ε.hom ≫ q) ≫ b₂) =
      (dmModulePullback p₂ hF hP).map ((dualPullbackEtaleIso t N).inv ≫ ε.hom ≫ q) ≫ b₂ := by
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hδ : (dmModulePullback p₁ hF hP).map (dualPullbackEtaleIso t N).hom ≫
      (dmModulePullback p₁ hF hP).map (dualPullbackEtaleIso t N).inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id] <;> exact CategoryTheory.Functor.map_id _ _
  apply (cancel_epi cmp₂).1
  rw [hRHS, stackFiniteLocallyFree_toEtaleMap_comp, stackFiniteLocallyFree_toEtaleMap_comp]
  simp only [Functor.map_comp, stackFiniteLocallyFree_pullbackCarrierIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [reassoc_of% step2, reassoc_of% step1, reassoc_of% hδ]
  try simp only [Category.id_comp]
  rw [key]

/-- Let a conormal surjection `Q₀` of `i` present a map `ε ≫ q`, and let `j` be the base change of `i`
along two morphisms `g₁` and `g₂`. Suppose that `q` commutes with a linearization given by the labels `l`
and with the two conormal base-change maps. Then on every smooth chart of `j` which maps to two smooth
charts of `i` through the two squares, the pullbacks of the values of `Q₀` agree under the labels. -/
theorem ConormalSurjectionPresents.pullback_eq_of_equivariant {F X Q P Z : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom F Q} {i : StackInGroupoids.Hom F X}
    {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z}
    {g₁ g₂ : StackInGroupoids.Hom Z X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z} (hi : Stack.IsClosedImmersion i)
    (c₁ : Cell(P, X; p₁.vcomp i, j.vcomp g₁)) (hc₁ : IsTwoCartesianWithCell i g₁ p₁ j c₁)
    (c₂ : Cell(P, X; p₂.vcomp i, j.vcomp g₂)) (hc₂ : IsTwoCartesianWithCell i g₂ p₂ j c₂)
    (smooth₁ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₁))
    (smooth₂ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₂))
    (l : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (N : StackFiniteLocallyFreeModule Q)
    {Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback t N)}
    {M : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))) ≅ M)
    (q : M ⟶ dmConormalModule i hX hF)
    (h₀ : ConormalSurjectionPresents (hF := hF) (hX := hX) Q₀
      ((dualPullbackEtaleIso t N).inv ≫ ε.hom ≫ q))
    (lin : (dmModulePullback p₁ hF hP).obj M ≅ (dmModulePullback p₂ hF hP).obj M)
    (hlin : IsQuotientModuleLinearization t p₁ p₂ hF hP (stackFiniteLocallyFree_dual N) M ε l lin)
    {b₁ : (dmModulePullback p₁ hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb₁ : IsDmConormalBaseChange hF hX hP hZ i g₁ p₁ j c₁ b₁)
    {b₂ : (dmModulePullback p₂ hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb₂ : IsDmConormalBaseChange hF hX hP hZ i g₂ p₂ j c₂ b₂)
    (equivariant : (dmModulePullback p₁ hF hP).map q ≫ b₁ =
      lin.hom ≫ (dmModulePullback p₂ hF hP).map q ≫ b₂)
    (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t)
    (B A : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (r : (Pseudofunctor.CoGrothendieck.map p₁).obj D.u ⟶ B.u) (r' : (Pseudofunctor.CoGrothendieck.map g₁).obj (schemePointObject D.t) ⟶ schemePointObject B.t)
    (hr : (Pseudofunctor.CoGrothendieck.map i).map r ≫ B.arrow =
      squareCellComponent p₁ i j g₁ c₁ D.u ≫ (Pseudofunctor.CoGrothendieck.map g₁).map D.arrow ≫ r')
    (sqr : IsPullback D.immersion (show D.u.base ⟶ B.u.base from r.base)
      (show D.T ⟶ B.T from r'.base) B.immersion)
    (s : (Pseudofunctor.CoGrothendieck.map p₂).obj D.u ⟶ A.u) (s' : (Pseudofunctor.CoGrothendieck.map g₂).obj (schemePointObject D.t) ⟶ schemePointObject A.t)
    (hs : (Pseudofunctor.CoGrothendieck.map i).map s ≫ A.arrow =
      squareCellComponent p₂ i j g₂ c₂ D.u ≫ (Pseudofunctor.CoGrothendieck.map g₂).map D.arrow ≫ s')
    (e : (Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u) ⟶ (Pseudofunctor.CoGrothendieck.map t).obj A.u)
    (he : e = squareCellComponent p₁ t p₂ t l D.u ≫ (Pseudofunctor.CoGrothendieck.map t).map s)
    (sqs : IsPullback D.immersion (show D.u.base ⟶ A.u.base from e.base)
      (show D.T ⟶ A.T from s'.base) A.immersion) :
    (dualPullbackIsoOfIso (show D.u.base ⟶ B.u.base from r.base)
        (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj B.u)) (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u)))
        (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map t).map r))).inv ≫
        (Scheme.Modules.pullback (show D.u.base ⟶ B.u.base from r.base)).map (Q₀.map B hB) ≫
          conormalCartesianMap sqr =
      (dualPullbackIsoOfIso (show D.u.base ⟶ A.u.base from e.base)
        (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj A.u)) (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u)))
        (stackFiniteLocallyFree_trans N e)).inv ≫
        (Scheme.Modules.pullback (show D.u.base ⟶ A.u.base from e.base)).map (Q₀.map A hA) ≫
          conormalCartesianMap sqs := by
  have hj : Stack.IsClosedImmersion j :=
    HodgeAtoms.isClosedImmersion_of_isTwoCartesianWithCell i g₁ p₁ j c₁ hi hc₁
  obtain ⟨Q₁, hQ₁⟩ := StackConormalSurjection.exists_pullback hi c₁ hc₁ smooth₁
    (stackFiniteLocallyFree_pullback t N) Q₀
  obtain ⟨Q₂, hQ₂⟩ := StackConormalSurjection.exists_pullback hi c₂ hc₂ smooth₂
    (stackFiniteLocallyFree_pullback t N) Q₀
  haveI : IsIso (stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso p₁ hF hP _
  haveI : IsIso (stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso p₂ hF hP _
  haveI : IsIso (stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP
      (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso p₁ hF hP _
  haveI : IsIso (stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP
      (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso p₂ hF hP _
  set cmp₁ := Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
      H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))))))
      (dmModulePullback_def p₁ hF hP))
    (stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))) with hcmp₁def
  set cmp₂ := Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
      H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))))))
      (dmModulePullback_def p₂ hF hP))
    (stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))) with hcmp₂def
  have hpres1 : ConormalSurjectionPresents (hF := hP) (hX := hZ) Q₁
      ((dualPullbackEtaleIso p₁ (stackFiniteLocallyFree_pullback t N)).inv ≫
        (inv cmp₁ ≫
          (dmModulePullback p₁ hF hP).map ((dualPullbackEtaleIso t N).inv ≫ ε.hom ≫ q) ≫ b₁)) := by
    refine ConormalSurjectionPresents.pullback hi c₁ hc₁ smooth₁ h₀ hb₁ ?_ hQ₁
    have hcmp₁ : (show (dmModulePullback p₁ hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale
              (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))) =
        cmp₁ := rfl
    rw [hcmp₁, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hpres2 : ConormalSurjectionPresents (hF := hP) (hX := hZ) Q₂
      ((dualPullbackEtaleIso p₂ (stackFiniteLocallyFree_pullback t N)).inv ≫
        (inv cmp₂ ≫
          (dmModulePullback p₂ hF hP).map ((dualPullbackEtaleIso t N).inv ≫ ε.hom ≫ q) ≫ b₂)) := by
    refine ConormalSurjectionPresents.pullback hi c₂ hc₂ smooth₂ h₀ hb₂ ?_ hQ₂
    have hcmp₂ : (show (dmModulePullback p₂ hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale
              (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) ⟶
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N)))) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP
            (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback t N))) =
        cmp₂ := rfl
    rw [hcmp₂, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  obtain ⟨c, -, hccell, hceq⟩ :=
    (isQuotientModuleLinearization_iff t p₁ p₂ hF hP (stackFiniteLocallyFree_dual N) M ε l lin).mp
      hlin
  have hsqcell : IsPullback D.immersion
      (show D.u.base ⟶ D.u.base from (squareCellComponent p₁ t p₂ t l D.u).base) (𝟙 D.T)
      D.immersion := by
    rw [squareCellComponent_base p₁ t p₂ t l D.u]
    exact IsPullback.id_vert _
  have hsqs : IsPullback D.immersion (show D.u.base ⟶ A.u.base from s.base)
      (show D.T ⟶ A.T from s'.base) A.immersion := by
    have hbase : (show D.u.base ⟶ A.u.base from e.base) =
        (show D.u.base ⟶ A.u.base from s.base) := by
      rw [he]
      show (squareCellComponent p₁ t p₂ t l D.u).base ≫
          ((Pseudofunctor.CoGrothendieck.map t).map s).base =
        (show D.u.base ⟶ A.u.base from s.base)
      rw [squareCellComponent_base p₁ t p₂ t l D.u]
      exact Category.id_comp _
    rw [← hbase]
    exact sqs
  have hsqv : IsPullback D.immersion ((Pseudofunctor.CoGrothendieck.map t).map s).base
      (show D.T ⟶ A.T from s'.base) A.immersion := hsqs
  have hm : ∀ (y : P.toSchPseudofunctor.CoGrothendieck)
      (s : (stackFiniteLocallyFree_dual N).carrier.val.obj
        (op ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₂).obj y)))),
      (show (stackFiniteLocallyFree_dual N).carrier.val.obj
          (op ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj y))) from
        (((stackFiniteLocallyFree_pullbackCarrierIso p₂ (dualPullbackIso t N).symm).hom ≫ c ≫
          (stackFiniteLocallyFree_pullbackCarrierIso p₁ (dualPullbackIso t N)).hom).val.app
            (op y)).hom s) =
        ((stackFiniteLocallyFree_dual N).carrier.val.map
          (squareCellComponent p₁ t p₂ t l y).op).hom s := by
    intro y s
    have hinv : ((dualPullbackIso t N).inv.val.app
        (op ((Pseudofunctor.CoGrothendieck.map p₂).obj y))).hom s = s := by
      have h2 := dualPullbackIso_hom_app t N ((Pseudofunctor.CoGrothendieck.map p₂).obj y)
        (((dualPullbackIso t N).inv.val.app
          (op ((Pseudofunctor.CoGrothendieck.map p₂).obj y))).hom s)
      have h4 : ((dualPullbackIso t N).hom.val.app
          (op ((Pseudofunctor.CoGrothendieck.map p₂).obj y))).hom
          (((dualPullbackIso t N).inv.val.app
            (op ((Pseudofunctor.CoGrothendieck.map p₂).obj y))).hom s) = s := by
        have h3 := congrArg (fun f => (f.val.app
          (op ((Pseudofunctor.CoGrothendieck.map p₂).obj y))).hom s)
          (dualPullbackIso t N).inv_hom_id
        exact h3
      rw [h2] at h4
      exact h4
    have hhom : ((dualPullbackIso t N).hom.val.app
        (op ((Pseudofunctor.CoGrothendieck.map p₁).obj y))).hom ((c.val.app (op y)).hom s) =
        ((c.val.app (op y)).hom s) :=
      dualPullbackIso_hom_app t N _ _
    simp only [stackFiniteLocallyFree_pullbackCarrierIso_hom, SheafOfModules.comp_val,
      PresheafOfModules.comp_app, stackFiniteLocallyFree_pullbackMap_val,
      CategoryTheory.comp_apply]
    show ((dualPullbackIso t N).hom.val.app
        (op ((Pseudofunctor.CoGrothendieck.map p₁).obj y))).hom
        ((c.val.app (op y)).hom
          (((dualPullbackIso t N).inv.val.app
            (op ((Pseudofunctor.CoGrothendieck.map p₂).obj y))).hom s)) =
      ((stackFiniteLocallyFree_dual N).carrier.val.map
        (squareCellComponent p₁ t p₂ t l y).op).hom s
    rw [hinv, hhom]
    exact (isStackModuleCellMap_iff (pW := p₁) (f := t) (w := p₂) (pZ := t) (cell := l)
      (stackFiniteLocallyFree_dual N) c).mp hccell y s
  have hagree := ConormalSurjectionPresents.pullback_eq_of_equivariant_agree N ε q lin c
    (show (dmModulePullback p₁ hF hP).map ε.hom ≫ lin.hom ≫
        (dmModulePullback p₂ hF hP).map ε.inv ≫ (Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
        H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) ⟶
          ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂
            (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))))))
        (dmModulePullback_def p₂ hF hP))
      (stackFiniteLocallyFree_etalePullbackComparison p₂ hF hP
        (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) ≫
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
          (stackFiniteLocallyFree_toEtaleMap c) = (Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P =>
        H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) ⟶
          ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁
            (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))))))
        (dmModulePullback_def p₁ hF hP))
      (stackFiniteLocallyFree_etalePullbackComparison p₁ hF hP
        (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N)))) from hceq) equivariant
  have hmap_eq := ConormalSurjectionPresents.map_eq_of_cell hj l N hpres1 hpres2
    ((stackFiniteLocallyFree_pullbackCarrierIso p₂ (dualPullbackIso t N).symm).hom ≫ c ≫
      (stackFiniteLocallyFree_pullbackCarrierIso p₁ (dualPullbackIso t N)).hom) hm hagree D hD hsqcell
  refine Eq.trans ?_ (Eq.trans hmap_eq ?_)
  · rw [hQ₁ D hD B hB r r' hr sqr]
    simp only [stackFiniteLocallyFree_trans_pullback]
    congr 1 <;> (congr 1 <;> first
      | exact (stackFiniteLocallyFree_pullback_pullback t N B.u).symm
      | exact (stackFiniteLocallyFree_pullback_pullback t N
          ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u)).symm.trans
          (stackFiniteLocallyFree_pullback_pullback p₁ (stackFiniteLocallyFree_pullback t N) D.u).symm
      | rfl)
  · refine Eq.trans ?_ (dual_to_conormal_pullback_comp N (squareCellComponent p₁ t p₂ t l D.u)
      ((Pseudofunctor.CoGrothendieck.map t).map s) hsqv hsqcell e he (Category.id_comp _).symm sqs
      (Q₀.map A hA))
    rw [hQ₂ D hD A hA s s' hs hsqs]
    simp only [stackFiniteLocallyFree_trans_pullback]
    congr 1 <;> (congr 1 <;> (congr 1 <;> first
      | exact (stackFiniteLocallyFree_pullback_pullback t N A.u).symm
      | exact (stackFiniteLocallyFree_pullback_pullback t N
          ((Pseudofunctor.CoGrothendieck.map p₂).obj D.u)).symm.trans
          (stackFiniteLocallyFree_pullback_pullback p₂ (stackFiniteLocallyFree_pullback t N) D.u).symm
      | rfl))
end HodgeAtoms
