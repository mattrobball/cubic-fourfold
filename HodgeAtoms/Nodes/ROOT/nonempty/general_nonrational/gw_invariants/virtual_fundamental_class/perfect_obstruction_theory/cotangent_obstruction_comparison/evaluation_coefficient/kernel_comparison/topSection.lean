module
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointRange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.topSection.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.LocalGeneration
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.SquareZeroExtensionChartToBase
import StacksFrontier.CategoryTheory.Sites.Continuous.PullbackOfRepresentable
/-!
# The étale kernel of a square-zero thickening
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
set_option backward.isDefEq.respectTransparency false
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

/-- A global section of the ideal gives a section of the realized ideal on the identity chart. -/
theorem chartIdeal_top_section {T : Scheme.{u}} (I : T.IdealSheafData)
    (y : Γ(T, ⊤)) (hy : y ∈ I.sections ⊤) :
    let j := (normalChartEtaleModule T).map I.sheafι ≫ (chartRealizationUnitIso T).hom
    ∃ z, j.val.app (op (schemeEtaleObj T (𝟙 T))) z = schemeEtaleRingEquiv T (𝟙 T) y := by
  intro j
  have hy' : y ∈ Set.range (Scheme.Modules.Hom.app I.sheafι (⊤ : T.Opens)) := by
    rw [Scheme.IdealSheafData.range_sheafι_app]
    exact hy
  obtain ⟨s, hs⟩ := hy'
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let Y : SchPseudofunctor.{u} := (schemeStack T).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let G := zariskiRestrictionSiteFunctor Y T chart.v chart.isEtale
  let J₀ := Opens.grothendieckTopology T
  let J := e.inverse.inducedTopology J₀
  let K := etaleTopology Y
  let F : AsSmall.{u + 1} T.Opens ⥤ AlgebraicSpaceEtaleObject Y := e.inverse ⋙ G
  let W : AsSmall.{u + 1} T.Opens := e.functor.obj (⊤ : T.Opens)
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let S := structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor (schemeStack T))
  let eps := etaleZariskiRingedToposMorphism T
  have hGcont : G.IsContinuous J₀ K :=
    openRestriction_isContinuous Y T G
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  have hFcont : F.IsContinuous J K :=
    Functor.isContinuous_comp e.inverse G J J₀ K
  let P0 := (nativeZariskiPresheafLift T).obj I.sheaf
  let M0 := (nativeZariskiModuleLift T).obj I.sheaf
  let uSh := PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf R).obj)
  let m0 : P0.obj (op W) := ULift.up s
  let m : M0.val.obj (op W) := (uSh.unit.app P0).app (op W) m0
  let Φ : (F.sheafPullback (Type (u + 1)) J K).obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W)) ≅
      (presheafToSheaf K (Type (u + 1))).obj (yoneda.obj (F.obj W)) :=
    Stacks.sheafPullbackSheafifyYonedaIso F J K W
  let s0 : ((presheafToSheaf K (Type (u + 1))).obj
        (yoneda.obj (F.obj W))).obj.obj (op (F.obj W)) :=
    (CategoryTheory.toSheafify K (yoneda.obj (F.obj W))).app
      (op (F.obj W)) (𝟙 (F.obj W))
  let p : (eps.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj.obj
      (op (F.obj W)) :=
    Φ.inv.hom.app (op (F.obj W)) s0
  let z0 : ((normalChartEtaleModule T).obj I.sheaf).val.obj
      (op (F.obj W)) :=
    modulePullbackPointValue eps M0 p m
  have ha_m : ((nativeZariskiModuleLift T).map I.sheafι ≫
      (TauCeti.SheafOfModules.sheafificationUnitIso R).hom).val.app (op W) m =
      ULift.up y := by
    have h := nativeZariskiModuleLift_unit_eval T I.sheaf I.sheafι s
    dsimp only at h
    rw [hs] at h
    exact h
  have hz0 : j.val.app (op (G.obj ⊤)) z0 =
      (toSheafify K (structurePresheaf Y)).app (op (G.obj ⊤))
        ((representedGlobalSectionsEvaluation (⊤ : T.Opens).toScheme).symm
          (T.restrictFunctorΓ.inv.app (op (⊤ : T.Opens)) y)) := by
    have hpt := chartRealizationUnitIso_point_eval T I.sheaf I.sheafι p m
    rw [ha_m] at hpt
    exact hpt.trans (chartCanonicalPoint_structure_eval T y)
  let r0 : Γ(((⊤ : T.Opens).toScheme), ⊤) :=
    T.restrictFunctorΓ.inv.app (op (⊤ : T.Opens)) y
  have htop_app : T.topIso.inv.appTop r0 = y := by
    have hIso := Stacks.AlgebraicGeometry.Scheme.restrictFunctorΓ_app_eq_topIso
      (T := T) (Q := (⊤ : T.Opens))
    have hr0 : r0 = (⊤ : T.Opens).topIso.inv y := by
      dsimp only [r0]
      rw [← Iso.app_inv, hIso]
      rfl
    have hmap : T.presheaf.map (homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤)).op =
        𝟙 Γ(T, ⊤) := by
      have hhom : homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤) = 𝟙 (⊤ : T.Opens) :=
        Subsingleton.elim _ _
      rw [hhom, op_id, CategoryTheory.Functor.map_id]
    have hι : (⊤ : T.Opens).ι.appTop = (⊤ : T.Opens).topIso.inv := by
      have h := Stacks.AlgebraicGeometry.ι_appTop_eq_topIso_inv
        (X := T) (V := (⊤ : T.Opens))
      rw [hmap] at h
      simpa using h
    have hcomp : T.topIso.hom.appTop ≫ T.topIso.inv.appTop = 𝟙 Γ(T, ⊤) := by
      have h := congrArg (fun f : T ⟶ T => f.appTop) T.topIso.inv_hom_id
      rw [Scheme.Hom.comp_appTop] at h
      simpa using h
    have hcomp_y : T.topIso.inv.appTop ((⊤ : T.Opens).ι.appTop y) = y := by
      have h := congrArg (fun f => f y) hcomp
      simpa [Scheme.topIso_hom] using h
    rw [hr0, ← hι]
    exact hcomp_y
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : Y.obj ⟨C⟩), Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  let a_top : schemeEtaleObj T (𝟙 T) ⟶ G.obj ⊤ :=
    EtaleSiteHom.ofComponents
      (AlgSpace.ofScheme.map T.topIso.inv)
      (fun B x => (chart.v.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun f => ULift.up.{u + 1} (Discrete.mk f))
          (show x = (x ≫ T.topIso.inv) ≫ (⊤ : T.Opens).ι by
            rw [Category.assoc, ← Scheme.topIso_hom, Iso.inv_hom_id, Category.comp_id]))))
      (fun {_ B'} _ _ => (hsub B' _ _).elim _ _)
  refine ⟨((normalChartEtaleModule T).obj I.sheaf).val.map a_top.op z0, ?_⟩
  let η := toSheafify K (structurePresheaf Y)
  have hη_nat := ConcreteCategory.congr_hom (η.naturality a_top.op)
    ((representedGlobalSectionsEvaluation (⊤ : T.Opens).toScheme).symm r0)
  have htrans : (structurePresheaf Y).map a_top.op
      ((representedGlobalSectionsEvaluation (⊤ : T.Opens).toScheme).symm r0) =
      (representedGlobalSectionsEvaluation T).symm (T.topIso.inv.appTop r0) :=
    representedGlobalSectionsEvaluation_transport (⊤ : T.Opens).toScheme T T.topIso.inv r0
  calc
    j.val.app (op (schemeEtaleObj T (𝟙 T)))
        (((normalChartEtaleModule T).obj I.sheaf).val.map a_top.op z0)
        = (S.obj.map a_top.op) (j.val.app (op (G.obj ⊤)) z0) :=
          PresheafOfModules.naturality_apply j.val a_top.op z0
    _ = (S.obj.map a_top.op) (η.app (op (G.obj ⊤))
          ((representedGlobalSectionsEvaluation (⊤ : T.Opens).toScheme).symm r0)) := by
          rw [hz0]
    _ = η.app (op (schemeEtaleObj T (𝟙 T)))
          ((structurePresheaf Y).map a_top.op
            ((representedGlobalSectionsEvaluation (⊤ : T.Opens).toScheme).symm r0)) :=
          hη_nat.symm
    _ = η.app (op (schemeEtaleObj T (𝟙 T)))
          ((representedGlobalSectionsEvaluation T).symm (T.topIso.inv.appTop r0)) :=
          congrArg (η.app (op (schemeEtaleObj T (𝟙 T)))) htrans
    _ = η.app (op (schemeEtaleObj T (𝟙 T)))
          ((representedGlobalSectionsEvaluation T).symm y) := by
          rw [htop_app]
    _ = schemeEtaleRingEquiv T (𝟙 T) y :=
          (schemeEtaleRingEquiv_apply T (𝟙 T) y).symm

end HodgeAtoms.Stack
