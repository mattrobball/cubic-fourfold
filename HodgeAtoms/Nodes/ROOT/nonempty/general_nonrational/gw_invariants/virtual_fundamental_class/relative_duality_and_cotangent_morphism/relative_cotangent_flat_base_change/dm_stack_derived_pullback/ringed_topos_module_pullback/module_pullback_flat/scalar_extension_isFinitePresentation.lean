module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import Mathlib.CategoryTheory.Topos.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Refinement
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.FinitePresentationDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_over_comm

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {D : Type w} [Category.{w} D]
variable {K : GrothendieckTopology D}
variable [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R S : Sheaf K CommRingCat.{w}}
variable (α : ringCatSheaf R ⟶
  ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S))
variable [hα : (SheafOfModules.pushforward (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint]

/-- Scalar extension of sheaves of modules along a morphism of sheaves of rings on a site
preserves finite presentation. -/
@[blueprint "scalar_extension_isFinitePresentation"]
theorem scalarExtension_isFinitePresentation
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    letI : ∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w} := fun X =>
      (plusPlusAdjunction (K.over X) AddCommGrpCat.{w}).isRightAdjoint
    letI : ∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w} := fun _ => by
      infer_instance
    SheafOfModules.IsFinitePresentation M →
    SheafOfModules.IsFinitePresentation
      ((SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) α).obj M) := by
  letI : ∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w} := fun X =>
    (plusPlusAdjunction (K.over X) AddCommGrpCat.{w}).isRightAdjoint
  letI : ∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w} := fun _ => by
    infer_instance
  intro hM
  obtain ⟨q, hq⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  haveI : q.IsFinitePresentation := hq
  -- Slice ring map and slice pullback along `X`.
  have hInst : ∀ X : D,
      (SheafOfModules.pushforward (F := 𝟭 (Over X)) (J := K.over X) (K := K.over X)
        ((K.overPullback RingCat.{w} X).map α ≫
          (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over X)).inv.app
            ((ringCatSheaf S).over X))).IsRightAdjoint :=
    fun X => by
      set β := (K.overPullback RingCat.{w} X).map α ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over X)).inv.app
          ((ringCatSheaf S).over X) with hβdef
      letI : (PresheafOfModules.pushforward (F := 𝟭 (Over X)) β.hom).IsRightAdjoint :=
        Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
          (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 (Over X)) β.hom)
      exact (SheafOfModules.PullbackConstruction.adjunction.{w}
        (F := 𝟭 (Over X)) (J := K.over X) (K := K.over X) β).isRightAdjoint
  refine SheafOfModules.IsFinitePresentation.mk ⟨{
    I := q.I
    X := q.X
    coversTop := q.coversTop
    presentation := fun i => by
      letI := hInst (q.X i)
      haveI := (scalarExtension_over_comm α M (q.X i)).isIso_hom
      exact (((q.presentation i).map _
        ((asIso (SheafOfModules.pullbackObjUnitToUnit
          ((K.overPullback RingCat.{w} (q.X i)).map α ≫
            (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over (q.X i))).inv.app
              ((ringCatSheaf S).over (q.X i))))).symm)).ofIsIso
        ((scalarExtension_over_comm α M (q.X i)).hom)) }, ?_⟩
  refine { isFinite_presentation := fun i => ?_ }
  haveI := (scalarExtension_over_comm α M (q.X i)).isIso_hom
  exact inferInstance

end CategoryTheory.Sheaf
