module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_point_line
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.moving_log
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_tensor_chain
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.rank_one_of_isInvertible
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β

theorem qrrCover_untwist {F : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n}
    {σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i}
    (Λ : QrrFlowGRRDualizingLine F n β stable σ) {T : Scheme.{0}}
    (P : PointedPrestableFamily T n)
    (L : StackInGroupoids.Hom (schemeStack P.total) M(F,n+1,β).X)
    (E : StackFiniteLocallyFreeModule M(F,n+1,β).X)
    (hr : ∀ x t, (E.pullback x).rank t = 1)
    (e : stackFiniteLocallyFree_toEtale E ≅
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison M(F,n+1,β).X).inv).obj (Λ.line 0))
    (N W : InvertibleSheaf P.total) :
    let hX := (hM(F,n+1,β)).1
    let hC := schemeStack_isDeligneMumford P.total
    let J := fun i => (P.isRelativeEffectiveCartier_ker_marking i).isEffectiveCartier.toInvertibleSheaf
    let I := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    (∀ i, Nonempty ((dmModulePullback L hX hC).obj
        (StackEffectiveCartierDivisor.lineBundle hX (Λ.divisor i)) ≅
      (normalChartEtaleModule P.total).obj (InvertibleSheaf.dual (J i)).obj)) →
    Nonempty (rationalSectionPullbackTarget L hC hX
        (stableMapPsiPowerCotangentModule F (n+1) β hX
          (chosenStableMapMarkedCotangentPresentation F (n+1) β hX) 0) ≅
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack P.total)).inv).obj
        ((normalChartEtaleModule P.total).obj N.obj)) →
    Nonempty (N ≅ InvertibleSheaf.tensorProduct W (InvertibleSheaf.dual I)) →
    Nonempty ((E.pullback (schemePointObject L)).obj ≅ W.obj) := by
  intro hX hC J I hD hN hW
  let X := M(F,n+1,β).X
  let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv
  let S := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom
  let D := fun i => StackEffectiveCartierDivisor.lineBundle hX (Λ.divisor i)
  let x := schemePointObject L
  let B : InvertibleSheaf P.total :=
    ⟨(E.pullback x).obj, ((E.pullback x).isInvertible_iff_forall_rank_eq_one).mpr (hr x)⟩
  have div (i : Fin n) : ∃ G : StackFiniteLocallyFreeModule X,
      Nonempty (stackFiniteLocallyFree_toEtale G ≅ R.obj (D i)) ∧
      Nonempty ((G.pullback x).obj ≅ (InvertibleSheaf.dual (J i)).obj) := by
    have hi : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.toSchPseudofunctor)
        (R.obj (D i)) := isInvertible_restrictScalars_of_isIso _ _
        (hM := StackEffectiveCartierDivisor.isInvertible_lineBundle hX (Λ.divisor i))
    obtain ⟨G, -, ⟨g⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hX (R.obj (D i)) 1
      (etaleModuleHasRank_one_of_isInvertible _ (hMInv := hi))
    refine ⟨G, ⟨g⟩, qrrCover_pointLine hX L G (InvertibleSheaf.dual (J i)) _ g ?_⟩
    have cancel : R ⋙ S = 𝟭 _ := by
      unfold R S
      rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.hom_inv_id]
      rfl
    have hc : S.obj (R.obj (D i)) = D i := by rw [← Functor.comp_obj, cancel]; rfl
    unfold rationalSectionPullbackTarget
    rw [← dmModulePullback_def]
    exact ⟨(SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack P.total)).inv).mapIso
      ((dmModulePullback L hX hC).mapIso (eqToIso hc) ≪≫ (hD i).some)⟩
  obtain ⟨G,K,⟨g⟩,⟨k⟩,hK⟩ := qrrCover_tensorChain hX x Λ.line D Λ.step B
    (fun i => InvertibleSheaf.dual (J i)) ⟨E,⟨e⟩,⟨Iso.refl _⟩⟩ div
  let p := chosenStableMapMarkedCotangentPresentation F (n+1) β hX
  have g' : stackFiniteLocallyFree_toEtale G ≅ stableMapPsiPowerCotangentModule F (n+1) β hX p 0 :=
    g ≪≫ R.mapIso Λ.last.some ≪≫ eqToIso (stableMapPsiPowerCotangentModule_def p 0).symm
  obtain ⟨v⟩ := qrrCover_pointLine hX L G N _ g' hN
  have eq : LineBundleClass.mk K =
      LineBundleClass.mk (InvertibleSheaf.tensorProduct W (InvertibleSheaf.dual I)) :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨k.symm ≪≫ v ≪≫ (ObjectProperty.ι _).mapIso hW.some⟩
  have hp : LineBundleClass.mk I = ∏ i, LineBundleClass.mk (J i) :=
    (LineBundleClass.mk_toInvertibleSheaf_prod Finset.univ (I := fun i => (P.marking i).ker)
      (fun i _ => (P.isRelativeEffectiveCartier_ker_marking i).isEffectiveCartier)).trans
      (Finset.prod_attach Finset.univ (fun i => LineBundleClass.mk (J i)))
  rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, hp, hK] at eq
  simp only [← LineBundleClass.inv_mk, Finset.prod_inv_distrib] at eq
  exact (LineBundleClass.mk_eq_mk_iff (L := B) (K := W)).mp (mul_right_cancel eq)

end HodgeAtoms
