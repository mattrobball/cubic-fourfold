module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.cap_comm_aux
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

variable {r : ℕ} (Z : AffineEquivariantDMStack ℂ r)
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
local notation "inc" => DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j)
local notation "Char" => Additive (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin r)))
local notation "Pair(" u ")" => EdidinGrahamStablePair (K := ℂ) r u Z.toStackOver.chowDimension

theorem equivariantOpCap_characterGenerator_eval (χ : Char)
    (v : ℤ) (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (a : Pair(v)) (ha : Z.toStackOver.chowDimension - (v - 1) < (a.codim : ℤ))
    (y : EquivariantChowGroup Z v) :
    let q := stackActionQuotientForget Tgrp Z.stack Z.action
    let L := stackFiniteLocallyFree_pullback (a.toQuotient q).left
      (stackFiniteLocallyFree_pullback q.left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin r))).symm χ))
    let b : Pair(v-1) := ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
    ∀ (hL : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (a.mixed q).X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale L)),
      equivariantOpCap Z (equivariantChowCoefficientMap Z (equivariantChowCharacterGenerator χ))
        (inc v y) =
      inc (v-1) ((equivariantChowEval Z (v-1) hZ b).symm (rationalChowReindex (by dsimp only [b]; omega)
        (@firstChernChowOperation ℂ _ (a.mixed q) ((Z.comparisons v).mixedDM a)
          (stackFiniteLocallyFree_toEtale L) hL _ (equivariantChowEval Z v hZ a y)))) := by
  intro q L b hL
  have hLr : ∀ (x : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank _ _ 1
      (stackFiniteLocallyFree_pullback_rank _ _ 1 (torusCharacterLine_rank χ))
  have hc := (@chernOperationsDMStacks_rank_one ℂ _ (a.mixed q) ((Z.comparisons v).mixedDM a)
    L hLr _ hL (Iso.refl _) _ (equivariantChowEval Z v hZ a y)).1
  rw [← hc]
  exact equivariantOpCap_characterGenerator_lof Z χ v hZ a ha (by omega) y

theorem exists_mixedStage_submodules (v : ℤ) (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (a : Pair(v))
    (P : Submodule (Localization (equivariantChowDenominators.{0} r)) (LocalizedEquivariantChow Z)) :
    let q := stackActionQuotientForget Tgrp Z.stack Z.action
    let M := a.mixed q
    let hM := (Z.comparisons v).mixedDM a
    ∃ S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup M.X d),
      (∀ d (x : rationalChowGroup M.X d), x ∈ S d ↔
        ∀ (u : ℤ) (hu : Z.toStackOver.chowDimension - u < (a.codim : ℤ))
          (h : d = u + (a.pair.dimension : ℤ) - r),
          let b : Pair(u) := ⟨a.codim, hu, a.pair, a.classifying, a.classifies⟩
          localizedHomogeneousChowClass Z u
            ((equivariantChowEval Z u hZ b).symm (rationalChowReindex h x)) ∈ P) ∧
      ∀ (χ : Char),
        let L := stackFiniteLocallyFree_pullback (a.toQuotient q).left
          (stackFiniteLocallyFree_pullback q.left
            (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin r))).symm χ))
        ∀ (hL : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf M.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale L))
          (d : ℤ) (x : rationalChowGroup M.X d), x ∈ S d →
          @firstChernChowOperation ℂ _ M hM (stackFiniteLocallyFree_toEtale L) hL d x ∈ S (d-1) := by
  classical
  intro q M hM
  choose T hT using localizedHomogeneousChowClass_submodule Z P
  let b := fun (u : ℤ) (hu : Z.toStackOver.chowDimension - u < (a.codim : ℤ)) =>
    (⟨a.codim, hu, a.pair, a.classifying, a.classifies⟩ : Pair(u))
  let S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup M.X d) := fun d => ⨅ (u : ℤ) (hu : Z.toStackOver.chowDimension - u < (a.codim : ℤ))
      (h : d = u + (a.pair.dimension : ℤ) - r),
    (T u).comap ((equivariantChowEval Z u hZ (b u hu)).symm.toLinearMap.comp
      (rationalChowReindex (X := M.X) h))
  have mem (d : ℤ) (x : rationalChowGroup M.X d) : x ∈ S d ↔
      ∀ (u : ℤ) (hu : Z.toStackOver.chowDimension - u < (a.codim : ℤ))
        (h : d = u + (a.pair.dimension : ℤ) - r),
        localizedHomogeneousChowClass Z u
          ((equivariantChowEval Z u hZ (b u hu)).symm (rationalChowReindex h x)) ∈ P := by
    simp only [S, Submodule.mem_iInf, Submodule.mem_comap, hT]
    rfl
  refine ⟨S, mem, ?_⟩
  intro χ L hL d x hx
  apply (mem _ _).mp at hx
  apply (mem _ _).mpr
  intro u hu h
  obtain ⟨w, rfl⟩ : ∃ w : ℤ, u = w - 1 := ⟨u+1, by omega⟩
  have hu' : Z.toStackOver.chowDimension - w < (a.codim : ℤ) := by omega
  have hd : d = w + (a.pair.dimension : ℤ) - r := by omega
  let E := equivariantChowEval Z w hZ (b w hu')
  let y := E.symm (rationalChowReindex hd x)
  have hstep := equivariantOpCap_characterGenerator_eval Z χ w hZ (b w hu')
    hu y hL
  have hy := localizedHomogeneousChowClass_mem_of_cap Z P _ hstep (hx _ hu' hd)
  have he : equivariantChowEval Z w hZ (b w hu') y =
      rationalChowReindex hd x := E.apply_symm_apply _
  rw [he] at hy
  erw [@firstChernChowOperation_reindex ℂ _ M hM _ hL _ _ hd (by omega) x,
    rationalChowReindex_trans] at hy
  exact hy

end HodgeAtoms.Stack
