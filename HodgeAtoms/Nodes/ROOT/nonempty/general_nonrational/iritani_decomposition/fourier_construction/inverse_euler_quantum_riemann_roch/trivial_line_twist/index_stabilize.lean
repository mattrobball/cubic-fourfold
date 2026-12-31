module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_eq
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale

public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.stack_stability
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod
import StacksFrontier.CategoryTheory.Abelian.PointwiseBiproductFunctor

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject

namespace HodgeAtoms.Stack

/-- Adjoining the same summand to the first two terms leaves the cokernel unchanged. -/
theorem shortExact_stabilize {C : Type*} [Category* C] [Abelian C]
    {V A B D L : C} {a : V ⟶ A} {b : A ⟶ B} {w : a ≫ b = 0}
    (h : (ShortComplex.mk a b w).ShortExact) (e : D ≅ V ⊞ L) :
    ∃ (f : D ⟶ A ⊞ L) (g : A ⊞ L ⟶ B) (u : f ≫ g = 0),
      (ShortComplex.mk f g u).ShortExact := by
  let T := ShortComplex.mk (𝟙 L) (0 : L ⟶ 0) (by simp)
  have ht : T.ShortExact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero T (show IsIso (𝟙 L) by infer_instance)
      (isZero_zero C)).shortExact
  have hb := Stacks.CategoryTheory.ShortComplex.shortExact_biprod_map h ht
  let q : B ⊞ (0 : C) ≅ B := (isoBiprodZero (isZero_zero C)).symm
  let f := e.hom ≫ biprod.map a (𝟙 L)
  let g := (biprod.fst : A ⊞ L ⟶ A) ≫ b
  have u : f ≫ g = 0 := by
    simp only [f, g, Category.assoc, biprod.map_fst_assoc, w, comp_zero]
  refine ⟨f, g, u, ShortComplex.shortExact_of_iso ?_ hb⟩
  exact ShortComplex.isoMk e.symm (Iso.refl _) q (by simp [f]) (by simp [g, q])

/-- Restriction of a Cartesian sum to the small étale site is a biproduct. -/
theorem toEtale_biprod_iso {X : StackInGroupoids.{0}}
    (F U : StackFiniteLocallyFreeModule X) :
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_biprod F U) ≅
      stackFiniteLocallyFree_toEtale F ⊞ stackFiniteLocallyFree_toEtale U) := by
  obtain ⟨i, s, h1, h2, h3, h4⟩ := stackFiniteLocallyFree_biprod_splitting F U
  let q := stackFiniteLocallyFree_biprod_fst F U
  let p := stackFiniteLocallyFree_biprod_snd F U
  have w : stackFiniteLocallyFree_toEtaleMap i ≫ stackFiniteLocallyFree_toEtaleMap q = 0 := by
    dsimp only [q]
    rw [← stackFiniteLocallyFree_toEtaleMap_comp, h3, stackFiniteLocallyFree_toEtaleMap_zero]
  have split : (ShortComplex.mk _ _ w).Splitting :=
    { r := stackFiniteLocallyFree_toEtaleMap p
      s := stackFiniteLocallyFree_toEtaleMap s
      f_r := by
        change stackFiniteLocallyFree_toEtaleMap i ≫ stackFiniteLocallyFree_toEtaleMap p = 𝟙 _
        dsimp only [p]
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, h1, stackFiniteLocallyFree_toEtaleMap_id]
      s_g := by
        change stackFiniteLocallyFree_toEtaleMap s ≫ stackFiniteLocallyFree_toEtaleMap q = 𝟙 _
        dsimp only [q]
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, h2, stackFiniteLocallyFree_toEtaleMap_id]
      id := by
        change stackFiniteLocallyFree_toEtaleMap p ≫ stackFiniteLocallyFree_toEtaleMap i +
          stackFiniteLocallyFree_toEtaleMap q ≫ stackFiniteLocallyFree_toEtaleMap s = 𝟙 _
        dsimp only [p, q]
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, ← stackFiniteLocallyFree_toEtaleMap_comp,
          ← stackFiniteLocallyFree_toEtaleMap_add, h4, stackFiniteLocallyFree_toEtaleMap_id] }
  exact ⟨split.isoBinaryBiproduct ≪≫ biprod.braiding _ _⟩

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)

/-- Ordinary pullback followed by direct image preserves the splitting of two bundles. -/
theorem StableMapUniversalCurve.pushPull_biprod
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (A L : SheafOfModules.{1} (Oet[schemeStack Y.scheme])) :
    Nonempty (U.pushPull hM (A ⊞ L) ≅ U.pushPull hM A ⊞ U.pushPull hM L) := by
  simp only [StableMapUniversalCurve.pushPull_def]
  let hY := schemeStack_isDeligneMumford Y.scheme
  let P := Sheaf.modulePullback.{1} (RingEt[schemeStack Y.scheme]) (RingEt[U.curve]) (inducedEtaleRingedToposMorphism U.f hY U.isDeligneMumford)
  let Q := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism U.proj hM U.isDeligneMumford)
  have : P.Additive := (modulePullback_moduleDirectImage_additive U.f hY U.isDeligneMumford).1
  have : Q.Additive := (modulePullback_moduleDirectImage_additive U.proj hM U.isDeligneMumford).2
  have := preservesBinaryBiproducts_of_preservesBiproducts (P ⋙ Q)
  exact ⟨(P ⋙ Q).mapBiprod A L⟩

/-- A globally generated summand whose push-pull is the Cartesian unit contributes
only in degree zero to the character of the stable-map index. -/
theorem stableMapIndexChernCharacterTotal_stabilize
    {V D L : SheafOfModules.{1} (Oet[schemeStack Y.scheme])}
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V)
    (hD : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) D)
    (hL : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) L)
    (gen : L.GeneratingSections) (hgen : gen.IsFiniteType) (e : D ≅ V ⊞ L)
    (unit : Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit (stableMapDMRealization Y n β).X)) ≅
        U.pushPull (stableMapDMRealization_dm Y n β).1 L))
    (k : ℕ) (hk : k ≠ 0) :
    stableMapIndexChernCharacterTotal n β D hD k =
      stableMapIndexChernCharacterTotal n β V hV k := by
  let hM := (stableMapDMRealization_dm Y n β).1
  obtain ⟨R⟩ := stableMapIndexResolution_nonempty U hM V hV
  obtain ⟨f, g, w, hs⟩ := shortExact_stabilize R.shortExact e
  let T := stackFiniteLocallyFree_unit (stableMapDMRealization Y n β).X
  let G := SheafOfModules.restrictScalars.{1} (structureSheafComparison
    (stableMapDMRealization Y n β).X).hom
  have rep : Nonempty (G.obj (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_biprod R.EA T)) ≅ U.pushPull hM (R.A ⊞ L)) := by
    obtain ⟨i⟩ := toEtale_biprod_iso R.EA T
    obtain ⟨j⟩ := U.pushPull_biprod hM R.A L
    have := preservesBinaryBiproducts_of_preservesBiproducts G
    exact ⟨G.mapIso i ≪≫ G.mapBiprod _ _ ≪≫ biprod.mapIso R.represents_A.some unit.some ≪≫ j.symm⟩
  obtain ⟨ga, ha⟩ := R.generated_A
  let S : StableMapIndexResolution U hM D :=
    { A := R.A ⊞ L
      B := R.B
      a := f
      b := g
      w := w
      shortExact := hs
      finiteLocallyFree_A := isFiniteLocallyFree_biprod.{1} (RingEt[schemeStack Y.scheme]) R.finiteLocallyFree_A hL
      finiteLocallyFree_B := R.finiteLocallyFree_B
      generated_A := ⟨ga.biprod gen, by infer_instance⟩
      generated_B := R.generated_B
      EA := stackFiniteLocallyFree_biprod R.EA T
      EB := R.EB
      represents_A := rep
      represents_B := R.represents_B
      rankA := R.rankA + 1
      rankB := R.rankB
      rank_A := stackFiniteLocallyFree_biprod_unit_rank R.EA R.rank_A
      rank_B := R.rank_B }
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, stableMapIndexChernCharacterTotal_lof,
    stableMapIndexChernCharacter_eq U D hD S, stableMapIndexChernCharacter_eq U V hV R,
    StableMapIndexResolution.chernCharacter_def, S, T,
    dmStackChernCharacter_biprod_unit _ _ R.EA R.rankA R.rank_A k hk m]

include U in
/-- Transport the first arrow of an index resolution along an isomorphism of its source. -/
theorem stableMapIndexChernCharacterTotal_iso
    {V D : SheafOfModules.{1} (Oet[schemeStack Y.scheme])}
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V)
    (hD : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) D)
    (e : D ≅ V) (k : ℕ) :
    stableMapIndexChernCharacterTotal n β D hD k =
      stableMapIndexChernCharacterTotal n β V hV k := by
  obtain ⟨R⟩ := stableMapIndexResolution_nonempty U (stableMapDMRealization_dm Y n β).1 V hV
  have w : (e.hom ≫ R.a) ≫ R.b = 0 := by rw [Category.assoc, R.w, comp_zero]
  let i : ShortComplex.mk (e.hom ≫ R.a) R.b w ≅ ShortComplex.mk R.a R.b R.w :=
    ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  let S : StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1 D :=
    { R with a := e.hom ≫ R.a, w := w, shortExact := ShortComplex.shortExact_of_iso i.symm R.shortExact }
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, stableMapIndexChernCharacterTotal_lof,
    stableMapIndexChernCharacter_eq U D hD S, stableMapIndexChernCharacter_eq U V hV R,
    StableMapIndexResolution.chernCharacter_def, S]

end HodgeAtoms.Stack
