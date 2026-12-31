module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data_public.localTrivLerayHirschClasses
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.FiberBundle.Trivialization
public import SymplecticGeometry.AlgebraicTopology.Cohomology.LerayHirsch.Bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import SymplecticGeometry.AlgebraicTopology.Cohomology.Empty
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.Topology.Category.TopCat.Fiber
import TauCeti.Topology.Category.TopCat.Trivialization
public section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular Bundle
open scoped BigOperators

namespace HodgeAtoms

/-- The even powers give a basis on each fibre in a local product chart. -/
@[blueprint "local_trivialization_power_basis_surjective_fiber_basis"]
theorem local_trivialization_power_basis_surjective_fiber_basis
    {TZ TD : TopCat.{0}} (πTop : TD ⟶ TZ) (p : Cohomology ℚ TD 2)
    (r : ℕ) (hr : 2 ≤ r) (F : TopCat.{0}) (U : Set TZ)
    (t : Bundle.Trivialization F πTop.hom) (ht : t.baseSet = U)
    (hConnected : ConnectedSpace F)
    (hFinite : ∀ d, Module.Finite ℚ (Cohomology ℚ F d))
    (hDim : ∀ d, Module.finrank ℚ (Cohomology ℚ F d) =
      if ∃ a : Fin r, d = 2 * a.val then 1 else 0)
    (hTrivial : ∃ e : TopCat.of (πTop.hom ⁻¹' U) ≅ TopCat.of (U × F),
      ∀ x, ((e.hom x).1 : TZ) = πTop.hom x.val)
    (hPow : ∀ z : TZ, ∀ l : Fin (r - 1),
      cohomologyMap ℚ (2 * (l.val + 1))
        (TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πTop.hom x = z}))
        (localTrivRationalCohomologyPowers TD p l.val) ≠ 0)
    (deg : ℕ) :
    ∀ z : TZ, ∀ hz : z ∈ t.baseSet, ∀ d ≤ deg,
      LinearIndependent ℚ (fun i : {a : Fin r // d = 2 * a.val} => TopCat.singularCohomologyMap
        (t.fiberInclusion hz) d (localTrivLerayHirschClasses TD p r d i)) ∧
      ⊤ ≤ Submodule.span ℚ (Set.range fun i : {a : Fin r // d = 2 * a.val} => TopCat.singularCohomologyMap
        (t.fiberInclusion hz) d (localTrivLerayHirschClasses TD p r d i)) := by
  classical
  intro z hz d _hd
  set φz : F ⟶ TD := t.fiberInclusion hz with hφz
  haveI : Module.Finite ℚ (Cohomology ℚ F d) := hFinite d
  have hfinTau : Module.finrank ℚ
      ↥(F.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) d) =
      if ∃ a : Fin r, d = 2 * a.val then 1 else 0 := by
    have hfr := (cochainModelComparison ℚ F d).toLinearEquiv.finrank_eq
    rw [hDim d] at hfr
    exact hfr.symm
  haveI : Module.Finite ℚ
      ↥(F.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) d) :=
    Module.Finite.equiv (cochainModelComparison ℚ F d).toLinearEquiv
  by_cases hex : ∃ a : Fin r, d = 2 * a.val
  · have hex0 := hex
    obtain ⟨a0, ha0⟩ := hex
    have huniq : ∀ i : {a : Fin r // d = 2 * a.val}, i = ⟨a0, ha0⟩ := by
      intro i
      apply Subtype.ext
      apply Fin.ext
      have h2 : 2 * i.1.val = 2 * a0.val := i.2.symm.trans ha0
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2
    letI : Unique {a : Fin r // d = 2 * a.val} := ⟨⟨a0, ha0⟩, huniq⟩
    have hv : TopCat.singularCohomologyMap φz d
        (localTrivLerayHirschClasses TD p r d ⟨a0, ha0⟩) ≠ 0 := by
      subst ha0
      rcases a0 with ⟨av, alt⟩
      cases av with
      | zero =>
        show TopCat.singularCohomologyMap φz (2 * 0)
          (localTrivLerayHirschClasses TD p r (2 * 0) ⟨⟨0, alt⟩, rfl⟩) ≠ 0
        have hcup0 : (singularCohomologyCupPower TD
            ((cochainModelComparison ℚ TD 2).hom p)).1 0 =
            TopCat.singularCohomologyZeroOne (k := ℚ) TD := by
          rw [TopCat.singularCohomologyZeroOne_def]
          exact (singularCohomologyCupPower TD
            ((cochainModelComparison ℚ TD 2).hom p)).2.1
        have hv0 : TopCat.singularCohomologyMap φz (2 * 0)
            (localTrivLerayHirschClasses TD p r (2 * 0) ⟨⟨0, alt⟩, rfl⟩) =
            TopCat.singularCohomologyZeroOne (k := ℚ) F := by
          have hclass : localTrivLerayHirschClasses TD p r (2 * 0) ⟨⟨0, alt⟩, rfl⟩ =
              (singularCohomologyCupPower TD ((cochainModelComparison ℚ TD 2).hom p)).1 0 :=
            localTrivLerayHirschClasses_apply TD p r ⟨0, alt⟩
          rw [hclass, hcup0]
          exact TauCeti.singularCohomologyMap_singularCohomologyZeroOne φz
        rw [hv0]
        have hfin1 : Module.finrank ℚ
            ↥(F.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) 0) = 1 := by
          have h1 := hfinTau
          rw [if_pos hex0] at h1
          exact h1
        have hne : Nonempty ↥F := by
          by_contra hnon
          haveI : IsEmpty ↥F := not_nonempty_iff.mp hnon
          have hz0 : Module.finrank ℚ
              ↥(F.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) 0) = 0 :=
            Module.finrank_zero_of_subsingleton
          omega
        obtain ⟨y⟩ := hne
        intro hzero
        have hmap : TopCat.singularCohomologyMap (TopCat.const (X := TopCat.of PUnit) y) 0
            (TopCat.singularCohomologyZeroOne (k := ℚ) F) =
            TopCat.singularCohomologyZeroOne (k := ℚ) (TopCat.of PUnit) :=
          TauCeti.singularCohomologyMap_singularCohomologyZeroOne _
        rw [hzero, map_zero] at hmap
        have hiso : (TauCeti.singularCohomologyPointZeroIso (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ)) (TopCat.of PUnit)).hom
            (TopCat.singularCohomologyZeroOne (k := ℚ) (TopCat.of PUnit)) =
            𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
          rw [TopCat.singularCohomologyZeroOne_def]
          exact TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle _ _ _ _ _
        rw [← hmap, map_zero] at hiso
        have happly := CategoryTheory.ConcreteCategory.congr_hom hiso (1 : ℚ)
        simp at happly
        have h01 : (0 : ℚ) ≠ 1 := by norm_num
        exact h01 happly
      | succ l =>
        show TopCat.singularCohomologyMap φz (2 * (l + 1))
          (localTrivLerayHirschClasses TD p r (2 * (l + 1)) ⟨⟨l + 1, alt⟩, rfl⟩) ≠ 0
        set Fib : TopCat.{0} := TopCat.of {y : TD // πTop.hom y = z} with hFib
        set inclFib : Fib ⟶ TD :=
          TopCat.ofHom (ContinuousMap.subtypeVal {y : TD | πTop.hom y = z}) with hinclFib
        set isoFib : Fib ≅ F := TopCat.isoOfHomeo (t.preimageSingletonHomeomorph hz) with hisoFib
        set ψ : F ⟶ Fib := isoFib.inv with hψ
        set θ : Fib ⟶ F := isoFib.hom with hθ
        have hθψ : θ ≫ ψ = 𝟙 Fib := isoFib.hom_inv_id
        have hinj : Function.Injective (TopCat.singularCohomologyMap
            (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ) (M := 𝟙_ (ModuleCat.{0} ℚ))
            ψ (2 * (l + 1))) := by
          have hleft : ∀ u : ↥(Fib.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
              (𝟙_ (ModuleCat.{0} ℚ)) (2 * (l + 1))),
              TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
                (M := 𝟙_ (ModuleCat.{0} ℚ)) θ (2 * (l + 1))
                (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
                  (M := 𝟙_ (ModuleCat.{0} ℚ)) ψ (2 * (l + 1)) u) = u := by
            intro u
            rw [← TopCat.singularCohomologyMap_comp_apply, hθψ,
              TopCat.singularCohomologyMap_id]
            rfl
          exact Function.LeftInverse.injective hleft
        have hφeq : φz = ψ ≫ inclFib := by
          ext f
          show t.fiberInclusion hz f = ((t.preimageSingletonHomeomorph hz).symm f).val
          simp only [Bundle.Trivialization.fiberInclusion_apply,
            Bundle.Trivialization.preimageSingletonHomeomorph_symm_apply]
        have hwf : TopCat.singularCohomologyMap inclFib (2 * (l + 1))
            (localTrivLerayHirschClasses TD p r (2 * (l + 1)) ⟨⟨l + 1, alt⟩, rfl⟩) ≠ 0 := by
          have hcomp : (cochainModelComparison ℚ Fib (2 * (l + 1))).hom
              (cohomologyMap ℚ (2 * (l + 1)) inclFib
                (localTrivRationalCohomologyPowers TD p l)) =
              TopCat.singularCohomologyMap inclFib (2 * (l + 1))
                (localTrivLerayHirschClasses TD p r (2 * (l + 1)) ⟨⟨l + 1, alt⟩, rfl⟩) := by
            have hclass : localTrivLerayHirschClasses TD p r (2 * (l + 1))
                ⟨⟨l + 1, alt⟩, rfl⟩ =
                (singularCohomologyCupPower TD ((cochainModelComparison ℚ TD 2).hom p)).1 (l + 1) :=
              localTrivLerayHirschClasses_apply TD p r ⟨l + 1, alt⟩
            rw [hclass, rationalCochainModelComparison_naturality,
              localTrivRationalCohomologyPowers_eq, CategoryTheory.Iso.inv_hom_id_apply]
            rfl
          rw [← hcomp]
          intro hzero
          apply hPow z ⟨l, by omega⟩
          have h2 := congrArg (fun u ↦ (cochainModelComparison ℚ Fib (2 * (l + 1))).inv u) hzero
          simpa [hinclFib] using h2
        have hveq : TopCat.singularCohomologyMap φz (2 * (l + 1))
            (localTrivLerayHirschClasses TD p r (2 * (l + 1)) ⟨⟨l + 1, alt⟩, rfl⟩) =
            TopCat.singularCohomologyMap ψ (2 * (l + 1))
              (TopCat.singularCohomologyMap inclFib (2 * (l + 1))
                (localTrivLerayHirschClasses TD p r (2 * (l + 1)) ⟨⟨l + 1, alt⟩, rfl⟩)) := by
          rw [hφeq, TopCat.singularCohomologyMap_comp_apply]
        rw [hveq]
        exact fun h ↦ hwf (hinj (by rw [h, map_zero]))
    constructor
    · exact linearIndependent_unique_iff.mpr hv
    · have hfin1 : Module.finrank ℚ
          ↥(F.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) d) = 1 := by
        rw [hfinTau, if_pos hex0]
      have hrange : Set.range (fun i ↦ TopCat.singularCohomologyMap φz d
          (localTrivLerayHirschClasses TD p r d i)) =
          {TopCat.singularCohomologyMap φz d
            (localTrivLerayHirschClasses TD p r d ⟨a0, ha0⟩)} := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩
          rw [huniq i]
          exact rfl
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          exact ⟨⟨a0, ha0⟩, hy.symm⟩
      rw [hrange]
      have htop : ℚ ∙ TopCat.singularCohomologyMap φz d
          (localTrivLerayHirschClasses TD p r d ⟨a0, ha0⟩) = ⊤ :=
        (finrank_eq_one_iff_of_ne_zero _ hv).mp hfin1
      rw [htop]
  · haveI : IsEmpty {a : Fin r // d = 2 * a.val} := ⟨fun i ↦ hex ⟨i.1, i.2⟩⟩
    have hfin0 : Module.finrank ℚ
        ↥(F.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) d) = 0 := by
      rw [hfinTau, if_neg hex]
    haveI : Subsingleton
        ↥(F.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) d) :=
      Module.finrank_zero_iff.mp hfin0
    constructor
    · exact linearIndependent_empty_type
    · intro w _
      have hw : w = 0 := Subsingleton.elim w 0
      rw [hw]
      exact Submodule.zero_mem _

end HodgeAtoms
