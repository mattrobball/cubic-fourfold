module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.projective_leray_hirsch
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Logic.Function.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Order.SetNotation
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Defs
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import SymplecticGeometry.Topology.ComplexProjectiveSpace.Cohomology
public import SymplecticGeometry.Topology.ComplexProjectiveSpace.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import TauCeti.Topology.FiberBundle.Trivialization
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern.projectivization_hyperplane_power_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.local_chart

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "H[" K "," Y "," n "]" =>
  TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) Y n

/-- A finite projective-space atlas, nonvanishing of the fibre restriction in degree two,
and arbitrary total degree `N` give the Leray–Hirsch map with the powers of the degree-two
class from `0` through `R - 1`. -/
theorem nonzeroProjectiveLerayHirschAt {D B : TopCat.{0}} (f : D ⟶ B)
    (R N : ℕ) (hR : 2 ≤ R) (u : H[ℂ,D,2])
    (hu : ∀ z : B, TopCat.singularCohomologyMap
      (TopCat.ofHom (ContinuousMap.subtypeVal {x : D | f.hom x = z})) 2 u ≠ 0)
    (m : ℕ) (U : Fin m → Set B) (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = Set.univ)
    (ht : ∀ i, ∃ e : TopCat.of (f.hom ⁻¹' U i) ≅
      TopCat.of (U i × TauCeti.ComplexProjectiveSpace (R - 1)),
      ∀ x, ((e.hom x).1 : B) = f.hom x.val) :
    let p : OrdinaryCohomologyRing D ℂ :=
      DirectSum.of (fun n => (H[ℂ,D,n] : Type)) 2 u
    let J (d : ℕ) := {i : Fin R // 2 * i.val = d}
    let e (d : ℕ) (i : J d) := (p ^ i.val.val) d
    Function.Bijective (TopCat.lerayHirsch (k := ℂ) f N e) := by
  classical
  intro p J e
  let V := Fin R → ℂ
  let F := TopCat.of (Projectivization ℂ V)
  let C := TopCat.of (TauCeti.ComplexProjectiveSpace (R - 1))
  have hv : Module.finrank ℂ V = R := Module.finrank_fin_fun ℂ
  have hdim : Module.finrank ℂ V = R - 1 + 1 := by omega
  let h : C ≃ₜ F := Projectivization.complexProjectiveSpaceHomeomorph hdim
  have hne : Nonempty D ↔ Nonempty (B × C) := by
    constructor
    · rintro ⟨x⟩
      exact ⟨f.hom x, Classical.choice (inferInstance : Nonempty C)⟩
    · rintro ⟨⟨b, y⟩⟩
      obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hc b
      obtain ⟨a, -⟩ := ht i
      exact ⟨(a.inv (⟨b, hi⟩, y)).val⟩
  have charts (i : Fin m) : ∃ t : Bundle.Trivialization F f.hom, t.baseSet = U i := by
    obtain ⟨a, ha⟩ := ht i
    obtain ⟨t, ht'⟩ := local_trivialization_power_basis_surjective_local_chart
      f C (U i) (ho i) ⟨TopCat.homeoOfIso a, fun x => Subtype.ext (ha x)⟩ hne
    exact ⟨t.transFiberHomeomorph h, (t.transFiberHomeomorph_baseSet h).trans ht'⟩
  choose t hbase using charts
  have cover : ⋃ i ∈ (Finset.univ : Finset (Fin m)), (t i).baseSet = Set.univ := by
    simpa only [Finset.mem_univ, Set.iUnion_true, hbase] using hc
  have := Projectivization.projective_singularHomology (V := V) (ModuleCat.of ℂ ℂ) hdim
  refine TopCat.lerayHirsch_bijective_of_trivializations (k := ℂ) (F := F) (p := f)
    e Finset.univ t cover N (fun d _ => (chernFibreGroups V ℂ hdim d).1) ?_ _ le_rfl
  intro k _ z hz d _
  let g : F ⟶ D := (t k).fiberInclusion hz
  by_cases hd : ∃ i : Fin R, 2 * i.val = d
  · obtain ⟨i, rfl⟩ := hd
    let A := TopCat.of {x : D // f.hom x = z}
    let incl : A ⟶ D := TopCat.ofHom (ContinuousMap.subtypeVal {x : D | f.hom x = z})
    let a : A ≅ F := TopCat.isoOfHomeo ((t k).preimageSingletonHomeomorph hz)
    have hg : a.hom ≫ g = incl := by
      have heq : g = a.inv ≫ incl := by
        ext y
        show (t k).fiberInclusion hz y =
          (((t k).preimageSingletonHomeomorph hz).symm y).val
        simp only [Bundle.Trivialization.fiberInclusion_apply,
          Bundle.Trivialization.preimageSingletonHomeomorph_symm_apply]
      rw [heq, Iso.hom_inv_id_assoc]
    let w := TopCat.singularCohomologyMap g 2 u
    have hw : w ≠ 0 := by
      intro h0
      apply hu z
      change TopCat.singularCohomologyMap incl 2 u = 0
      rw [← hg, TopCat.singularCohomologyMap_comp_apply, show
        TopCat.singularCohomologyMap g 2 u = 0 from h0, map_zero]
    let y : OrdinaryCohomologyRing F ℂ := DirectSum.of (fun n => (H[ℂ,F,n] : Type)) 2 w
    have hp : ordinaryCohomologyPullback ℂ g.hom p = y := by
      change (ordinaryCohomologyPullback ℂ g.hom).toLinearMap
        (DirectSum.of (fun n => (H[ℂ,D,n] : Type)) 2 u) = _
      rw [ordinaryCohomologyPullback_toLinearMap, DirectSum.lmap_of]
    have hpow : Function.Bijective (LinearMap.toSpanSingleton ℂ _
        ((y ^ i.val) (2 * i.val))) := by
      let hcl := (F.uliftIntegralCohomologyIso 2).inv (Projectivization.hyperplaneClass V)
      let eIso := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
        (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℂ F).1
      let w' : H[ℂ,F,2] := eIso.hom.hom
        (((singularCoefficientChange (Int.castRingHom ℂ) F).1.2 2).hom hcl)
      let y' : OrdinaryCohomologyRing F ℂ := DirectSum.of (fun n => (H[ℂ,F,n] : Type)) 2 w'
      have gen : ∀ j : Fin R,
          Function.Bijective (LinearMap.toSpanSingleton ℂ _ ((y' ^ j.val) (2 * j.val))) := by
        intro j
        have h := projectivization_hyperplanePower_bijective V ℂ (j.cast hv.symm)
        simpa only [Fin.val_cast] using h
      obtain ⟨a, ha⟩ := (gen ⟨1, by omega⟩).2 w
      change a • ((y' ^ 1) 2) = w at ha
      rw [pow_one, show y' 2 = w' from DirectSum.of_eq_same _ _] at ha
      have hane : a ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at ha
        exact hw ha.symm
      have hyp : y = a • y' := by
        change DirectSum.of (fun n => (H[ℂ,F,n] : Type)) 2 w = a •
          DirectSum.of (fun n => (H[ℂ,F,n] : Type)) 2 w'
        rw [← ha, DirectSum.of_smul]
      rw [hyp, smul_pow, DirectSum.smul_apply]
      have hfun : ⇑(LinearMap.toSpanSingleton ℂ _
          (a ^ i.val • (y' ^ i.val) (2 * i.val))) =
          (LinearMap.toSpanSingleton ℂ _ ((y' ^ i.val) (2 * i.val))) ∘ (· * a ^ i.val) := by
        funext b
        simp [mul_smul]
      rw [hfun]
      exact (gen i).comp (mulRight_bijective₀ _ (pow_ne_zero _ hane))
    let : Unique (J (2 * i.val)) :=
      { default := ⟨i, rfl⟩
        uniq := fun j => Subtype.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left two_pos j.property)) }
    let L := LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton ℂ _ ((y ^ i.val) (2 * i.val))) hpow
    let b := (Module.Basis.singleton (J (2 * i.val)) ℂ).map L
    have heq : ⇑b = fun j => TopCat.singularCohomologyMap g (2 * i.val) (e _ j) := by
      funext j
      rw [Unique.eq_default j]
      change ((Module.Basis.singleton (J (2 * i.val)) ℂ).map L) _ =
        TopCat.singularCohomologyMap g (2 * i.val) ((p ^ i.val) (2 * i.val))
      rw [← Stack.ordinaryCohomologyPullback_apply ℂ g, map_pow, hp,
        Module.Basis.map_apply, Module.Basis.singleton_apply]
      exact (LinearMap.toSpanSingleton_apply ℂ _ _ _).trans (one_smul ℂ _)
    change LinearIndependent ℂ (fun j => TopCat.singularCohomologyMap g (2 * i.val) (e _ j)) ∧
      ⊤ ≤ Submodule.span ℂ (Set.range fun j =>
        TopCat.singularCohomologyMap g (2 * i.val) (e _ j))
    rw [← heq]
    exact ⟨b.linearIndependent, b.span_eq.ge⟩
  · have : IsEmpty (J d) := ⟨fun i => hd ⟨i.val, i.property⟩⟩
    have := (chernFibreGroups V ℂ hdim d).2 (by rw [hv]; exact hd)
    exact ⟨linearIndependent_empty_type, fun z _ => by
      rw [Subsingleton.elim z 0]
      exact Submodule.zero_mem _⟩

end HodgeAtoms
