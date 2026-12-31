module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalHyperplaneClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.GDelta.MetrizableSpace
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalHyperplaneClass.api
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern.projectivization_hyperplane_power_coefficients
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.injective
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_hyperplane.hyperplane_chern_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.local_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Defs
public import Hironaka.Scheme.Snc.RelativeDimensionConstant
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
import TauCeti.Topology.FiberBundle.Trivialization
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Cohomology
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Homeomorph
import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.Basic
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)

local notation "H[" K "," Y "," n "]" =>
  TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) Y n

/-- On projective space any nonzero complex class of degree two generates
the even cohomology, since it is a nonzero multiple of the hyperplane. -/
private theorem nonzeroProjectivePower
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (hr : 2 ≤ Module.finrank ℂ V)
    (u : H[ℂ,TopCat.of (Projectivization ℂ V),2]) (hu : u ≠ 0)
    (i : Fin (Module.finrank ℂ V)) :
    let F := TopCat.of (Projectivization ℂ V)
    let p : OrdinaryCohomologyRing F ℂ :=
      DirectSum.of (fun n => (H[ℂ,F,n] : Type)) 2 u
    Function.Bijective (LinearMap.toSpanSingleton ℂ _ ((p ^ i.val) (2 * i.val))) := by
  intro F p
  let H (n : ℕ) := (H[ℂ,F,n] : Type)
  let h := (F.uliftIntegralCohomologyIso 2).inv (Projectivization.hyperplaneClass V)
  let e := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
    (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℂ F).1
  let w : H 2 := e.hom.hom (((singularCoefficientChange (Int.castRingHom ℂ) F).1.2 2).hom h)
  let y : OrdinaryCohomologyRing F ℂ := DirectSum.of H 2 w
  have gen (j : Fin (Module.finrank ℂ V)) :
      Function.Bijective (LinearMap.toSpanSingleton ℂ _ ((y ^ j.val) (2 * j.val))) :=
    projectivization_hyperplanePower_bijective V ℂ j
  obtain ⟨a, ha⟩ := (gen ⟨1, hr⟩).2 u
  change a • ((y ^ 1) 2) = u at ha
  rw [pow_one, show y 2 = w from DirectSum.of_eq_same _ _] at ha
  have hne : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ha
    exact hu ha.symm
  have hp : p = a • y := by
    change DirectSum.of H 2 u = a • DirectSum.of H 2 w
    rw [← ha, DirectSum.of_smul]
  rw [hp, smul_pow, DirectSum.smul_apply]
  have eq : ⇑(LinearMap.toSpanSingleton ℂ _ (a ^ i.val • (y ^ i.val) (2 * i.val))) =
      (LinearMap.toSpanSingleton ℂ _ ((y ^ i.val) (2 * i.val))) ∘ (· * a ^ i.val) := by
    funext b
    simp only [Function.comp_apply, LinearMap.toSpanSingleton_apply, mul_smul]
  rw [eq]
  exact (gen i).comp (mulRight_bijective₀ _ (pow_ne_zero _ hne))

/-- A finite projective-space atlas and nonvanishing of the fibre restrictions
in degree two suffice for the power classes to give Leray–Hirsch. -/
theorem nonzeroProjectiveLerayHirsch {D B : TopCat.{0}} (f : D ⟶ B)
    (r : ℕ) (hr : 2 ≤ r) (u : H[ℂ,D,2])
    (hu : ∀ z : B, TopCat.singularCohomologyMap
      (TopCat.ofHom (ContinuousMap.subtypeVal {x : D | f.hom x = z})) 2 u ≠ 0)
    (m : ℕ) (U : Fin m → Set B) (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = Set.univ)
    (ht : ∀ i, ∃ e : TopCat.of (f.hom ⁻¹' U i) ≅
      TopCat.of (U i × TauCeti.ComplexProjectiveSpace (r - 1)),
      ∀ x, ((e.hom x).1 : B) = f.hom x.val) :
    let p : OrdinaryCohomologyRing D ℂ := DirectSum.of (fun n => (H[ℂ,D,n] : Type)) 2 u
    let J (d : ℕ) := {i : Fin r // 2 * i.val = d}
    let e (d : ℕ) (i : J d) := (p ^ i.val.val) d
    Function.Bijective (TopCat.lerayHirsch (k := ℂ) f (2 * r) e) := by
  classical
  intro p J e
  let V := Fin r → ℂ
  let F := TopCat.of (Projectivization ℂ V)
  let C := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
  have hv : Module.finrank ℂ V = r := Module.finrank_fin_fun ℂ
  have hdim : Module.finrank ℂ V = r - 1 + 1 := by omega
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
    e Finset.univ t cover (2 * r) (fun d _ => (chernFibreGroups V ℂ hdim d).1) ?_ _ le_rfl
  intro k _ z hz d _
  let g : F ⟶ D := (t k).fiberInclusion hz
  by_cases hd : ∃ i : Fin r, 2 * i.val = d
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
    let : Unique (J (2 * i.val)) :=
      { default := ⟨i, rfl⟩
        uniq := fun j => Subtype.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left two_pos j.property)) }
    let L := LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton ℂ _ ((y ^ i.val) (2 * i.val)))
      (nonzeroProjectivePower V (by omega) w hw ⟨i.val, by rw [hv]; exact i.isLt⟩)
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
      ⊤ ≤ Submodule.span ℂ (Set.range fun j => TopCat.singularCohomologyMap g (2 * i.val) (e _ j))
    rw [← heq]
    exact ⟨b.linearIndependent, b.span_eq.ge⟩
  · have : IsEmpty (J d) := ⟨fun i => hd ⟨i.val, i.property⟩⟩
    have := (chernFibreGroups V ℂ hdim d).2 (by rw [hv]; exact hd)
    exact ⟨linearIndependent_empty_type, fun z _ => by
      rw [Subsingleton.elim z 0]
      exact Submodule.zero_mem _⟩

end HodgeAtoms
