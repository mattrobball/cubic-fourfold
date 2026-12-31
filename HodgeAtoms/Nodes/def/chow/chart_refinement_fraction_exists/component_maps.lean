module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
public import TauCeti.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.Topology.Sober
import HodgeAtoms.Nodes.«def».chow.reduced_stalk_eq_zero_of_components
import Hironaka.Resolution.Algebraic.Monomial.Geometric.Chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericPoints_locallyFinite

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u

/-- The prime ideal of an affine open attached to the generic point of a component of a
scheme is minimal among the primes of its ring of sections. -/
private theorem primeIdealOf_component_minimal {V : Scheme.{u}} {U : V.Opens}
    (hU : IsAffineOpen U)
    {y : V} (hyU : y ∈ U) (hyK : closure {y} ∈ irreducibleComponents V)
    (r : PrimeSpectrum Γ(V, U)) (hle : r.asIdeal ≤ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) :
    r = hU.primeIdealOf ⟨y, hyU⟩ := by
  have hy_eq : hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) = y :=
    hU.fromSpec_primeIdealOf ⟨y, hyU⟩
  rw [irreducibleComponents_eq_maximals_closed V, Set.mem_ofPred_eq] at hyK
  set t : V := hU.fromSpec r with htdef
  have hy_cl_t : y ∈ closure ({t} : Set V) := by
    have hq_in : hU.primeIdealOf ⟨y, hyU⟩ ∈
        closure ({r} : Set (PrimeSpectrum Γ(V, U))) := by
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
      exact SetLike.coe_subset_coe.mpr hle
    have hsub : hU.fromSpec '' closure ({r} : Set (PrimeSpectrum Γ(V, U))) ⊆
        closure ({t} : Set V) := by
      refine (image_closure_subset_closure_image
        (s := ({r} : Set (PrimeSpectrum Γ(V, U)))) hU.fromSpec.continuous).trans ?_
      refine closure_mono ?_
      intro x hx
      rcases hx with ⟨p, hp, rfl⟩
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact Set.mem_singleton_iff.mpr htdef.symm
    exact hsub ⟨_, hq_in, hy_eq⟩
  have hirr_t : IsIrreducible (closure ({t} : Set V)) := isIrreducible_singleton.closure
  have hcl_t : closure ({y} : Set V) ⊆ closure ({t} : Set V) :=
    closure_minimal (Set.singleton_subset_iff.mpr hy_cl_t) isClosed_closure
  have hcl_y : closure ({t} : Set V) ⊆ closure ({y} : Set V) :=
    hyK.2 ⟨isClosed_closure, hirr_t⟩ hcl_t
  have hclo : closure ({y} : Set V) = closure ({t} : Set V) :=
    Set.Subset.antisymm hcl_t hcl_y
  have h2 : Inseparable y t := inseparable_iff_closure_eq.mpr hclo
  have hty : t = y := (Inseparable.eq h2).symm
  exact hU.fromSpec.isOpenEmbedding.injective
    (htdef.symm.trans (hty.trans hy_eq.symm))

/-- The kernel of the stalk map at a point of a cycle component is the extension of the
corresponding prime ideal of an affine open neighbourhood. -/
private theorem ker_stalkMap_cycleComponent {V : Scheme.{u}} (y : V)
    (w : cycleComponent V y) (U : V.Opens) (hU : IsAffineOpen U)
    (hzU : cycleComponentι V y w ∈ U) (hyU : y ∈ U) :
    RingHom.ker ((cycleComponentι V y).stalkMap w).hom =
      Ideal.map (V.presheaf.germ U (cycleComponentι V y w) hzU).hom
        (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
  have hker_id : (cycleComponentι V y).ker =
      Scheme.IdealSheafData.vanishingIdeal (X := V) ⟨closure {y}, isClosed_closure⟩ :=
    Scheme.IdealSheafData.ker_subschemeι _
  set qY := hU.primeIdealOf ⟨y, hyU⟩ with hqY
  have hy_eq : hU.fromSpec qY = y := hU.fromSpec_primeIdealOf ⟨y, hyU⟩
  have hpre : hU.fromSpec ⁻¹' closure {y} =
      PrimeSpectrum.zeroLocus (qY.asIdeal : Set Γ(V, U)) := by
    rw [← hy_eq]
    ext (t : PrimeSpectrum Γ(V, U))
    change hU.fromSpec t ∈ closure {hU.fromSpec qY} ↔
      (qY.asIdeal : Set Γ(V, U)) ⊆ (t.asIdeal : Set Γ(V, U))
    constructor
    · intro ht
      have h1 : hU.fromSpec qY ⤳ hU.fromSpec t := specializes_iff_mem_closure.mpr ht
      have h2 : qY ⤳ t := hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp h1
      exact (PrimeSpectrum.le_iff_specializes qY t).mpr h2
    · intro ht
      have h1 : qY ⤳ t := (PrimeSpectrum.le_iff_specializes qY t).mp ht
      exact specializes_iff_mem_closure.mp (h1.map hU.fromSpec.continuous)
  have hideal : (Scheme.IdealSheafData.vanishingIdeal
      (X := V) ⟨closure {y}, isClosed_closure⟩).ideal ⟨U, hU⟩ = qY.asIdeal :=
    (congrArg PrimeSpectrum.vanishingIdeal hpre).trans
      (by rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, qY.isPrime.radical])
  rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion, hker_id,
    Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ _ hzU, hideal]

/-- The fraction-field maps from the components through a point of a reduced locally Noetherian
scheme form a finite separating family. -/
@[blueprint "chart_refinement_component_maps"]
theorem chartRefinementComponentMaps {V : Scheme.{u}} [IsReduced V]
    [IsLocallyNoetherian V] (z : V) :
    let I : Type _ := {q : Σ y : V, cycleComponent V y //
      closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z}
    ∃ (_ : Finite I)
      (φ : ∀ i : I, V.presheaf.stalk z →+* (cycleComponent V i.val.1).functionField),
      (∀ i a, φ i a =
        ((algebraMap ((cycleComponent V i.val.1).presheaf.stalk i.val.2)
          (cycleComponent V i.val.1).functionField).comp
          ((cycleComponentι V i.val.1).stalkMap i.val.2).hom)
          (i.property.2.symm ▸ a)) ∧
      (∀ a : V.presheaf.stalk z, (∀ i, φ i a = 0) → a = 0) ∧
      (∀ i j, i ≠ j → ∃ a : V.presheaf.stalk z, φ i a ≠ 0 ∧ φ j a = 0) := by
  show ∃ (_ : Finite {q : Σ y : V, cycleComponent V y //
      closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z})
      (φ : ∀ i : {q : Σ y : V, cycleComponent V y //
        closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z},
        V.presheaf.stalk z →+* (cycleComponent V i.val.1).functionField), _
  -- transports along point equalities
  have hcast_add : ∀ {z₁ z₂ : V} (h : z₁ = z₂) (a b : V.presheaf.stalk z₁),
      h ▸ (a + b) = h ▸ a + h ▸ b := by intro z₁ z₂ h a b; subst h; rfl
  have hcast_mul : ∀ {z₁ z₂ : V} (h : z₁ = z₂) (a b : V.presheaf.stalk z₁),
      h ▸ (a * b) = h ▸ a * h ▸ b := by intro z₁ z₂ h a b; subst h; rfl
  have hcast_one : ∀ {z₁ z₂ : V} (h : z₁ = z₂),
      h ▸ (1 : V.presheaf.stalk z₁) = 1 := by intro z₁ z₂ h; subst h; rfl
  have hcast_zero : ∀ {z₁ z₂ : V} (h : z₁ = z₂),
      h ▸ (0 : V.presheaf.stalk z₁) = 0 := by intro z₁ z₂ h; subst h; rfl
  -- finiteness of the index type
  obtain ⟨t, ht_nhds, ht_fin⟩ := SchemeFundamentalCyclePreparation.genericPoints_locallyFinite V z
  rcases mem_nhds_iff.mp ht_nhds with ⟨s, hs_sub_t, hs_open, hz_s⟩
  have hy_s : ∀ {y : V}, closure {y} ∈ irreducibleComponents V → z ∈ closure {y} → y ∈ s := by
    intro y hyK hyz
    by_contra hy_not
    have hsub : closure {y} ⊆ (s : Set V)ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hy_not) (isClosed_compl_iff.mpr hs_open)
    exact hsub hyz hz_s
  have hz_mem_closure : ∀ i : {q : Σ y : V, cycleComponent V y //
      closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z},
      z ∈ closure {i.val.1} := by
    intro i
    have hmem : z ∈ Set.range (cycleComponentι V i.val.1) := ⟨i.val.2, i.property.2⟩
    rwa [range_cycleComponentι] at hmem
  have hfinI : Finite {q : Σ y : V, cycleComponent V y //
      closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z} := by
    have hsub : (s : Set V) ∩ genericPoints V ⊆ t ∩ genericPoints V :=
      Set.inter_subset_inter_left (genericPoints V) hs_sub_t
    let g : {q : Σ y : V, cycleComponent V y //
        closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z} →
        {x : V // x ∈ s ∩ genericPoints V} :=
      fun i => ⟨i.val.1, hy_s i.property.1 (hz_mem_closure i), i.property.1⟩
    have hg : Function.Injective g := by
      rintro ⟨⟨y₁, w₁⟩, hK₁, h₁z⟩ ⟨⟨y₂, w₂⟩, hK₂, h₂z⟩ h
      have hy12 : y₁ = y₂ := congrArg Subtype.val h
      subst y₂
      have hw : w₁ = w₂ :=
        (cycleComponentι V y₁).isClosedEmbedding.injective (h₁z.trans h₂z.symm)
      subst w₂
      rfl
    set_option linter.style.haveILetI false in
    haveI : Fintype {x : V // x ∈ s ∩ genericPoints V} := (ht_fin.subset hsub).fintype
    exact Finite.of_injective g hg
  -- the family of maps
  refine ⟨hfinI, fun i => ?_, ?_, ?_, ?_⟩
  · exact {
      toFun := fun a =>
        ((algebraMap ((cycleComponent V i.val.1).presheaf.stalk i.val.2)
          (cycleComponent V i.val.1).functionField).comp
          ((cycleComponentι V i.val.1).stalkMap i.val.2).hom)
          (i.property.2.symm ▸ a)
      map_mul' := by
        intro a b
        rw [hcast_mul i.property.2.symm a b]
        exact map_mul _ _ _
      map_one' := by rw [hcast_one i.property.2.symm]; exact map_one _
      map_zero' := by rw [hcast_zero i.property.2.symm]; exact map_zero _
      map_add' := by
        intro a b
        rw [hcast_add i.property.2.symm a b]
        exact map_add _ _ _ }
  · intro i a
    rfl
  · intro a ha
    exact reduced_stalk_eq_zero_of_components z a (fun y w hy h =>
      ha ⟨⟨y, w⟩, hy, h⟩)
  · rintro i j hij
    rcases i with ⟨⟨y₁, w₁⟩, hK₁, h₁z⟩
    rcases j with ⟨⟨y₂, w₂⟩, hK₂, h₂z⟩
    have hy12 : y₁ ≠ y₂ := by
      intro he
      subst he
      have hww : w₁ = w₂ :=
        (cycleComponentι V y₁).isClosedEmbedding.injective (h₁z.trans h₂z.symm)
      subst hww
      exact hij rfl
    have hmem_closure : ∀ {y : V} {w : cycleComponent V y},
        closure {y} ∈ irreducibleComponents V → cycleComponentι V y w = z →
          z ∈ closure {y} := by
      intro y w hyK h
      have hmem : z ∈ Set.range (cycleComponentι V y) := ⟨w, h⟩
      rwa [range_cycleComponentι] at hmem
    -- an affine open containing z (hence both generic points)
    obtain ⟨U, hU, hzU⟩ : ∃ U : V.Opens, IsAffineOpen U ∧ z ∈ U := by
      obtain ⟨U, hU, hzU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
        V.isBasis_affineOpens (show z ∈ (⊤ : V.Opens) from trivial)
      exact ⟨U, hU, hzU⟩
    have hy₁U : y₁ ∈ U := by
      by_contra h
      have hsub : closure {y₁} ⊆ (U : Set V)ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr h) (isClosed_compl_iff.mpr U.is_open')
      exact hsub (hmem_closure hK₁ h₁z) hzU
    have hy₂U : y₂ ∈ U := by
      by_contra h
      have hsub : closure {y₂} ⊆ (U : Set V)ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr h) (isClosed_compl_iff.mpr U.is_open')
      exact hsub (hmem_closure hK₂ h₂z) hzU
    -- subst the point equality so the cast for j is defeq to the identity
    subst h₂z
    -- a section above y₂'s prime but not above y₁'s
    have hle : ¬ (hU.primeIdealOf ⟨y₂, hy₂U⟩).asIdeal ≤
        (hU.primeIdealOf ⟨y₁, hy₁U⟩).asIdeal := by
      intro h21
      have hqq := primeIdealOf_component_minimal hU hy₁U hK₁
        (hU.primeIdealOf ⟨y₂, hy₂U⟩) h21
      have hy12' : y₁ = y₂ := (hU.fromSpec_primeIdealOf ⟨y₁, hy₁U⟩).symm.trans
        ((congrArg hU.fromSpec hqq.symm).trans (hU.fromSpec_primeIdealOf ⟨y₂, hy₂U⟩))
      exact hy12 hy12'
    obtain ⟨a₀, ha₀₂, ha₀₁⟩ := IsConcreteLE.not_le_iff_exists.mp hle
    refine ⟨(V.presheaf.germ U _ hzU).hom a₀, ?_, ?_⟩
    · -- φ i a ≠ 0
      by_contra hzero
      have hinj := IsFractionRing.injective ((cycleComponent V y₁).presheaf.stalk w₁)
        (cycleComponent V y₁).functionField
      have h0 : (algebraMap ((cycleComponent V y₁).presheaf.stalk w₁)
            (cycleComponent V y₁).functionField)
          (((cycleComponentι V y₁).stalkMap w₁).hom
            (h₁z.symm ▸ (V.presheaf.germ U _ hzU).hom a₀)) = 0 := hzero
      have h0' : (algebraMap ((cycleComponent V y₁).presheaf.stalk w₁)
            (cycleComponent V y₁).functionField)
          (((cycleComponentι V y₁).stalkMap w₁).hom
            (h₁z.symm ▸ (V.presheaf.germ U _ hzU).hom a₀)) =
          (algebraMap ((cycleComponent V y₁).presheaf.stalk w₁)
            (cycleComponent V y₁).functionField) 0 := by
        rw [map_zero]; exact h0
      have hstk : ((cycleComponentι V y₁).stalkMap w₁).hom
          (h₁z.symm ▸ (V.presheaf.germ U _ hzU).hom a₀) = 0 := hinj h0'
      have hzU₁' : cycleComponentι V y₁ w₁ ∈ U := h₁z.symm ▸ hzU
      rw [Hironaka.Monomial.germ_eqRec h₁z hzU a₀] at hstk
      -- hstk : (stalkMap).hom ((germ U _ hzU₁').hom a₀) = 0
      have hker := ker_stalkMap_cycleComponent y₁ w₁ U hU hzU₁' hy₁U
      have hmem : (V.presheaf.germ U _ hzU₁').hom a₀ ∈ RingHom.ker
          ((cycleComponentι V y₁).stalkMap w₁).hom := by
        rw [RingHom.mem_ker]; exact hstk
      set_option linter.style.haveILetI false in
      letI : Algebra Γ(V, U) (V.presheaf.stalk _) :=
        V.presheaf.algebra_section_stalk ⟨_, hzU₁'⟩
      have hgalg : algebraMap Γ(V, U) (V.presheaf.stalk _) =
          (V.presheaf.germ U _ hzU₁').hom := rfl
      rw [hker, ← hgalg] at hmem
      set_option linter.style.haveILetI false in
      haveI := hU.isLocalization_stalk ⟨cycleComponentι V y₁ w₁, hzU₁'⟩
      obtain ⟨m, hm, hma⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (M := (hU.primeIdealOf ⟨cycleComponentι V y₁ w₁, hzU₁'⟩).asIdeal.primeCompl)
        (S := V.presheaf.stalk _)
        (hU.primeIdealOf ⟨y₁, hy₁U⟩).asIdeal a₀).mp hmem
      have hm_in_q1 : m ∈ (hU.primeIdealOf ⟨y₁, hy₁U⟩).asIdeal :=
        ((hU.primeIdealOf ⟨y₁, hy₁U⟩).isPrime.mem_or_mem hma).resolve_right ha₀₁
      have hmem_cl : cycleComponentι V y₁ w₁ ∈ closure {y₁} := by
        have hrange := range_cycleComponentι (X := V) (x := y₁)
        rw [← hrange]; exact ⟨w₁, rfl⟩
      have hy1c : y₁ ⤳ cycleComponentι V y₁ w₁ :=
        specializes_iff_mem_closure.mpr hmem_cl
      have hy1eq : hU.fromSpec (hU.primeIdealOf ⟨y₁, hy₁U⟩) = y₁ :=
        hU.fromSpec_primeIdealOf ⟨y₁, hy₁U⟩
      have hceq : hU.fromSpec
          (hU.primeIdealOf ⟨cycleComponentι V y₁ w₁, hzU₁'⟩) = cycleComponentι V y₁ w₁ :=
        hU.fromSpec_primeIdealOf ⟨_, hzU₁'⟩
      have h1 : hU.fromSpec (hU.primeIdealOf ⟨y₁, hy₁U⟩) ⤳
          hU.fromSpec (hU.primeIdealOf ⟨cycleComponentι V y₁ w₁, hzU₁'⟩) := by
        rw [hy1eq, hceq]; exact hy1c
      have h2 := hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp h1
      have h3 := (PrimeSpectrum.le_iff_specializes _ _).mpr h2
      have hqc : (hU.primeIdealOf ⟨y₁, hy₁U⟩).asIdeal ≤
          (hU.primeIdealOf ⟨cycleComponentι V y₁ w₁, hzU₁'⟩).asIdeal :=
        (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr h3
      exact hm (hqc hm_in_q1)
    · -- φ j a = 0
      have hb₂ : (V.presheaf.germ U (cycleComponentι V y₂ w₂) hzU).hom a₀ ∈
          Ideal.map (V.presheaf.germ U (cycleComponentι V y₂ w₂) hzU).hom
            (hU.primeIdealOf ⟨y₂, hy₂U⟩).asIdeal :=
        Ideal.mem_map_of_mem _ ha₀₂
      have hker₂ := ker_stalkMap_cycleComponent y₂ w₂ U hU hzU hy₂U
      rw [← hker₂] at hb₂
      have hzero := RingHom.mem_ker.mp hb₂
      show ((algebraMap ((cycleComponent V y₂).presheaf.stalk w₂)
            (cycleComponent V y₂).functionField).comp
          ((cycleComponentι V y₂).stalkMap w₂).hom)
        ((V.presheaf.germ U _ hzU).hom a₀) = 0
      show (algebraMap ((cycleComponent V y₂).presheaf.stalk w₂)
          (cycleComponent V y₂).functionField)
        (((cycleComponentι V y₂).stalkMap w₂).hom
          ((V.presheaf.germ U _ hzU).hom a₀)) = 0
      rw [hzero, map_zero]


end HodgeAtoms.Stack

