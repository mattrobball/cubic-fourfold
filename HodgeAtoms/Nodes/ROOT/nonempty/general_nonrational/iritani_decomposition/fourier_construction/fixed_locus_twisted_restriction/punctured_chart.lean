module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_closure

public section
open CategoryTheory AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- Both punctured coordinate opens are connected, also on nonreduced local
charts split by the node section. -/
theorem bigJFixed_punctured_chart {R B : Type} [CommRing R] [IsLocalRing R]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra (NodeAlgebra R 0) B] [Module.Flat (NodeAlgebra R 0) B] [Algebra R B]
    (ρ : B →ₐ[R] R) (i : Fin 2) :
    let x := algebraMap (NodeAlgebra R 0) B (coord (0 : R) i)
    let y := algebraMap (NodeAlgebra R 0) B (coord (0 : R) (1-i))
    RingHom.ker ρ.toRingHom = Ideal.span {x} ⊔ Ideal.span {y} →
    _root_.IsConnected (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum B)) := by
  intro x y hρ
  let I := Ideal.span {y}
  let q := Ideal.Quotient.mk I
  have hk : I ≤ RingHom.ker ρ.toRingHom := hρ.symm ▸ le_sup_right
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (fun h => (RingHom.ker_ne_top ρ.toRingHom) (top_unique (h ▸ hk)))
  have : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let r := Ideal.Quotient.liftₐ I ρ (fun a ha => RingHom.mem_ker.mp (hk ha))
  have hker : RingHom.ker r.toRingHom = Ideal.span {q x} := by
    have e : (RingHom.ker ρ.toRingHom).map q = RingHom.ker r.toRingHom := by
      rw [show RingHom.ker ρ.toRingHom = (RingHom.ker r.toRingHom).comap q by
        ext z
        rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
        rfl]
      exact Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective _
    rw [← e, hρ, Ideal.map_sup, show (Ideal.span {y}).map q = ⊥ from
      Ideal.map_mk_eq_bot_of_le le_rfl, sup_bot_eq, Ideal.map_span, Set.image_singleton]
  let L := Localization.Away x
  have hI : RingHom.ker (algebraMap B L) = I := bigJFixed_branch_annihilator R B i
  have hreg : IsRegular (q x) := by
    rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
    intro z hz
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    change q a * q x = 0 at hz
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← hI, RingHom.mem_ker, map_mul] at hz
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hI, RingHom.mem_ker]
    exact (IsLocalization.Away.algebraMap_isUnit x (S := L)).mul_left_eq_zero.mp hz
  have conn := bigJFixed_branch_connected r (q x) hreg hker
  have he : PrimeSpectrum.comap q '' (PrimeSpectrum.basicOpen (q x) : Set (PrimeSpectrum (B ⧸ I))) =
      (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum B)) := by
    ext p
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hp
      have hxy : x * y = 0 := by
        unfold x y
        rw [← map_mul, coord_mul_coord_one_sub, map_zero, map_zero]
      have hy := (p.isPrime.mem_or_mem (show x*y ∈ p.asIdeal by rw [hxy]; exact p.asIdeal.zero_mem)).resolve_left hp
      have h : p ∈ Set.range (PrimeSpectrum.comap q) := by
        rw [range_comap_of_surjective _ q Ideal.Quotient.mk_surjective]
        change RingHom.ker (Ideal.Quotient.mk I) ≤ p.asIdeal
        rw [Ideal.mk_ker]
        exact (Ideal.span_singleton_le_iff_mem _).mpr hy
      obtain ⟨a,rfl⟩ := h
      exact ⟨a,hp,rfl⟩
  rw [← he]
  exact conn.image _ (PrimeSpectrum.continuous_comap q).continuousOn

/-- In a split node chart a point on each side pins down the two punctured opens. -/
theorem bigJFixed_branch_labels {R B : Type} [CommRing R] [IsLocalRing R]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra (NodeAlgebra R 0) B] [Module.Flat (NodeAlgebra R 0) B] [Algebra R B]
    (ρ : B →ₐ[R] R) {C : Scheme.{0}} (f : Spec (.of B) ⟶ C) (U V : C.Opens)
    (hd : Disjoint (U : Set C) V) :
    let x := algebraMap (NodeAlgebra R 0) B (coord (0 : R) 0)
    let y := algebraMap (NodeAlgebra R 0) B (coord (0 : R) 1)
    let A := Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away x))))
    let D := Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away y))))
    RingHom.ker ρ.toRingHom = Ideal.span {x} ⊔ Ideal.span {y} →
    f ⁻¹' ((U : Set C) ∪ V) = A ∪ D →
    (A ∩ f ⁻¹' (U : Set C)).Nonempty → (D ∩ f ⁻¹' (V : Set C)).Nonempty →
    f ⁻¹' Set.range U.ι = A ∧ f ⁻¹' Set.range V.ι = D := by
  intro x y A D hk cov ha hd'
  have ca : _root_.IsConnected A := by
    change _root_.IsConnected (Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away x))))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away x) x]
    exact bigJFixed_punctured_chart ρ 0 hk
  have cd : _root_.IsConnected D := by
    change _root_.IsConnected (Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away y))))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away y) y]
    exact bigJFixed_punctured_chart ρ 1 (hk.trans (sup_comm _ _))
  have ho := U.isOpen.preimage f.continuous
  have hv := V.isOpen.preimage f.continuous
  have dis := hd.preimage f
  rw [Set.preimage_union] at cov
  have au := ca.2.subset_left_of_subset_union ho hv dis (cov.symm ▸ Set.subset_union_left) ha
  have dv := cd.2.subset_left_of_subset_union hv ho dis.symm
    (by rw [Set.union_comm, cov]; exact Set.subset_union_right) hd'
  rw [U.range_ι, V.range_ι]
  constructor
  · refine Set.Subset.antisymm (fun z hz => ?_) au
    exact ((Set.ext_iff.mp cov z).mp (.inl hz)).resolve_right fun h =>
      Set.disjoint_left.mp dis hz (dv h)
  · refine Set.Subset.antisymm (fun z hz => ?_) dv
    exact ((Set.ext_iff.mp cov z).mp (.inr hz)).resolve_left fun h =>
      Set.disjoint_left.mp dis (au h) hz

end HodgeAtoms
