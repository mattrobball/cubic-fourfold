module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_chart
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Hironaka.Algebra.RegularSmooth.Presentation
import Mathlib.RingTheory.Flat.Stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_closure

public section
open TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- Localize a section at the image of a base prime, retaining its kernel. -/
theorem bigJFixed_local_section {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (ρ : B →ₐ[R] R) (p : Ideal R) [p.IsPrime] :
    let P := p.comap ρ.toRingHom
    ∃ (_ : Algebra (Localization.AtPrime p) (Localization.AtPrime P))
      (r : Localization.AtPrime P →ₐ[Localization.AtPrime p] Localization.AtPrime p),
      RingHom.ker r.toRingHom = (RingHom.ker ρ.toRingHom).map (algebraMap B (Localization.AtPrime P)) := by
  intro P
  have h : p = P.comap (algebraMap R B) := by
    ext x
    change x ∈ p ↔ ρ (algebraMap R B x) ∈ p
    rw [ρ.commutes]
    rfl
  let i := Localization.localRingHom p P (algebraMap R B) h
  let r := Localization.localRingHom P p ρ.toRingHom rfl
  have comp : r.comp i = RingHom.id _ := by
    unfold r i
    rw [← Localization.localRingHom_comp]
    have e : ρ.toRingHom.comp (algebraMap R B) = RingHom.id R := by
      ext x; exact ρ.commutes x
    simp only [e,Localization.localRingHom_id]
  let := i.toAlgebra
  exact ⟨this, { toRingHom := r, commutes' := fun x => DFunLike.congr_fun comp x },
    Localization.ker_localRingHom_of_surjective ρ.toRingHom p (fun x => ⟨algebraMap R B x,ρ.commutes x⟩)⟩

/-- A two-generator section ideal gives a connected principal open if the
other generator cuts out its closure. The base of the retraction may be
localized independently of a chosen coordinate model. -/
theorem bigJFixed_punctured_retraction {R B : Type} [CommRing R] [IsLocalRing R]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra R B]
    (ρ : B →ₐ[R] R) (x y : B) (hxy : x * y = 0)
    (hI : RingHom.ker (algebraMap B (Localization.Away x)) = Ideal.span {y})
    (hρ : RingHom.ker ρ.toRingHom = Ideal.span {x} ⊔ Ideal.span {y}) :
    IsConnected (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum B)) := by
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
  change RingHom.ker (algebraMap B L) = I at hI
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

/-- On the local scheme at any point of the origin section of an affine
flat split node chart, both punctured coordinate opens are connected. -/
theorem bigJFixed_local_branch {R B : Type} [CommRing R] [CommRing B] [IsNoetherianRing B]
    [Algebra (NodeAlgebra R 0) B] [Module.Flat (NodeAlgebra R 0) B] [Algebra R B]
    (ρ : B →ₐ[R] R) (p : Ideal R) [p.IsPrime]
    (hk : RingHom.ker ρ.toRingHom = Ideal.span {algebraMap (NodeAlgebra R 0) B (coord (0 : R) 0)} ⊔
      Ideal.span {algebraMap (NodeAlgebra R 0) B (coord (0 : R) 1)}) (w : Fin 2) :
    let P := p.comap ρ.toRingHom
    let L := Localization.AtPrime P
    let x := algebraMap B L (algebraMap (NodeAlgebra R 0) B (coord (0 : R) w))
    IsConnected (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum L)) := by
  intro P L x
  let b (j : Fin 2) := algebraMap B L (algebraMap (NodeAlgebra R 0) B (coord (0 : R) j))
  have be (j) : b j = algebraMap (NodeAlgebra R 0) L (coord (0 : R) j) :=
    (IsScalarTower.algebraMap_apply (NodeAlgebra R 0) B L _).symm
  have : Module.Flat (NodeAlgebra R 0) L := Module.Flat.trans (NodeAlgebra R 0) B L
  obtain ⟨_,r,hr⟩ := bigJFixed_local_section ρ p
  rw [hk,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton] at hr
  apply bigJFixed_punctured_retraction r (b w) (b (1-w))
  · rw [be,be,← map_mul,coord_mul_coord_one_sub,map_zero,map_zero]
  · rw [be,be]
    exact bigJFixed_branch_annihilator R L w
  · fin_cases w
    · exact hr
    · exact hr.trans (sup_comm _ _)

end HodgeAtoms
