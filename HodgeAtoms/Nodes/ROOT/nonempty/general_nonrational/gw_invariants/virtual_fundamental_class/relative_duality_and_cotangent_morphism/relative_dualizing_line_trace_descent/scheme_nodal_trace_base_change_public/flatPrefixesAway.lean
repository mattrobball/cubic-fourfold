module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.RegularToQuasiRegular
import StacksFrontier.AlgebraicGeometry.RegularImmersion.Algebra
import StacksFrontier.RingTheory.Flat.FlatLocusAway
import StacksFrontier.RingTheory.Flat.FlatAtPointCriteria
import StacksFrontier.RingTheory.Flat.OpenFlatLocus
import StacksFrontier.RingTheory.Flat.OpenFlatLocusNoetherian
import StacksFrontier.RingTheory.SpreadingOut.RegularSequence
import TauCeti.Algebra.Module.FinitePresentation

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Near a point of the zero locus, all initial segments of a regular sequence with flat quotient
have flat quotients. -/
theorem exists_away_weaklyRegular_flatPrefixes {R A : Type u} [CommRing R] [CommRing A]
    (ρ : R →+* A) (hρ : Smooth (Spec.map (CommRingCat.ofHom ρ))) {c : ℕ} (r : Fin c → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hflat : ((Ideal.Quotient.mk (Ideal.ofList (List.ofFn r))).comp ρ).Flat)
    (P : Ideal A) [P.IsPrime] (hP : ∀ j, r j ∈ P) :
    ∃ s : A, s ∉ P ∧
      RingTheory.Sequence.IsWeaklyRegular (Localization.Away s)
        (List.ofFn (algebraMap A (Localization.Away s) ∘ r)) ∧
      ∀ j ≤ c, ((Ideal.Quotient.mk (Ideal.ofList ((List.ofFn
        (algebraMap A (Localization.Away s) ∘ r)).take j))).comp
          ((algebraMap A (Localization.Away s)).comp ρ)).Flat := by
  classical
  let : Algebra R A := ρ.toAlgebra
  have := hρ
  have hFlatSpec : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom ρ)) := inferInstance
  have hFlatRing : RingHom.Flat ρ := AlgebraicGeometry.Flat.SpecMap_iff.mp hFlatSpec
  have hLfpSpec : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom ρ)) := inferInstance
  have hFPRing : RingHom.FinitePresentation ρ :=
    (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom ρ)).mp hLfpSpec
  have hFlatA : Module.Flat R A := hFlatRing
  have hFPA : Algebra.FinitePresentation R A := hFPRing
  have hqr : Stacks.RingTheory.Sequence.IsQuasiRegular A (List.ofFn r) :=
    Stacks.AlgebraicGeometry.RegularIdealSheaf.isQuasiRegular_ofFn_of_isWeaklyRegular r hreg
  have hEqSet : Ideal.ofList (List.ofFn r) = Ideal.span (Set.range r) := by
    show Ideal.span {x | x ∈ List.ofFn r} = Ideal.span (Set.range r)
    congr 1
    ext x
    simp [List.mem_ofFn, Set.mem_range]
  have hflat' : Module.Flat R (A ⧸ Ideal.span (Set.range r)) := by
    rw [← hEqSet]
    exact hflat
  have hLib := Stacks.RingTheory.RelativeQuasiRegular.isRegular_localization_and_flat_quotients
    (R := R) (S := A) r hqr hflat' P hP
  have hMfp : ∀ j : ℕ, Module.FinitePresentation A (A ⧸ Ideal.ofList ((List.ofFn r).take j)) :=
    fun j => Module.FinitePresentation.quotient
      (Submodule.fg_span (List.finite_toSet ((List.ofFn r).take j)))
  -- Flatness of each prefix quotient at the prime `P`, moved from the local ring to the
  -- localization of the module.
  have hFlatAt : ∀ j : ℕ, Module.Flat R (LocalizedModule.AtPrime P
      (A ⧸ Ideal.ofList ((List.ofFn r).take j))) := by
    intro j
    have hflatP := hLib.2 j
    have hmap : (Ideal.ofList ((List.ofFn r).take j)).map
        (algebraMap A (Localization.AtPrime P))
          = Ideal.ofList ((List.ofFn fun i =>
            algebraMap A (Localization.AtPrime P) (r i)).take j) := by
      rw [Ideal.map_ofList, List.map_take, List.map_ofFn]
      rfl
    rw [← hmap] at hflatP
    have hflatQ : Module.Flat R (Localization.AtPrime P ⧸
        (Ideal.ofList ((List.ofFn r).take j)).map
          (algebraMap A (Localization.AtPrime P))) := hflatP
    obtain ⟨e⟩ := Stacks.SpreadingOut.localized_quotient_ring_equiv
      (S := A) (T := P.primeCompl) (I := Ideal.ofList ((List.ofFn r).take j))
    exact (Module.Flat.equiv_iff (e.restrictScalars R)).mpr hflatQ
  -- One common basic open on whose points every prefix quotient is flat over `R`.
  have hUo : IsOpen (⋂ j : Fin (c + 1),
      {q : PrimeSpectrum A | Module.Flat R (LocalizedModule.AtPrime q.asIdeal
        (A ⧸ Ideal.ofList ((List.ofFn r).take j.val)))}) :=
    isOpen_iInter_of_finite (fun j => by
      have : Module.FinitePresentation A
          (A ⧸ Ideal.ofList ((List.ofFn r).take j.val)) := hMfp j.val
      exact Stacks.Module.isOpen_setOf_flat_localizedModule_atPrime)
  have hPU : (⟨P, inferInstance⟩ : PrimeSpectrum A) ∈
      ⋂ j : Fin (c + 1),
        {q : PrimeSpectrum A | Module.Flat R (LocalizedModule.AtPrime q.asIdeal
          (A ⧸ Ideal.ofList ((List.ofFn r).take j.val)))} := by
    rw [Set.mem_iInter]
    intro j
    have hjc : j.val ≤ c := Nat.lt_succ_iff.mp j.isLt
    exact hFlatAt j.val
  rw [PrimeSpectrum.eq_biUnion_of_isOpen hUo] at hPU
  obtain ⟨s, hsU, hsPU⟩ := Set.mem_iUnion₂.mp hPU
  have hsP : s ∉ P := (PrimeSpectrum.mem_basicOpen s ⟨P, inferInstance⟩).mp hsPU
  let : Algebra R A := ρ.toAlgebra
  refine ⟨s, hsP, ?_, ?_⟩
  · have h1 : RingTheory.Sequence.IsWeaklyRegular (Localization.Away s)
        ((List.ofFn r).map (algebraMap A (Localization.Away s))) :=
      RingTheory.Sequence.IsWeaklyRegular.of_flat (R := A) (S := Localization.Away s) hreg
    rw [List.map_ofFn] at h1
    exact h1
  · intro j hjc
    have hflatp : ∀ q : Ideal A, ∀ _ : q.IsPrime, s ∉ q →
        Module.Flat R (LocalizedModule q.primeCompl
          (A ⧸ Ideal.ofList ((List.ofFn r).take j))) := by
      intro q hq hqs
      have hqB := (PrimeSpectrum.mem_basicOpen s ⟨q, hq⟩).mpr hqs
      have hj := hsU hqB
      rw [Set.mem_iInter] at hj
      exact hj ⟨j, Nat.lt_succ_of_le hjc⟩
    have hflatAway : Module.Flat R (LocalizedModule.Away s
        (A ⧸ Ideal.ofList ((List.ofFn r).take j))) :=
      Stacks.Module.flat_localizedModule_away_of_forall_flat_atPrime (g := s) hflatp
    obtain ⟨e⟩ := Stacks.SpreadingOut.localized_quotient_ring_equiv
      (S := A) (T := Submonoid.powers s) (I := Ideal.ofList ((List.ofFn r).take j))
    have hmap : (Ideal.ofList ((List.ofFn r).take j)).map
        (algebraMap A (Localization.Away s))
          = Ideal.ofList ((List.ofFn (algebraMap A (Localization.Away s) ∘ r)).take j) := by
      rw [Ideal.map_ofList, List.map_take, List.map_ofFn]
    have hflatQ : Module.Flat R (Localization.Away s ⧸ Ideal.ofList
        ((List.ofFn (algebraMap A (Localization.Away s) ∘ r)).take j)) := by
      rw [← hmap]
      have : IsScalarTower R A (Localization.Away s) := inferInstance
      have : IsScalarTower R A (A ⧸ Ideal.ofList ((List.ofFn r).take j)) := inferInstance
      exact Module.Flat.of_linearEquiv (e.symm.restrictScalars R)
    have heq : (Ideal.Quotient.mk (Ideal.ofList ((List.ofFn
        (algebraMap A (Localization.Away s) ∘ r)).take j))).comp
          ((algebraMap A (Localization.Away s)).comp ρ) =
        algebraMap R ((Localization.Away s) ⧸ Ideal.ofList
          ((List.ofFn (algebraMap A (Localization.Away s) ∘ r)).take j)) := rfl
    rw [heq]
    exact RingHom.flat_algebraMap_iff.mpr hflatQ

end HodgeAtoms
