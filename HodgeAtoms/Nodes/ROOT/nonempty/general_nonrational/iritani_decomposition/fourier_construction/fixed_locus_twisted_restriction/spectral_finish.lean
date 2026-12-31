module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_detect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_compare

import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

variable {Q : StackInGroupoids.{0}}
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- To identify the propagated weight summand on a singular test stack
it suffices to know the one-sided error identity, equality on degree
zero homology, and equality of ranks. The inclusion stays unchanged. -/
theorem bigJFixed_spectral_finish (hQ : IsDeligneMumford Q)
    {ι : Type*} (r : ι → D[Q] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hQ (r x))
    (detect : ∀ A : DifferentialStackModules Q, Vec[Q] A →
      (∀ x, r x (((singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧) = 0) → IsZero A)
    {A X Y : D[Q]} (ha : PerfectAmplitudeComplex Q hQ A)
    {a b c : A ⟶ A} (h : a ≫ (b - a) = (b - a) ≫ c) [IsIso c]
    (h₀ : (homologyFunctor _ 0).map a = (homologyFunctor _ 0).map b)
    (n : ℕ) (P : Retract X A) (T : Retract Y A)
    (hp : bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] a) P)
    (ht : bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] b) T)
    (hr : ∀ x, r x X = r x Y) :
    ∃ L : Retract X A, L.i = P.i ∧ L.r ≫ L.i = T.r ≫ T.i ∧
      bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] b) L := by
  have he := bigJFixed_spectral_inclusion h n P T hp ht
  have h₁ := bigJFixed_spectral_compare _ h₀ n P T hp ht
  let e := P.i ≫ T.r
  have hv : e ≫ T.i = P.i := by rw [show e = P.i ≫ T.r from rfl,Category.assoc,he]
  have is : IsIso e := bigJFixed_weight_detect hQ r laws detect
    (perfectAmplitudeComplex_of_retract P ha) (perfectAmplitudeComplex_of_retract T ha)
    e (T.i ≫ P.r) (by rw [← Category.assoc,hv,P.retract]) h₁ hr
  let L : Retract X A := ⟨P.i,T.r ≫ inv e,by rw [← Category.assoc]; exact IsIso.hom_inv_id e⟩
  have hi : inv e ≫ P.i = T.i := by rw [← hv,IsIso.inv_hom_id_assoc]
  have hh : L.r ≫ L.i = T.r ≫ T.i := by
    change (T.r ≫ inv e) ≫ P.i = _
    rw [Category.assoc,hi]
  obtain ⟨ti,tr,tu⟩ := (bigJFixed_spectral_retract_iff ..).mp ht
  refine ⟨L,rfl,hh,(bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,?_⟩⟩
  · rw [show L.i = e ≫ T.i from hv.symm,Category.assoc,ti,comp_zero]
  · rw [show L.r = T.r ≫ inv e from rfl,← Category.assoc,tr,zero_comp]
  · rw [hh]
    exact tu

end HodgeAtoms.Stack
