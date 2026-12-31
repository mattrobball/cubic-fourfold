module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_finish
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_completion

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
open HodgeAtoms.BigJAssembly

/-- Compare the end of a moving path with the diagonal action on its
components. Only the inclusion of the diagonal summand is prescribed.
A rank balance and the degree zero comparison determine its image. -/
theorem bigJFixed_path_select (hQ : IsDeligneMumford Q)
    {ι : Type*} (r : ι → D[Q] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hQ (r x))
    (detect : ∀ A : DifferentialStackModules Q, Vec[Q] A →
      (∀ x, r x (((singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧) = 0) → IsZero A)
    {B D X Y : D[Q]} (hb : PerfectAmplitudeComplex Q hQ B) (hd : PerfectAmplitudeComplex Q hQ D)
    {a : B ⟶ B} {t y c : D ⟶ D} {d : B ⟶ D} {L : List D[Q]}
    (path : BigJFixedMovingPath L d a t)
    (hl : ∀ A ∈ L, ∃ V : DifferentialStackModules Q, Vec[Q] V ∧
      Nonempty ((singleFunctor _ (-1)).obj V ≅ A))
    (h : y ≫ (t - y) = (t - y) ≫ c) [IsIso c]
    (h₀ : (homologyFunctor _ 0).map y = (homologyFunctor _ 0).map t)
    (n : ℕ) (P : Retract X B) (T : Retract Y D)
    (hp : bigJFixed_spectral_retract ((fun v : B ⟶ B => v ≫ v)^[n] a) P)
    (ht : bigJFixed_spectral_retract ((fun v : D ⟶ D => v ≫ v)^[n] y) T)
    (hr : ∀ x, r x X = (L.map (r x)).sum + r x Y) :
    ∃ M : Retract Y D, M.i = T.i ∧
      bigJFixed_spectral_retract ((fun v : D ⟶ D => v ≫ v)^[L.length+n] t) M ∧
      TrianglePath L (P.i ≫ d ≫ M.r) := by
  obtain ⟨Z,N,hn,p⟩ := bigJFixed_path_completion path n P hp
  have ht' := bigJFixed_spectral_iterate ht L.length
  rw [← Function.iterate_add_apply] at ht'
  have same (x : ι) : r x Y = r x Z := by
    have eq := bigJFixed_path_rank hQ (r x) (laws x) p hl
      (perfectAmplitudeComplex_of_retract P hb) (perfectAmplitudeComplex_of_retract N hd)
    exact add_left_cancel ((hr x).symm.trans eq)
  obtain ⟨M,hi,_,hm⟩ := bigJFixed_spectral_finish hQ r laws detect hd h h₀ (L.length+n) T N ht' hn same
  refine ⟨M,hi,hm,?_⟩
  have hp' := bigJFixed_spectral_iterate hp L.length
  rw [← Function.iterate_add_apply] at hp'
  obtain ⟨pi,pr,pu⟩ := (bigJFixed_spectral_retract_iff ..).mp hp'
  obtain ⟨mi,mr,mu⟩ := (bigJFixed_spectral_retract_iff ..).mp hm
  exact bigJFixed_path_restrict (bigJFixed_path_power path (L.length+n)) P M pi pr pu mi mr mu

end HodgeAtoms.Stack
