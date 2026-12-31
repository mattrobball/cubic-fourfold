module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_finish
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_projection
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
open HodgeAtoms.BigJAssembly

/-- To identify the propagated fixed summand on a singular test stack it
suffices that the first operator kills the error on the left, equality on
degree zero homology, and equality of ranks. The projection stays
unchanged. -/
theorem bigJFixed_spectral_finish_fixed (hQ : IsDeligneMumford Q)
    {ι : Type*} (r : ι → D[Q] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hQ (r x))
    (detect : ∀ A : DifferentialStackModules Q, Vec[Q] A →
      (∀ x, r x (((singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧) = 0) → IsZero A)
    {A X Y : D[Q]} (ha : PerfectAmplitudeComplex Q hQ A)
    {a b : A ⟶ A} (h : a ≫ (b - a) = 0)
    (h₀ : (homologyFunctor _ 0).map a = (homologyFunctor _ 0).map b)
    (n : ℕ) (P : Retract X A) (T : Retract Y A)
    (hp : bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] a) P)
    (ht : bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] b) T)
    (hr : ∀ x, r x X = r x Y) :
    ∃ L : Retract X A, L.r = P.r ∧ L.r ≫ L.i = T.r ≫ T.i ∧
      bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] b) L := by
  have hproj := bigJFixed_spectral_projection h n P T hp ht
  have h₁ := bigJFixed_spectral_compare (homologyFunctor (DifferentialStackModules Q) 0)
    h₀.symm n T P ht hp
  obtain ⟨σ, hσ⟩ : ∃ σ : Y ⟶ X, σ = T.i ≫ P.r := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : X ⟶ Y, e = P.i ≫ T.r := ⟨_, rfl⟩
  have hσe : σ ≫ e = 𝟙 Y := by
    rw [hσ, he, Category.assoc, hproj, T.retract]
  rw [← hσ] at h₁
  have is : IsIso σ := bigJFixed_weight_detect hQ r laws detect
    (perfectAmplitudeComplex_of_retract T ha) (perfectAmplitudeComplex_of_retract P ha)
    σ e hσe h₁ (fun x => (hr x).symm)
  have heσ : e ≫ σ = 𝟙 X := by
    apply (cancel_epi σ).mp
    rw [reassoc_of% hσe, Category.comp_id]
  have hPr : P.r = T.r ≫ σ := by
    have h' : P.r ≫ e ≫ σ = T.r ≫ σ := by
      rw [he, Category.assoc, reassoc_of% hproj]
    rw [heσ, Category.comp_id] at h'
    exact h'
  have hret : (e ≫ T.i) ≫ P.r = 𝟙 X := by
    rw [Category.assoc, ← hσ, heσ]
  have hh : P.r ≫ e ≫ T.i = T.r ≫ T.i := by
    rw [he, Category.assoc, reassoc_of% hproj]
  obtain ⟨ti, tr, tu⟩ := (bigJFixed_spectral_retract_iff ..).mp ht
  refine ⟨⟨e ≫ T.i, P.r, hret⟩, rfl, hh, (bigJFixed_spectral_retract_iff ..).mpr ⟨?_, ?_, ?_⟩⟩
  · change (e ≫ T.i) ≫ _ = 0
    rw [Category.assoc, ti, comp_zero]
  · change _ ≫ P.r = 0
    rw [hPr, ← Category.assoc, tr, zero_comp]
  · change IsIso (_ + P.r ≫ e ≫ T.i)
    rw [hh]
    exact tu

/-- Compare the end of a moving path with the diagonal action on its
components, for the fixed weight. Only the projection of the diagonal
summand is prescribed. A rank balance and the degree zero comparison
determine its inclusion. -/
theorem bigJFixed_path_select_fixed (hQ : IsDeligneMumford Q)
    {ι : Type*} (r : ι → D[Q] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hQ (r x))
    (detect : ∀ A : DifferentialStackModules Q, Vec[Q] A →
      (∀ x, r x (((singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧) = 0) → IsZero A)
    {B D X Y : D[Q]} (hb : PerfectAmplitudeComplex Q hQ B) (hd : PerfectAmplitudeComplex Q hQ D)
    {a : B ⟶ B} {t y : D ⟶ D} {d : B ⟶ D} {L : List D[Q]}
    (path : BigJFixedMovingPath L d a t)
    (hl : ∀ A ∈ L, ∃ V : DifferentialStackModules Q, Vec[Q] V ∧
      Nonempty ((singleFunctor _ (-1)).obj V ≅ A))
    (h : y ≫ (t - y) = 0)
    (h₀ : (homologyFunctor _ 0).map y = (homologyFunctor _ 0).map t)
    (n : ℕ) (P : Retract X B) (T : Retract Y D)
    (hp : bigJFixed_spectral_retract ((fun v : B ⟶ B => v ≫ v)^[n] a) P)
    (ht : bigJFixed_spectral_retract ((fun v : D ⟶ D => v ≫ v)^[n] y) T)
    (hr : ∀ x, r x X = (L.map (r x)).sum + r x Y) :
    ∃ M : Retract Y D, M.r = T.r ∧
      bigJFixed_spectral_retract ((fun v : D ⟶ D => v ≫ v)^[L.length+n] t) M ∧
      TrianglePath L (P.i ≫ d ≫ M.r) := by
  obtain ⟨Z,N,hn,p⟩ := bigJFixed_path_completion path n P hp
  have ht' := bigJFixed_spectral_iterate ht L.length
  rw [← Function.iterate_add_apply] at ht'
  have same (x : ι) : r x Y = r x Z := by
    have eq := bigJFixed_path_rank hQ (r x) (laws x) p hl
      (perfectAmplitudeComplex_of_retract P hb) (perfectAmplitudeComplex_of_retract N hd)
    exact add_left_cancel ((hr x).symm.trans eq)
  obtain ⟨M,hi,_,hm⟩ := bigJFixed_spectral_finish_fixed hQ r laws detect hd h h₀ (L.length+n)
    T N ht' hn same
  refine ⟨M,hi,hm,?_⟩
  have hp' := bigJFixed_spectral_iterate hp L.length
  rw [← Function.iterate_add_apply] at hp'
  obtain ⟨pi,pr,pu⟩ := (bigJFixed_spectral_retract_iff ..).mp hp'
  obtain ⟨mi,mr,mu⟩ := (bigJFixed_spectral_retract_iff ..).mp hm
  exact bigJFixed_path_restrict (bigJFixed_path_power path (L.length+n)) P M pi pr pu mi mr mu

end HodgeAtoms.Stack
