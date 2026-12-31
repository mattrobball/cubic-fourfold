module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_select
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_select_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_comb
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_chain_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_error

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

variable {Q : StackInGroupoids.{0}}
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
open HodgeAtoms.BigJAssembly

/-- The second map of a distinguished triangle is an epimorphism on the
cohomology of degree zero when the first object has no cohomology above
degree zero. -/
theorem bigJFixed_comb_h0_epi {A G P : D[Q]} {f : A ⟶ G} {τ : G ⟶ P} {m : P ⟶ A⟦(1 : ℤ)⟧}
    (tri : Triangle.mk f τ m ∈ distTriang D[Q]) (hA : A.IsLE 0) :
    Epi ((homologyFunctor (DifferentialStackModules Q) 0).map τ) := by
  have := hA
  have : (A⟦(1 : ℤ)⟧).IsLE (-1) :=
    (DerivedCategory.TStructure.t (C := DifferentialStackModules Q)).isLE_shift _ 0 1 (-1)
  have hz : IsZero ((homologyFunctor (DifferentialStackModules Q) 0).obj (A⟦(1 : ℤ)⟧)) :=
    DerivedCategory.isZero_of_isLE _ (-1) 0 (by decide)
  have ex := (homologyFunctor (DifferentialStackModules Q) 0).map_distinguished_exact _
    (rot_of_distTriang _ tri)
  exact ex.epi_f (hz.eq_of_tgt _ _)

/-- The operator at the end of a comb differs from the diagonal operator
by an error fixed by the diagonal operator on the left and invisible on
the cohomology of degree zero. -/
theorem bigJFixed_comb_error (good : D[Q] → Prop) (s : ∀ X : D[Q], X ⟶ X)
    (hs : ∀ {X Y : D[Q]} (f : X ⟶ Y), s X ≫ f = f ≫ s Y) (h0 : good 0)
    {n : ℕ} (Pi Gi Ai : Fin n → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i) (li : ∀ i, Gi i ⟶ Gi i)
    (f : ∀ i, Ai i ⟶ Gi i) (m : ∀ i, Pi i ⟶ (Ai i)⟦(1 : ℤ)⟧)
    (tri : ∀ i, Triangle.mk (f i) (τ i) (m i) ∈ distTriang D[Q])
    {G B : D[Q]} {tB : G ⟶ B} {l : G ⟶ G} {L : List D[Q]} {d : B ⟶ ⨁ Pi}
    (h : BigJFixedDomainChain good s tB l L d
      (BigJFixedCombTracked (fun k => τ k ≫ biproduct.ι Pi k) li))
    (u : B ⟶ B) (hu : tB ≫ u = l ≫ tB)
    (vi : ∀ i, Pi i ⟶ Pi i) (hvi : ∀ i, τ i ≫ vi i = li i ≫ τ i)
    (hvm : ∀ i, vi i ≫ m i = m i)
    (hH : ∀ i, Epi ((homologyFunctor (DifferentialStackModules Q) 0).map (τ i))) :
    ∃ t : ⨁ Pi ⟶ ⨁ Pi, BigJFixedMovingPath L d (u - s B) (t - s (⨁ Pi)) ∧
      biproduct.map vi ≫ (t - biproduct.map vi) = t - biproduct.map vi ∧
      (homologyFunctor (DifferentialStackModules Q) 0).map (biproduct.map vi) =
        (homologyFunctor (DifferentialStackModules Q) 0).map t := by
  obtain ⟨t, path, htr⟩ := bigJFixed_domainChain_end hs h0 h u hu
  have hz : ∀ i, τ i ≫ biproduct.ι Pi i ≫ (t - biproduct.map vi) = 0 := fun i => by
    have h₁ := htr _ _ _
      (BigJFixedCombTracked.mk (τ := fun k => τ k ≫ biproduct.ι Pi k) (li := li) i)
    rw [Preadditive.comp_sub, Preadditive.comp_sub, biproduct.ι_map, reassoc_of% (hvi i),
      sub_eq_zero]
    simpa only [Category.assoc] using h₁
  refine ⟨t, path, ?_, ?_⟩
  · apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_map_assoc]
    exact bigJFixed_boundary_fixed (tri i) (hvm i) _ (hz i)
  · have key : ∀ i, (homologyFunctor (DifferentialStackModules Q) 0).map
        (biproduct.ι Pi i ≫ (t - biproduct.map vi)) = 0 := fun i => by
      have := hH i
      rw [← cancel_epi ((homologyFunctor (DifferentialStackModules Q) 0).map (τ i)),
        ← Functor.map_comp, hz i, Functor.map_zero, comp_zero]
    have e : t - biproduct.map vi =
        ∑ i, (biproduct.π Pi i ≫ biproduct.ι Pi i) ≫ (t - biproduct.map vi) := by
      rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp]
    have hty : (homologyFunctor (DifferentialStackModules Q) 0).map (t - biproduct.map vi) = 0 := by
      rw [e, Functor.map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Category.assoc, Functor.map_comp, key i, comp_zero]
    rw [Functor.map_sub, sub_eq_zero] at hty
    exact hty.symm

/-- Compare the end of a comb with the diagonal action on its summands on
a test stack where the transitivity arrows need not be epimorphisms. A
rank balance determines the summand of the induced operator. -/
theorem bigJFixed_comb_select (hQ : IsDeligneMumford Q)
    (good : D[Q] → Prop) (s : ∀ X : D[Q], X ⟶ X)
    (hs : ∀ {X Y : D[Q]} (f : X ⟶ Y), s X ≫ f = f ≫ s Y) (h0 : good 0)
    {ι : Type*} (r : ι → D[Q] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hQ (r x))
    (detect : ∀ A : DifferentialStackModules Q, Vec[Q] A →
      (∀ x, r x (((singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧) = 0) → IsZero A)
    {n : ℕ} (Pi Gi Ai : Fin n → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i) (li : ∀ i, Gi i ⟶ Gi i)
    (f : ∀ i, Ai i ⟶ Gi i) (m : ∀ i, Pi i ⟶ (Ai i)⟦(1 : ℤ)⟧)
    (tri : ∀ i, Triangle.mk (f i) (τ i) (m i) ∈ distTriang D[Q])
    {G B : D[Q]} {tB : G ⟶ B} {l : G ⟶ G} {L : List D[Q]} {d : B ⟶ ⨁ Pi}
    (h : BigJFixedDomainChain good s tB l L d
      (BigJFixedCombTracked (fun k => τ k ≫ biproduct.ι Pi k) li))
    (u : B ⟶ B) (hu : tB ≫ u = l ≫ tB)
    (vi : ∀ i, Pi i ⟶ Pi i) (hvi : ∀ i, τ i ≫ vi i = li i ≫ τ i)
    (hvm : ∀ i, vi i ≫ m i = m i)
    (hH : ∀ i, Epi ((homologyFunctor (DifferentialStackModules Q) 0).map (τ i)))
    [IsIso (𝟙 (⨁ Pi) - s (⨁ Pi))]
    (hB : PerfectAmplitudeComplex Q hQ B) (hY : PerfectAmplitudeComplex Q hQ (⨁ Pi))
    (hl : ∀ A ∈ L, ∃ M : DifferentialStackModules Q, Vec[Q] M ∧
      Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    (k : ℕ) {X Y : D[Q]} (P : Retract X B) (T : Retract Y (⨁ Pi))
    (hp : bigJFixed_spectral_retract ((fun v : B ⟶ B => v ≫ v)^[k] (u - s B)) P)
    (ht : bigJFixed_spectral_retract
      ((fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[k] (biproduct.map vi - s (⨁ Pi))) T)
    (hr : ∀ x, r x X = (L.map (r x)).sum + r x Y) :
    ∃ (t : ⨁ Pi ⟶ ⨁ Pi) (M : Retract Y (⨁ Pi)), M.i = T.i ∧
      bigJFixed_spectral_retract
        ((fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[L.length + k] (t - s (⨁ Pi))) M ∧
      u ≫ d = d ≫ t ∧ TrianglePath L (P.i ≫ d ≫ M.r) := by
  obtain ⟨t, path, hy, hh⟩ := bigJFixed_comb_error good s hs h0 Pi Gi Ai τ li f m tri h u hu
    vi hvi hvm hH
  have he : (biproduct.map vi - s (⨁ Pi)) ≫ ((t - s (⨁ Pi)) - (biproduct.map vi - s (⨁ Pi))) =
      ((t - s (⨁ Pi)) - (biproduct.map vi - s (⨁ Pi))) ≫ (𝟙 (⨁ Pi) - s (⨁ Pi)) := by
    rw [sub_sub_sub_cancel_right, Preadditive.sub_comp, hy, hs (t - biproduct.map vi),
      Preadditive.comp_sub, Category.comp_id]
  have h₀ : (homologyFunctor (DifferentialStackModules Q) 0).map (biproduct.map vi - s (⨁ Pi)) =
      (homologyFunctor (DifferentialStackModules Q) 0).map (t - s (⨁ Pi)) := by
    rw [Functor.map_sub, Functor.map_sub, hh]
  obtain ⟨M, hi, hm, tp⟩ := bigJFixed_path_select hQ r laws detect hB hY path hl he h₀ k P T
    hp ht hr
  exact ⟨t, M, hi, hm, bigJFixed_path_scalar_comm s hs path, tp⟩

/-- Compare the end of a comb with the diagonal action on its summands for
the fixed weight, where the scalar is the identity. The projection of the
diagonal summand is kept. -/
theorem bigJFixed_comb_select_fixed (hQ : IsDeligneMumford Q)
    (good : D[Q] → Prop) (s : ∀ X : D[Q], X ⟶ X)
    (hs : ∀ {X Y : D[Q]} (f : X ⟶ Y), s X ≫ f = f ≫ s Y) (h0 : good 0)
    (hone : ∀ X : D[Q], s X = 𝟙 X)
    {ι : Type*} (r : ι → D[Q] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hQ (r x))
    (detect : ∀ A : DifferentialStackModules Q, Vec[Q] A →
      (∀ x, r x (((singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧) = 0) → IsZero A)
    {n : ℕ} (Pi Gi Ai : Fin n → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i) (li : ∀ i, Gi i ⟶ Gi i)
    (f : ∀ i, Ai i ⟶ Gi i) (m : ∀ i, Pi i ⟶ (Ai i)⟦(1 : ℤ)⟧)
    (tri : ∀ i, Triangle.mk (f i) (τ i) (m i) ∈ distTriang D[Q])
    {G B : D[Q]} {tB : G ⟶ B} {l : G ⟶ G} {L : List D[Q]} {d : B ⟶ ⨁ Pi}
    (h : BigJFixedDomainChain good s tB l L d
      (BigJFixedCombTracked (fun k => τ k ≫ biproduct.ι Pi k) li))
    (u : B ⟶ B) (hu : tB ≫ u = l ≫ tB)
    (vi : ∀ i, Pi i ⟶ Pi i) (hvi : ∀ i, τ i ≫ vi i = li i ≫ τ i)
    (hvm : ∀ i, vi i ≫ m i = m i)
    (hH : ∀ i, Epi ((homologyFunctor (DifferentialStackModules Q) 0).map (τ i)))
    (hB : PerfectAmplitudeComplex Q hQ B) (hY : PerfectAmplitudeComplex Q hQ (⨁ Pi))
    (hl : ∀ A ∈ L, ∃ M : DifferentialStackModules Q, Vec[Q] M ∧
      Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    (k : ℕ) {X Y : D[Q]} (P : Retract X B) (T : Retract Y (⨁ Pi))
    (hp : bigJFixed_spectral_retract ((fun v : B ⟶ B => v ≫ v)^[k] (u - s B)) P)
    (ht : bigJFixed_spectral_retract
      ((fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[k] (biproduct.map vi - s (⨁ Pi))) T)
    (hr : ∀ x, r x X = (L.map (r x)).sum + r x Y) :
    ∃ (t : ⨁ Pi ⟶ ⨁ Pi) (M : Retract Y (⨁ Pi)), M.r = T.r ∧
      bigJFixed_spectral_retract
        ((fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[L.length + k] (t - s (⨁ Pi))) M ∧
      u ≫ d = d ≫ t ∧ TrianglePath L (P.i ≫ d ≫ M.r) := by
  obtain ⟨t, path, hy, hh⟩ := bigJFixed_comb_error good s hs h0 Pi Gi Ai τ li f m tri h u hu
    vi hvi hvm hH
  have he : (biproduct.map vi - s (⨁ Pi)) ≫
      ((t - s (⨁ Pi)) - (biproduct.map vi - s (⨁ Pi))) = 0 := by
    rw [sub_sub_sub_cancel_right, Preadditive.sub_comp, hy, hone, Category.id_comp, sub_self]
  have h₀ : (homologyFunctor (DifferentialStackModules Q) 0).map (biproduct.map vi - s (⨁ Pi)) =
      (homologyFunctor (DifferentialStackModules Q) 0).map (t - s (⨁ Pi)) := by
    rw [Functor.map_sub, Functor.map_sub, hh]
  obtain ⟨M, hi, hm, tp⟩ := bigJFixed_path_select_fixed hQ r laws detect hB hY path hl he h₀ k
    P T hp ht hr
  exact ⟨t, M, hi, hm, bigJFixed_path_scalar_comm s hs path, tp⟩

end HodgeAtoms.Stack
