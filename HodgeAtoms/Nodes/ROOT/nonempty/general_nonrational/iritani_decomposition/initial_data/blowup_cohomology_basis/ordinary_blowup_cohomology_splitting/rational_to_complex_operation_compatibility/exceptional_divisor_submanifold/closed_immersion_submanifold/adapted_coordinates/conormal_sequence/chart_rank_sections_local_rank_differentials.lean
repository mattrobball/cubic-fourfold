module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.PureDimension
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

@[expose] public section

namespace HodgeAtoms

private lemma nonempty_basis_localizedModule_of_finiteLocallyFree
    {W : Scheme.{0}} {M : W.Modules} (hM : Scheme.Modules.isFiniteLocallyFree W M)
    {V : W.Opens} (hV : IsAffineOpen V) (p : PrimeSpectrum Γ(W, V))
    {d : ℕ} (hrank : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨M, hM⟩
      (hV.fromSpec p) = d) :
    Nonempty (Module.Basis (Fin d) (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl Γ(M, V))) := by
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf W := ⟨M, hM⟩
  have : M.IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.instIsQuasicoherentOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree E
  obtain ⟨hfin, hproj⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen M).mp hM V hV
  let R := Γ(W, V)
  let Rp := Localization.AtPrime p.asIdeal
  let Mp := LocalizedModule p.asIdeal.primeCompl Γ(M, V)
  have hbc : IsBaseChange Rp (LocalizedModule.mkLinearMap p.asIdeal.primeCompl Γ(M, V)) :=
    isLocalizedModule_iff_isBaseChange p.asIdeal.primeCompl Rp _ |>.mp inferInstance
  have : Module.Finite Rp Mp := Module.Finite.equiv hbc.equiv
  have : Module.Projective Rp Mp := Module.Projective.of_equiv hbc.equiv
  have : Module.Free Rp Mp := Module.free_of_flat_of_isLocalRing
  have hfinrank : Module.finrank Rp Mp = d := by
    have hp : (IsLocalRing.closedPoint Rp).comap (algebraMap R Rp) = p := by
      apply PrimeSpectrum.ext
      ext r
      change algebraMap R Rp r ∈ IsLocalRing.maximalIdeal Rp ↔ r ∈ p.asIdeal
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        IsLocalization.AtPrime.isUnit_to_map_iff Rp p.asIdeal]
      simp [Ideal.primeCompl]
    have h1 := Module.rankAtStalk_isBaseChange hbc (IsLocalRing.closedPoint Rp)
    have h2 : Module.rankAtStalk Mp (IsLocalRing.closedPoint Rp) = Module.finrank Rp Mp := by simp
    rw [h2, hp, E.rankAtStalk_sections hV p] at h1
    exact h1.trans hrank
  let b := Module.Free.chooseBasis Rp Mp
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex Rp Mp) = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hfinrank]
  exact ⟨b.reindex (Fintype.equivFinOfCardEq hcard)⟩

private lemma rank_relativeDifferentials_of_isPureDimensional
    (k : Type) [Field k] (X : Scheme.{0}) [X.Over (Spec (CommRingCat.of k))]
    [Smooth (X ↘ Spec (CommRingCat.of k))] (d : ℕ)
    (hX : TauCeti.IsPureDimensional d X) (x : X) :
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials k X).rank x = d := by
  have hx : x ∈ (X ↘ Spec (CommRingCat.of k)).smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  have h1 := TauCeti.AlgebraicGeometry.rank_relativeDifferentials_smoothLocus_of_isPureDimensional
    (k := k) (X := X) hX ⟨x, hx⟩
  have h2 := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_of_isOpenImmersion
    k (X ↘ Spec (CommRingCat.of k)).smoothLocus.ι ⟨x, hx⟩
  exact h2.symm.trans h1

/-- On an affine chart, the pulled-back differentials of a smooth scheme and the
differentials of a smooth source have bases of the ranks given by their pure dimensions. -/
@[blueprint "chart_rank_sections_local_rank_differentials"]
theorem chart_rank_sections_local_rank_differentials
    (k : Type) [Field k]
    (W Y : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of k))
    (pW : W ⟶ Spec (CommRingCat.of k))
    (i : W ⟶ Y)
    [Smooth pY] [Smooth pW] [IsAffineHom i]
    (n c : ℕ)
    (hY : TauCeti.IsPureDimensional (n + c) Y)
    (hW : TauCeti.IsPureDimensional n W)
    (j : Y.affineOpens) :
    ∀ (p : PrimeSpectrum Γ(W, i ⁻¹ᵁ (j : Y.Opens))),
      Nonempty (Module.Basis (Fin (n + c)) (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl
          Γ((Scheme.Modules.pullback i).obj
            (letI : Y.Over (Spec (CommRingCat.of k)) := ⟨pY⟩; Y.relativeDifferentials k),
            i ⁻¹ᵁ (j : Y.Opens)))) ∧
      Nonempty (Module.Basis (Fin n) (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl
          Γ((letI : W.Over (Spec (CommRingCat.of k)) := ⟨pW⟩; W.relativeDifferentials k),
            i ⁻¹ᵁ (j : Y.Opens)))) := by
  intro p
  let : Y.Over (Spec (CommRingCat.of k)) := ⟨pY⟩
  let : W.Over (Spec (CommRingCat.of k)) := ⟨pW⟩
  have : Smooth (Y ↘ Spec (CommRingCat.of k)) := ‹Smooth pY›
  have : Smooth (W ↘ Spec (CommRingCat.of k)) := ‹Smooth pW›
  have hV : IsAffineOpen (i ⁻¹ᵁ (j : Y.Opens)) := j.property.preimage i
  have hYflf : Scheme.Modules.isFiniteLocallyFree W
      ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials k)) := by
    have h0 := ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback i).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials k Y)).property
    rwa [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj] at h0
  have hWflf : Scheme.Modules.isFiniteLocallyFree W (W.relativeDifferentials k) :=
    TauCeti.AlgebraicGeometry.isFiniteLocallyFree_relativeDifferentials k W
  constructor
  · exact nonempty_basis_localizedModule_of_finiteLocallyFree hYflf hV p (by
      have hEq : (⟨(Scheme.Modules.pullback i).obj (Y.relativeDifferentials k), hYflf⟩ :
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf W) =
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback i).obj
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials k Y) := by
        ext1
        rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj,
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
      rw [hEq, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply]
      exact rank_relativeDifferentials_of_isPureDimensional k Y (n + c) hY _)
  · exact nonempty_basis_localizedModule_of_finiteLocallyFree hWflf hV p (by
      have hEq : (⟨W.relativeDifferentials k, hWflf⟩ :
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf W) =
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials k W := by
        ext1
        rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
      rw [hEq]
      exact rank_relativeDifferentials_of_isPureDimensional k W n hW _)

end HodgeAtoms
