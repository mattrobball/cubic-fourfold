module

public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates

/-!
# Dimension of the local rings of a cubic hypersurface at closed points
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- If `ι : Spec A → X` is an open immersion and `ι w` is a closed point of `X`, then `w` is a
maximal ideal of `A` and the local ring of `X` at `ι w` has Krull dimension the height of `w`. -/
theorem ringKrullDim_stalk_of_isOpenImmersion {A : CommRingCat.{0}} {X : Scheme.{0}}
    (ι : Spec A ⟶ X) [IsOpenImmersion ι] (w : PrimeSpectrum A)
    (hw : IsClosed ({ι (show Spec A from w)} : Set X)) :
    w.asIdeal.IsMaximal ∧
      ringKrullDim (X.presheaf.stalk (ι (show Spec A from w))) = w.asIdeal.height := by
  have hinj : Function.Injective ι := ι.isOpenEmbedding.injective
  have hclosed : IsClosed ({w} : Set (PrimeSpectrum A)) := by
    have hpre := hw.preimage ι.continuous
    have heq : (ι ⁻¹' {ι (show Spec A from w)} : Set (Spec A)) = {show Spec A from w} := by
      ext y
      exact hinj.eq_iff
    rw [heq] at hpre
    exact hpre
  have hmax : w.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal w).1 hclosed
  refine ⟨hmax, ?_⟩
  let e : Localization.AtPrime w.asIdeal ≃+*
      ((Spec A).presheaf.stalk (show Spec A from w)) := (StructureSheaf.stalkIso A w).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv (asIso (ι.stalkMap (show Spec A from w))).commRingCatIsoToRingEquiv,
    ← ringKrullDim_eq_of_ringEquiv e]
  exact IsLocalization.AtPrime.ringKrullDim_eq_height w.asIdeal _

/-- In a polynomial ring in `n` variables over a field, modulo a nonzero `f`, every maximal
ideal `m` satisfies `height m + 1 = n`. -/
theorem height_add_one_of_isMaximal_quotient_span {k : Type*} [Field k] {n : ℕ}
    {f : MvPolynomial (Fin n) k} (hf : f ≠ 0)
    (m : Ideal (MvPolynomial (Fin n) k ⧸ Ideal.span {f})) [m.IsMaximal] :
    m.height + 1 = n := by
  have hsurj := Ideal.Quotient.mk_surjective (I := Ideal.span {f})
  let M := m.comap (Ideal.Quotient.mk (Ideal.span {f}))
  have : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ hsurj
  have hfM : f ∈ M := by
    change Ideal.Quotient.mk _ f ∈ m
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
    exact m.zero_mem
  have hmap : M.map (Ideal.Quotient.mk (Ideal.span {f})) = m :=
    Ideal.map_comap_of_surjective _ hsurj m
  have h := Ideal.height_map_quotientMk_span_singleton_add_one
    (mem_nonZeroDivisors_of_ne_zero hf) M hfM
  rw [hmap, MvPolynomial.height_eq_natCard_of_isMaximal M, Nat.card_fin] at h
  exact h

/-- Let `k` be a field, `F` a nonzero homogeneous polynomial in `n + 2` variables over `k` and
`I` the homogeneous ideal `(F)`. The local ring of `Proj(k[x_0, ..., x_{n+1}] / I)` at a closed
point has Krull dimension `n`. -/
theorem hypersurface_ringKrullDim_stalk_closedPoint {k : Type} [Field k] {n : ℕ}
    {F : MvPolynomial (Fin (n + 2)) k} (hF : F ≠ 0) {d : ℕ} (hd : F.IsHomogeneous d)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) k))
    (hI : I.toIdeal = Ideal.span {F}) (z : Proj I.quotientGrading)
    (hz : IsClosed ({z} : Set (Proj I.quotientGrading))) :
    ringKrullDim ((Proj I.quotientGrading).presheaf.stalk z) = (n : ℕ) := by
  obtain ⟨j, hj⟩ : ∃ j, z ∈ Proj.basicOpen I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j)) := by
    have hmem : z ∈ (⨆ j, Proj.basicOpen I.quotientGrading
        (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j))) := by
      rw [I.iSup_basicOpen_eq_top]
      trivial
    simpa [Opens.mem_iSup] using hmem
  let ι := Proj.awayι I.quotientGrading _ (I.mk_X_mem_quotientGrading j) one_pos
  have hz' : z ∈ ι.opensRange := by
    rw [Proj.opensRange_awayι]
    exact hj
  obtain ⟨w, rfl⟩ := hz'
  obtain ⟨hmax, hdim⟩ := ringKrullDim_stalk_of_isOpenImmersion ι w hz
  have hJ : I.toIdeal.map (TauCeti.dehomogenize j) =
      Ideal.span {TauCeti.dehomogenize j F} := by
    rw [hI, Ideal.map_span, Set.image_singleton]
  let e := (I.awayEquivDehomogenize j).trans (Ideal.quotientEquivAlgOfEq k hJ)
  let m := w.asIdeal.comap e.symm.toRingEquiv
  have hmmax : m.IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
  have hm : m.height = w.asIdeal.height := RingEquiv.height_comap _ _
  have h := height_add_one_of_isMaximal_quotient_span
    (TauCeti.dehomogenize_ne_zero_of_isHomogeneous j hd hF) m
  rw [hm] at h
  have hw : w.asIdeal.height = n :=
    ENat.add_left_injective_of_ne_top (n := 1) ENat.one_ne_top (by
      show w.asIdeal.height + 1 = (n : ℕ∞) + 1
      push_cast at h
      exact h)
  refine hdim.trans ?_
  rw [hw]
  rfl

/-- The local ring of a cubic hypersurface `Proj(R/(F))` at a closed point has dimension `4`. -/
theorem cubicHypersurface_ringKrullDim_stalk_closedPoint
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (z : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left)
    (hz : IsClosed ({z} : Set («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left)) :
    ringKrullDim
      ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.presheaf.stalk z) =
        (4 : ℕ) := by
  have hIh : (Ideal.span {F}).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) := by
    apply Ideal.homogeneous_span _ {F}
    intro x hx
    rcases hx with rfl
    exact ⟨3, hhom⟩
  let I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    ⟨Ideal.span {F}, hIh⟩
  exact hypersurface_ringKrullDim_stalk_closedPoint (n := 4) hF (d := 3)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hhom) I rfl z hz

end HodgeAtoms
