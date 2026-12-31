module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import StacksFrontier.RingTheory.RegularLocalRing.RegularSequenceQuotient
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.RegularOpenIndependence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-- At a point of a closed subscheme that is locally cut out by a regular sequence of length `c` in a locally
noetherian scheme, the local ring of the subscheme has dimension `c` less than the local ring of the scheme. -/
theorem ringKrullDim_stalk_add_of_isLocallyRegular {X Z : Scheme.{0}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] [IsLocallyNoetherian X] {c : ℕ} (hc : i.ker.IsLocallyRegular c) (z : Z) :
    ringKrullDim (Z.presheaf.stalk z) + c = ringKrullDim (X.presheaf.stalk (i z)) := by
  have hz : i z ∈ i.ker.support := by
    have h := Scheme.Hom.support_ker i
    have h' : i z ∈ closure (Set.range i) := subset_closure ⟨z, rfl⟩
    rw [← h] at h'
    exact h'
  obtain ⟨U, hU, rs, hlen, hreg, hI⟩ := Scheme.IdealSheafData.isLocallyRegular_iff.1 hc _ hz
  let φ := (X.presheaf.germ U.val (i z) hU).hom
  have hflat : φ.Flat := by
    let := X.presheaf.algebra_section_stalk (⟨i z, hU⟩ : U.val)
    have := U.property.isLocalization_stalk ⟨i z, hU⟩
    have h : Module.Flat Γ(X, U.val) (X.presheaf.stalk (i z)) :=
      IsLocalization.flat _ (U.property.primeIdealOf ⟨i z, hU⟩).asIdeal.primeCompl
    exact h
  have hker : RingHom.ker (i.stalkMap z).hom = Ideal.ofList (rs.map φ) := by
    rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion, i.ker.stalkIdeal_eq_map U (i z) hU, hI, Ideal.map_ofList]
  have hmem : ∀ f ∈ rs.map φ, f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (i z)) := by
    intro f hf
    have h1 : f ∈ RingHom.ker (i.stalkMap z).hom := by
      rw [hker]; exact Ideal.subset_span hf
    refine IsLocalRing.le_maximalIdeal ?_ h1
    exact RingHom.ker_ne_top _
  have h := Stacks.ringKrullDim_quotient_ofList_add_length_eq hmem
    (Stacks.AlgebraicGeometry.isWeaklyRegular_map_of_flat φ hflat hreg.toIsWeaklyRegular)
  rw [List.length_map, hlen, ← hker,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (i.stalkMap_surjective z))] at h
  exact h

/-- A smooth closed subscheme, locally cut out by a regular sequence of length `c` in a scheme that is smooth of
relative dimension `m` over a field, is smooth of relative dimension `m - c`. If it is not empty then `c ≤ m`. -/
theorem smoothOfRelativeDimension_sub_of_isLocallyRegular {k : Type} [Field k] {X Z : Scheme.{0}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] {c m : ℕ} (hc : i.ker.IsLocallyRegular c)
    (f : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension m f] [Smooth (i ≫ f)] :
    SmoothOfRelativeDimension (m - c) (i ≫ f) ∧ (Nonempty Z → c ≤ m) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth m f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have key : ∀ z : Z, IsClosed {z} → ringKrullDim (Z.presheaf.stalk z) = (m - c : ℕ) ∧ c ≤ m := by
    intro z hz
    have h1 := ringKrullDim_stalk_add_of_isLocallyRegular i hc z
    have hcl : IsClosed {i z} := by
      have h := (IsClosedImmersion.isClosedEmbedding i).isClosedMap _ hz
      rwa [Set.image_singleton] at h
    rw [((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f m).1 inferInstance).2 _ hcl] at h1
    have h0 : 0 ≤ ringKrullDim (Z.presheaf.stalk z) := ringKrullDim_nonneg_of_nontrivial
    generalize ringKrullDim (Z.presheaf.stalk z) = D at h1 h0 ⊢
    induction D using WithBot.recBotCoe with
    | bot => simp at h0
    | coe D =>
      induction D using ENat.recTopCoe with
      | top =>
        have h2 : (⊤ : ℕ∞) + c = m := by exact_mod_cast h1
        simp at h2
      | coe D =>
        have h2 : D + c = m := by exact_mod_cast h1
        exact ⟨by rw [← h2, Nat.add_sub_cancel]; rfl, by omega⟩
  refine ⟨(smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ _).2 ⟨inferInstance, fun z hz => (key z hz).1⟩, ?_⟩
  rintro ⟨z₀⟩
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace (i ≫ f)
  have hne : (closedPoints Z).Nonempty := by
    rw [← closure_nonempty_iff, closure_closedPoints]
    exact ⟨z₀, trivial⟩
  obtain ⟨z, hz⟩ := hne
  exact (key z hz).2

end HodgeAtoms
