module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.boundary_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.support_function
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_dense_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import Other.AlgebraicGeometry.Smooth.RegularLocal

/-!
# Projectivity of the subdivision realized by a projective toroidal morphism

This is the converse of `projectiveRealization`: when a projective morphism `f : W₁ ⟶ W₂` between
complete nonsingular complex varieties realizes a subdivision `Δ` of `K(W₂, U₂)`, the subdivision
`Δ` is projective (KKMS Ch. II, Theorem 9*; AKMW §2.7).
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Let `f` realize `Δ` and be the blow-up of an ideal sheaf which is trivial on `U`. Then `Δ` is
projective: the support function is minus the order of the ideal sheaf along the boundary
components. -/
private theorem isProjective_of_isBlowUp {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    [TopologicalSpace.NoetherianSpace W.left]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    (I : W.left.IdealSheafData) (hIU : I.comap U.ι = ⊤) (hI : IsBlowUp I f.left) :
    Δ.IsProjective := by
  choose z hz using fun c : (ConeComplex.mk _ hK).Cell =>
    toroidalBoundaryComplex.carrier_nonempty (T := W.left) (U := (U : Set W.left)) c
  refine ConeComplex.Subdivision.isProjective_of_exists_exponent Δ
    (fun c u => sSup {k : ℕ | I.stalkIdeal (z c) ≤
      ⨆ (a : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray →₀ ℕ)
      (_ : k ≤ Finsupp.weight (Function.extend Subtype.val u 0) a), ∏ r ∈ a.support,
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ :
            TopologicalSpace.Closeds W.left)).stalkIdeal (z c) ^ a r}) ?_ ?_
  · intro c d h hdc u hu
    have hext : (Function.extend Subtype.val u 0 :
          (toroidalBoundaryComplex W.left (U : Set W.left)).Ray → ℕ) =
        Function.extend Subtype.val (u ∘ Set.inclusion h) 0 := by
      funext r
      by_cases hd : r ∈ (ConeComplex.mk _ hK).rays d
      · have h1 := Subtype.val_injective.extend_apply u 0 ⟨r, h hd⟩
        have h2 := Subtype.val_injective.extend_apply (u ∘ Set.inclusion h) 0 ⟨r, hd⟩
        exact h1.trans h2.symm
      · rw [Function.extend_apply' (u ∘ Set.inclusion h)
          (0 : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray → ℕ) r fun ⟨s, hs⟩ => hd (hs ▸ s.2)]
        by_cases hc : r ∈ (ConeComplex.mk _ hK).rays c
        · exact (Subtype.val_injective.extend_apply u 0 ⟨r, hc⟩).trans (hu ⟨r, hc⟩ hd)
        · exact Function.extend_apply' u
            (0 : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray → ℕ) r fun ⟨s, hs⟩ => hc (hs ▸ s.2)
    have hsupp (r) (hr : (Function.extend Subtype.val (u ∘ Set.inclusion h) 0 :
          (toroidalBoundaryComplex W.left (U : Set W.left)).Ray → ℕ) r ≠ 0) :
        r ∈ (ConeComplex.mk _ hK).rays d := by
      by_contra hd
      exact hr (Function.extend_apply' (u ∘ Set.inclusion h)
        (0 : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray → ℕ) r fun ⟨s, hs⟩ => hd (hs ▸ s.2))
    beta_reduce
    rw [hext]
    exact congrArg sSup (Set.ext fun k =>
      stalkIdeal_le_boundaryOrder_iff_of_faceLE hf I hdc (hz c) (hz d) _ hsupp k)
  · intro c _ Uf σ hσ
    exact exists_exponent_on_cone_boundaryOrder hf I hIU hI (hz c) Uf σ hσ

/-- If a proper birational morphism `f : W₁ ⟶ W₂` between complete nonsingular varieties over `ℂ`
realizes a subdivision `Δ` of `K(W₂, U₂)` and `f` is projective (in the sense of EGA II 5.5.2),
then `Δ` is a projective subdivision. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes"]
theorem projectiveSubdivision_of_realizes {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom]
    {U₂ : W₂.left.Opens}
    {hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : W₁ ⟶ W₂}
    (_hf : RealizesSubdivision W₂ W₁ U₂ hK Δ f)
    (_hproj : IsGrothendieckProjective f.left) :
    Δ.IsProjective := by
  have : IsLocallyNoetherian W₂.left := LocallyOfFiniteType.isLocallyNoetherian W₂.hom
  have : CompactSpace W₂.left := QuasiCompact.compactSpace_of_compactSpace W₂.hom
  have : IsNoetherian W₂.left := {}
  have : Smooth W₂.hom := _hf.nonsingular.2
  have hreg (x : W₂.left) : IsRegularLocalRing (W₂.left.presheaf.stalk x) :=
    Smooth.isRegularLocalRing_stalk_complex (f := W₂.hom) x
  have : Nonempty U₂.toScheme := by
    obtain ⟨y, hy⟩ := (realizationUnique_dense_preimage U₂ hK Δ f _hf).nonempty
    exact ⟨⟨f.left y, hy⟩⟩
  have : IsIso (f.left ∣_ U₂) := _hf.isIso_restrict
  have := _hproj
  obtain ⟨I, -, hIU, hI⟩ := exists_isBlowUp_of_isGrothendieckProjective hreg f.left U₂
  exact isProjective_of_isBlowUp _hf I hIU hI

end HodgeAtoms
