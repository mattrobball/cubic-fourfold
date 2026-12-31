module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift

/-!
# Uniqueness of a factorization through a realization

A morphism factoring a given `a : Z ⟶ W` through a realization `f₂` (proper, an isomorphism
over `U`) is unique as soon as `a⁻¹(U)` is dense in `Z`: both factorizations agree there, and
the diagonal argument for the separated morphism `f₂` propagates the agreement to `Z`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A factorization through a realization `f₂` is unique when the inverse image of `U` under
the factored morphism is dense. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_eq_of_comp"]
theorem realizationUnique_eq_of_comp {W W₂ Z : Over 𝐒}
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [AlgebraicGeometry.IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    [AlgebraicGeometry.IsReduced Z.left]
    (U : W.left.Opens)
    (hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular)
    (Δ₂ : (ConeComplex.mk _ hK).Subdivision)
    (f₂ : W₂ ⟶ W) (hf₂ : RealizesSubdivision W W₂ U hK Δ₂ f₂)
    (a : Z ⟶ W) (hdense : Dense ((a.left ⁻¹ᵁ U : Z.left.Opens) : Set Z.left))
    (g g' : Z ⟶ W₂) (hg : g ≫ f₂ = a) (hg' : g' ≫ f₂ = a) : g = g' := by
  haveI : IsProper f₂.left := hf₂.isProper
  haveI : IsIso (f₂.left ∣_ U) := hf₂.isIso_restrict
  have hg_left : g.left ≫ f₂.left = a.left := by
    have h := congrArg Over.Hom.left hg
    simpa using h
  have hg'_left : g'.left ≫ f₂.left = a.left := by
    have h := congrArg Over.Hom.left hg'
    simpa using h
  -- Both factorizations restrict to the same morphism on the dense open `a⁻¹(U)`.
  have hstep : ∀ (h : Z.left ⟶ W₂.left), h ≫ f₂.left = a.left →
      (a.left ⁻¹ᵁ U).ι ≫ h =
        (a.left ∣_ U) ≫ inv (f₂.left ∣_ U) ≫ (f₂.left ⁻¹ᵁ U).ι := by
    intro h hh
    have hle : (a.left ⁻¹ᵁ U) ≤ (h ⁻¹ᵁ (f₂.left ⁻¹ᵁ U)) := by
      intro x hx
      have hmem : a.left.base x ∈ (U : Set W.left) := hx
      have hbase : f₂.left.base (h.base x) = a.left.base x := by
        have hc := congrFun (congrArg (fun φ => φ.base) hh) x
        simpa using hc
      show f₂.left.base (h.base x) ∈ (U : Set W.left)
      rw [hbase]
      exact hmem
    have hcomp : h.resLE (f₂.left ⁻¹ᵁ U) (a.left ⁻¹ᵁ U) hle ≫ (f₂.left ∣_ U) =
        a.left ∣_ U := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι,
        ← Category.assoc (h.resLE (f₂.left ⁻¹ᵁ U) (a.left ⁻¹ᵁ U) hle) ((f₂.left ⁻¹ᵁ U).ι)
          f₂.left,
        Scheme.Hom.resLE_comp_ι, Category.assoc, hh, morphismRestrict_ι]
    have hres : h.resLE (f₂.left ⁻¹ᵁ U) (a.left ⁻¹ᵁ U) hle =
        (a.left ∣_ U) ≫ inv (f₂.left ∣_ U) := by
      calc h.resLE (f₂.left ⁻¹ᵁ U) (a.left ⁻¹ᵁ U) hle
          = h.resLE (f₂.left ⁻¹ᵁ U) (a.left ⁻¹ᵁ U) hle ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = h.resLE (f₂.left ⁻¹ᵁ U) (a.left ⁻¹ᵁ U) hle ≫
              ((f₂.left ∣_ U) ≫ inv (f₂.left ∣_ U)) := by
            rw [IsIso.hom_inv_id]
        _ = (h.resLE (f₂.left ⁻¹ᵁ U) (a.left ⁻¹ᵁ U) hle ≫ (f₂.left ∣_ U)) ≫
              inv (f₂.left ∣_ U) :=
            Category.assoc _ _ _
        _ = (a.left ∣_ U) ≫ inv (f₂.left ∣_ U) := by rw [hcomp]
    rw [← Scheme.Hom.resLE_comp_ι h hle, hres]
    simp only [Category.assoc]
  have hdenseRange : DenseRange (a.left ⁻¹ᵁ U).ι.base := by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact hdense
  apply Over.OverMorphism.ext
  have hp : g.left ≫ f₂.left = g'.left ≫ f₂.left := by rw [hg_left, hg'_left]
  -- The diagonal argument: agreement on a dense open, closed diagonal.
  have hdiag : IsClosed (Set.range (pullback.diagonal f₂.left).base) :=
    (pullback.diagonal f₂.left).isClosedEmbedding.isClosed_range
  have hfac : (a.left ⁻¹ᵁ U).ι ≫ pullback.lift g.left g'.left hp =
      ((a.left ⁻¹ᵁ U).ι ≫ g.left) ≫ pullback.diagonal f₂.left := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · simp only [Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
      rw [hstep g.left hg_left, hstep g'.left hg'_left]
  have hcl : IsClosed ((pullback.lift g.left g'.left hp).base ⁻¹'
      Set.range (pullback.diagonal f₂.left).base) :=
    hdiag.preimage (pullback.lift g.left g'.left hp).base.hom.continuous
  have hdense' : Set.range (a.left ⁻¹ᵁ U).ι.base ⊆
      (pullback.lift g.left g'.left hp).base ⁻¹'
        Set.range (pullback.diagonal f₂.left).base := by
    rintro _ ⟨z, rfl⟩
    exact ⟨((a.left ⁻¹ᵁ U).ι ≫ g.left).base z, by simpa using (congrArg (fun m => m.base z) hfac).symm⟩
  have huniv : (pullback.lift g.left g'.left hp).base ⁻¹'
      Set.range (pullback.diagonal f₂.left).base = Set.univ := by
    refine Set.univ_subset_iff.mp ?_
    rw [← hdenseRange.closure_eq]
    exact hcl.closure_subset_iff.mpr hdense'
  have hsub : Set.range (pullback.lift g.left g'.left hp).base ⊆
      Set.range (pullback.diagonal f₂.left).base := Set.preimage_eq_univ_iff.mp huniv
  obtain ⟨l, hl⟩ : ∃ l : Z.left ⟶ W₂.left,
      l ≫ pullback.diagonal f₂.left = pullback.lift g.left g'.left hp :=
    ⟨IsClosedImmersion.lift (pullback.diagonal f₂.left) (pullback.lift g.left g'.left hp)
        (Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset (pullback.diagonal f₂.left) (pullback.lift g.left g'.left hp) hsub),
      IsClosedImmersion.lift_fac _ _ _⟩
  have key : ∀ π : pullback f₂.left f₂.left ⟶ W₂.left,
      pullback.diagonal f₂.left ≫ π = 𝟙 W₂.left →
        pullback.lift g.left g'.left hp ≫ π = l :=
    fun π hπ => by rw [← hl, Category.assoc, hπ, Category.comp_id]
  exact ((pullback.lift_fst g.left g'.left hp).symm.trans
    (key _ (pullback.diagonal_fst f₂.left))).trans
    ((pullback.lift_snd g.left g'.left hp).symm.trans
      (key _ (pullback.diagonal_snd f₂.left))).symm

end HodgeAtoms
