module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistedInverseImageStructureSheafQcqs
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.RelativeTorIndependentBaseChange
public import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.QcqsCompactGeneration

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks
open Stacks.AlgebraicGeometry (projectiveSpaceOver projectiveSpaceOverMap)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- If the derived pullback of `K` to projective space over every affine open of `T`
is zero, then `K` is zero: invertibility is local, the projective spaces over the
affine opens of `T` cover projective space over `T`, and over each of them the
homology of `K` restricts to the homology of a zero object. -/
theorem projectionCoverZero (T : Scheme.{u}) (n : ℕ)
    (K : DerivedCategory (projectiveSpaceOver n T).Modules)
    (h : ∀ (V : Scheme.{u}) [IsAffine V] (g : V ⟶ T) [IsOpenImmersion g],
      IsZero ((derivedPullback (projectiveSpaceOverMap n g).toLRSHom.toShHom).obj K)) : IsZero K := by
  have hcov : ∀ x : projectiveSpaceOver n T, ∃ (V : T.affineOpens)
      (y : projectiveSpaceOver n (V : T.Opens)),
      projectiveSpaceOverMap n (V : T.Opens).ι y = x := by
    intro x
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := (projectiveSpaceOver n T ↘ T) x) (U := ⊤) trivial
    have sq : IsPullback (projectiveSpaceOverMap n V.ι) (projectiveSpaceOver n V ↘ V)
        (projectiveSpaceOver n T ↘ T) V.ι := AlgebraicGeometry.isPullback_projectiveSpaceOverMap n V.ι
    obtain ⟨w, rfl⟩ : x ∈ Set.range (pullback.fst (projectiveSpaceOver n T ↘ T) V.ι) := by
      rwa [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    refine ⟨⟨V, hV⟩, sq.isoPullback.inv w, ?_⟩
    rw [← sq.isoPullback_inv_fst, Scheme.Hom.comp_apply]
  have h0 : IsIso (0 : K ⟶ K) := by
    rw [DerivedCategory.isIso_iff]
    intro m
    refine Stacks.Duality.QcqsGeneration.isIso_of_isIso_restrictFunctor
      ((DerivedCategory.homologyFunctor _ m).map (0 : K ⟶ K))
      (fun V : T.affineOpens => projectiveSpaceOverMap n (V : T.Opens).ι) hcov fun V => ?_
    have : IsAffine (V : T.Opens) := V.property
    have hz : IsZero ((derivedPullback
        (projectiveSpaceOverMap n (V : T.Opens).ι).toLRSHom.toShHom).obj K) :=
      h _ (V : T.Opens).ι
    have e := asIso ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
        (AlgebraicGeometry.Scheme.Modules.restrictFunctor
          (projectiveSpaceOverMap n (V : T.Opens).ι)) m).inv.app K) ≪≫
        (DerivedCategory.homologyFunctor _ m).mapIso
          ((AlgebraicGeometry.Scheme.Modules.derivedRestrictIsoDerivedPullback
            (projectiveSpaceOverMap n (V : T.Opens).ι)).app K)
    exact isIso_of_source_target_iso_zero _
      (e ≪≫ ((DerivedCategory.homologyFunctor _ m).map_isZero hz).isoZero)
      (e ≪≫ ((DerivedCategory.homologyFunctor _ m).map_isZero hz).isoZero)
  have : IsIso (0 : K ⟶ K) := h0
  exact (IsZero.iff_id_eq_zero K).2 (by
    rw [← IsIso.hom_inv_id (0 : K ⟶ K)]
    exact zero_comp)

end HodgeAtoms.SchemeGRR
