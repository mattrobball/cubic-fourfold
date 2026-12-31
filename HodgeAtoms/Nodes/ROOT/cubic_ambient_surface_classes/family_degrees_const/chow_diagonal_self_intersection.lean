module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_family_dimensions
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.SmoothIntersectionProductMixed
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.ClassicalDiagonalSelfIntersection
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionCycleClass
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionDegree
import StacksFrontier.AlgebraicGeometry.Chow.Intersection.CohenMacaulayIntersectionProduct
import StacksFrontier.AlgebraicGeometry.Chow.SelfIntersectionProduct
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.EquidimensionalCorrespondence
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ExteriorProductIntersection
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.CanonicalDiagonalProperIntersection
import StacksFrontier.AlgebraicGeometry.WeilDeRham.DiagonalGysinPoint

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Chow
open Stacks.WeilCohomology

namespace HodgeAtoms

/-- Fundamental classes for equal structure morphisms and equal degrees are heterogeneously
equal. -/
theorem fundamentalChowClass_heq_base
    {T : Scheme.{0}} {s₁ s₂ : T ⟶ (fieldChowSituation ℂ).S}
    [LocallyOfFiniteType s₁] [LocallyOfFiniteType s₂] (hs : s₁ = s₂)
    {k₁ k₂ : ℤ} (hk : k₁ = k₂) :
    fundamentalChowClass (fieldChowSituation ℂ) s₁ k₁ ≍
      fundamentalChowClass (fieldChowSituation ℂ) s₂ k₂ := by
  subst hs
  subst hk
  rfl

/-- Pushing forward the fundamental Chow class along an isomorphism yields the fundamental Chow
class of the target. -/
theorem properChowPushforward_fundamentalChowClass_of_isIso
    {A B : Scheme.{0}} (sA : A ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sA]
    (sB : B ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sB]
    (e : A ≅ B) (he : e.hom ≫ sB = sA) (k : ℤ) :
    properChowPushforward (fieldChowSituation ℂ) sA sB e.hom he k
      (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
      (fundamentalChowClass (fieldChowSituation ℂ) sA k) =
    fundamentalChowClass (fieldChowSituation ℂ) sB k := by
  subst he
  rw [properChowPushforward_fundamentalChowClass_of_isClosedImmersion, fundamentalChowClass,
    fundamentalCycle]
  congr 1
  exact cycleAssociatedToClosedSubscheme_eq_of_iso (fieldChowSituation ℂ) sB e.hom (𝟙 B) e
    (Category.comp_id _) k

/-- Equal bivariant classes have equal zero-cycle degrees when capped against the same class. -/
theorem zeroDegree_bivariantClass_eq_of_eq
    {X Y T : Scheme.{0}}
    (sX : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sX]
    (sY : Y ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sY]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ sY = sX) (p : ℤ)
    {c₁ c₂ : BivariantClass (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
      sX sY f hf p}
    (hc : c₁ = c₂) (g : T ⟶ Y) [LocallyOfFiniteType g] (k : ℤ) (hk : k - p = 0)
    [IsProper (pullback.fst f g ≫ sX)]
    (α : chowGroup (fieldChowSituation ℂ) (g ≫ sY) k) :
    zeroDegree ℂ (pullback.fst f g ≫ sX) hk (c₁.cap g k α) =
      zeroDegree ℂ (pullback.fst f g ≫ sX) hk (c₂.cap g k α) := by
  subst hc
  rfl

/-- Base-change invariance of zero-cycle degrees for `diagonalGysinClass` capped against a
fundamental class along a cartesian square of separated smooth morphisms. -/
theorem zeroDegree_diagonalCap_of_isPullback
    {Y' Y Z' Z W : Scheme.{0}}
    (sY : Y ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sY]
    (g' : Y' ⟶ Y) [LocallyOfFiniteType g']
    (p' : Y' ⟶ Z') [Smooth p'] [IsSeparated p']
    (p : Y ⟶ Z) [Smooth p] [IsSeparated p]
    (t : Z' ⟶ Z) [LocallyOfFiniteType t]
    (sq : IsPullback g' p' p t) {d : ℕ}
    (hp : Stacks.AlgebraicGeometry.RelativeDimension p d)
    (hp' : Stacks.AlgebraicGeometry.RelativeDimension p' d)
    (u : W ⟶ Limits.pullback p' p') [LocallyOfFiniteType u]
    (k : ℤ) (hk : k - d = 0)
    (f : Limits.pullback p' p' ⟶ Limits.pullback p p)
    (hf : f = pullback.lift (pullback.fst p' p' ≫ g') (pullback.snd p' p' ≫ g')
      (by rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, ← Category.assoc,
        pullback.condition]))
    [LocallyOfFiniteType f]
    [IsProper (pullback.fst (pullback.diagonal p') u ≫
      (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY))))]
    [IsProper (pullback.fst (pullback.diagonal p) (u ≫ f) ≫
      (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)))] :
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal p') u ≫
        (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))) hk
      ((diagonalGysinClass (fieldChowSituation ℂ) (g' ≫ sY) p' hp').cap u k
        (fundamentalChowClass (fieldChowSituation ℂ)
          (u ≫ (pullback.fst p' p' ≫ (g' ≫ sY))) k)) =
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal p) (u ≫ f) ≫
        (pullback.diagonal p ≫ (pullback.fst p p ≫ sY))) hk
      ((diagonalGysinClass (fieldChowSituation ℂ) sY p hp).cap (u ≫ f) k
        (fundamentalChowClass (fieldChowSituation ℂ)
          ((u ≫ f) ≫ (pullback.fst p p ≫ sY)) k)) := by
  subst hf
  let f₀ : Limits.pullback p' p' ⟶ Limits.pullback p p :=
    pullback.lift (pullback.fst p' p' ≫ g') (pullback.snd p' p' ≫ g')
      (by rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, ← Category.assoc,
        pullback.condition])
  have hsW : pullback.fst p' p' ≫ (g' ≫ sY) = f₀ ≫ (pullback.fst p p ≫ sY) := by
    simp only [f₀, ← Category.assoc, pullback.lift_fst]
  have hsY' : pullback.diagonal p' ≫ (f₀ ≫ (pullback.fst p p ≫ sY)) =
      pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)) := by
    rw [hsW]
  have hrest := diagonalGysinClass_bivariantRestriction_eq_of_isPullback (fieldChowSituation ℂ)
    sY g' p' p t sq hp hp'
  dsimp only at hrest
  have hstep1 :
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal p') u ≫
          (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))) hk
        ((diagonalGysinClass (fieldChowSituation ℂ) (g' ≫ sY) p' hp').cap u k
          (fundamentalChowClass (fieldChowSituation ℂ)
            (u ≫ (pullback.fst p' p' ≫ (g' ≫ sY))) k)) =
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal p') u ≫
          (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))) hk
        (((bivariantClassCongrBase (fieldChowSituation ℂ)
            (gysinSystemOfInvertible (fieldChowSituation ℂ)) (pullback.diagonal p')
            rfl hsW (hv := rfl) (hv' := hsY') (d : ℤ)
            (diagonalGysinClass (fieldChowSituation ℂ) (g' ≫ sY) p' hp')).cap u k)
          (fundamentalChowClass (fieldChowSituation ℂ)
            (u ≫ (f₀ ≫ (pullback.fst p p ≫ sY))) k)) := by
    refine zeroDegree_heq rfl hk hk ?_
    exact (bivariantClassCongrBase_cap (fieldChowSituation ℂ)
      (gysinSystemOfInvertible (fieldChowSituation ℂ)) (pullback.diagonal p')
      rfl hsW (hv := rfl) (hv' := hsY') (d : ℤ)
      (diagonalGysinClass (fieldChowSituation ℂ) (g' ≫ sY) p' hp') u k
      (fundamentalChowClass (fieldChowSituation ℂ)
        (u ≫ (pullback.fst p' p' ≫ (g' ≫ sY))) k)
      (fundamentalChowClass (fieldChowSituation ℂ)
        (u ≫ (f₀ ≫ (pullback.fst p p ≫ sY))) k)
      (fundamentalChowClass_heq_base (congrArg (u ≫ ·) hsW) rfl)).symm
  have hstep2 := congrArg
    (fun c => zeroDegree ℂ
      (pullback.fst (pullback.diagonal p') u ≫
        (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))) hk
      (c.cap u k
        (fundamentalChowClass (fieldChowSituation ℂ)
          (u ≫ (f₀ ≫ (pullback.fst p p ≫ sY))) k)))
    hrest.symm
  let sqDiag := isPullback_diagonal_of_isPullback sq
  have : IsProper (pullback.fst (pullback.snd (pullback.diagonal p) f₀) u ≫
      (pullback.fst (pullback.diagonal p) f₀ ≫
        (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)))) := by
    have hcomp := transportPullbackIso_hom_comp_base (fieldChowSituation ℂ)
      (pullback.fst (pullback.diagonal p) f₀ ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)))
      (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))
      (f₀ ≫ (pullback.fst p p ≫ sY))
      (pullback.snd (pullback.diagonal p) f₀)
      (pullbackSnd_comp_structureMorphism_eq (fieldChowSituation ℂ) _ _ (pullback.diagonal p) rfl f₀)
      (pullback.diagonal p') hsY' sqDiag.flip.isoPullback.symm sqDiag.flip.isoPullback_inv_snd u
    rw [← hcomp]
    infer_instance
  have hstep3 := zeroDegree_bivariantTransport_cap
    (pullback.fst (pullback.diagonal p) f₀ ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)))
    (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))
    (f₀ ≫ (pullback.fst p p ≫ sY))
    (pullback.snd (pullback.diagonal p) f₀)
    (pullbackSnd_comp_structureMorphism_eq (fieldChowSituation ℂ) _ _ (pullback.diagonal p) rfl f₀)
    (pullback.diagonal p') hsY' sqDiag.flip.isoPullback.symm sqDiag.flip.isoPullback_inv_snd (d : ℤ)
    (bivariantRestriction (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
      (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)) (pullback.fst p p ≫ sY)
      (pullback.diagonal p) rfl f₀ (d : ℤ)
      (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso _)
      (diagonalGysinClass (fieldChowSituation ℂ) sY p hp))
    u k hk (fundamentalChowClass (fieldChowSituation ℂ) (u ≫ (f₀ ≫ (pullback.fst p p ≫ sY))) k)
  have hstep4 := zeroDegree_bivariantRestriction_cap
    (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)) (pullback.fst p p ≫ sY)
    (pullback.diagonal p) rfl f₀ (d : ℤ)
    (diagonalGysinClass (fieldChowSituation ℂ) sY p hp)
    u k hk (fundamentalChowClass (fieldChowSituation ℂ) (u ≫ (f₀ ≫ (pullback.fst p p ≫ sY))) k)
  have hfund :
      chowGroupCongr (fieldChowSituation ℂ) (Category.assoc u f₀ (pullback.fst p p ≫ sY)).symm k
        (fundamentalChowClass (fieldChowSituation ℂ) (u ≫ (f₀ ≫ (pullback.fst p p ≫ sY))) k) =
      fundamentalChowClass (fieldChowSituation ℂ) ((u ≫ f₀) ≫ (pullback.fst p p ≫ sY)) k :=
    eq_of_heq ((chowGroupCongr_heq _ _ _ _).trans
      (fundamentalChowClass_heq_base (Category.assoc u f₀ (pullback.fst p p ≫ sY)).symm rfl))
  rw [hfund] at hstep4
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- For a smooth proper complex scheme `X` of pure dimension `d = 2e` and a closed subscheme
`j : W ⟶ X` of pure dimension `e`, the self-intersection product of `[W]` in `CH_0(X)` has the
same zero-cycle degree as `Δ_X^! ∩ [W × W]_{2e}`. -/
theorem zeroDegree_selfIntersectionProduct_closedSubscheme
    {X W : Scheme.{0}} (sX : X ⟶ (fieldChowSituation ℂ).S) [Smooth sX] [IsProper sX]
    (j : W ⟶ X) [IsClosedImmersion j]
    {d e : ℕ} (hde : d = e + e)
    (hX : Stacks.AlgebraicGeometry.RelativeDimension sX d)
    (hW : Stacks.AlgebraicGeometry.RelativeDimension (j ≫ sX) e) :
    haveI : IsSeparated sX := inferInstance
    haveI : IsProper (pullback.fst (pullback.diagonal sX)
        (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) ≫
        (pullback.diagonal sX ≫ (pullback.fst sX sX ≫ sX))) := by
      have : IsClosedImmersion (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) :=
        isClosedImmersion_exteriorToSelfProduct sX j
      infer_instance
    zeroDegree ℂ sX (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
      (selfIntersectionProduct (fieldChowSituation ℂ)
        (fieldChowSituation_dimensionFunction_of_isClosed ℂ) (fieldGysinSystem ℂ) sX d
        (canonicalDiagonalClassFamily ℂ sX d hX) ((d : ℤ) - e) ((d : ℤ) - e)
        (QuotientAddGroup.mk
          (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ) sX j ((d : ℤ) - e)))
        (QuotientAddGroup.mk
          (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ) sX j ((d : ℤ) - e)))) =
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal sX)
        (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) ≫
        (pullback.diagonal sX ≫ (pullback.fst sX sX ≫ sX)))
      (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
      ((diagonalGysinClass (fieldChowSituation ℂ) sX sX hX).cap
        (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) (((d : ℤ) - e) + ((d : ℤ) - e))
        (fundamentalChowClass (fieldChowSituation ℂ)
          (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j ≫ (pullback.fst sX sX ≫ sX))
          (((d : ℤ) - e) + ((d : ℤ) - e)))) := by
  have : IsSeparated sX := inferInstance
  let Dc := canonicalDiagonalClassFamily ℂ sX d hX
  let cl : chowGroup (fieldChowSituation ℂ) sX ((d : ℤ) - e) :=
    QuotientAddGroup.mk
      (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ) sX j ((d : ℤ) - e))
  have hself : zeroDegree ℂ sX (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
      (selfIntersectionProduct (fieldChowSituation ℂ)
        (fieldChowSituation_dimensionFunction_of_isClosed ℂ) (fieldGysinSystem ℂ) sX d Dc
        ((d : ℤ) - e) ((d : ℤ) - e) cl cl) =
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal sX)
          (exteriorToSelfProduct (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X)) ≫ sX)
        (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
        (Dc.cap (exteriorToSelfProduct (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X))
          (((d : ℤ) - e) + ((d : ℤ) - e))
          (chowGroupCongr (fieldChowSituation ℂ)
            (exteriorToSelfProduct_comp_selfProductStructure (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X)).symm _
            (chowExteriorProduct (fieldChowSituation ℂ)
              (fieldChowSituation_dimensionFunction_of_isClosed ℂ)
              (𝟙 X ≫ sX) (𝟙 X ≫ sX) ((d : ℤ) - e) ((d : ℤ) - e)
              ((chowGroupCongr (fieldChowSituation ℂ) (Category.id_comp sX).symm ((d : ℤ) - e) cl) ⊗ₜ[ℤ]
               (chowGroupCongr (fieldChowSituation ℂ) (Category.id_comp sX).symm ((d : ℤ) - e) cl))))) := by
    have h1 := zeroDegree_chowPushforwardOfIso
      (pullback.fst (𝟙 X) (𝟙 X) ≫ (𝟙 X ≫ sX)) sX (pullback.fst (𝟙 X) (𝟙 X))
      (pullback_fst_id_comp_base (fieldChowSituation ℂ) sX).symm
      (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
      (intersectionProduct (fieldChowSituation ℂ)
        (fieldChowSituation_dimensionFunction_of_isClosed ℂ) (fieldGysinSystem ℂ) sX
        (𝟙 X) (𝟙 X) d Dc ((d : ℤ) - e) ((d : ℤ) - e)
        ((chowGroupCongr (fieldChowSituation ℂ) (Category.id_comp sX).symm ((d : ℤ) - e) cl) ⊗ₜ[ℤ]
         (chowGroupCongr (fieldChowSituation ℂ) (Category.id_comp sX).symm ((d : ℤ) - e) cl)))
    have h2 := zeroDegree_properChowPushforward
      (pullback.fst (pullback.diagonal sX)
        (exteriorToSelfProduct (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X)) ≫ sX)
      (pullback.fst (𝟙 X) (𝟙 X) ≫ (𝟙 X ≫ sX))
      (pullbackDiagonalMapIdIso (𝟙 X) (𝟙 X) sX).hom
      (pullbackDiagonalMapIdIso_hom_comp_structure (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X))
      (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
      (properPushforwardDescends (fieldChowSituation ℂ) _ _ _ _ _)
      (Dc.cap (exteriorToSelfProduct (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X))
        (((d : ℤ) - e) + ((d : ℤ) - e))
        (chowGroupCongr (fieldChowSituation ℂ)
          (exteriorToSelfProduct_comp_selfProductStructure (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X)).symm _
          (chowExteriorProduct (fieldChowSituation ℂ)
            (fieldChowSituation_dimensionFunction_of_isClosed ℂ)
            (𝟙 X ≫ sX) (𝟙 X ≫ sX) ((d : ℤ) - e) ((d : ℤ) - e)
            ((chowGroupCongr (fieldChowSituation ℂ) (Category.id_comp sX).symm ((d : ℤ) - e) cl) ⊗ₜ[ℤ]
             (chowGroupCongr (fieldChowSituation ℂ) (Category.id_comp sX).symm ((d : ℤ) - e) cl)))))
    exact h1.trans h2
  rw [hself]
  let eId : Limits.pullback (𝟙 X ≫ sX) (𝟙 X ≫ sX) ≅ Limits.pullback sX sX :=
    pullback.congrHom (Category.id_comp sX) (Category.id_comp sX)
  have heId_eq : exteriorToSelfProduct (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X) = eId.hom := by
    apply pullback.hom_ext <;> simp [eId, exteriorToSelfProduct, exteriorToSelfProductMap]
  have hstep_eId :
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal sX)
          (exteriorToSelfProduct (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X)) ≫ sX)
        (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
        (Dc.cap (exteriorToSelfProduct (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X))
          (((d : ℤ) - e) + ((d : ℤ) - e))
          (chowGroupCongr (fieldChowSituation ℂ)
            (exteriorToSelfProduct_comp_selfProductStructure (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X)).symm _
            (chowExteriorProduct (fieldChowSituation ℂ)
              (fieldChowSituation_dimensionFunction_of_isClosed ℂ)
              (𝟙 X ≫ sX) (𝟙 X ≫ sX) ((d : ℤ) - e) ((d : ℤ) - e)
              ((chowGroupCongr (fieldChowSituation ℂ) (Category.id_comp sX).symm ((d : ℤ) - e) cl) ⊗ₜ[ℤ]
               (chowGroupCongr (fieldChowSituation ℂ) (Category.id_comp sX).symm ((d : ℤ) - e) cl))))) =
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal sX) (𝟙 (Limits.pullback sX sX)) ≫ sX)
        (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
        (Dc.cap (𝟙 (Limits.pullback sX sX)) (((d : ℤ) - e) + ((d : ℤ) - e))
          (chowGroupCongr (fieldChowSituation ℂ)
            (Category.id_comp (selfProductStructure (fieldChowSituation ℂ) sX)).symm
            (((d : ℤ) - e) + ((d : ℤ) - e))
            (chowExteriorProduct (fieldChowSituation ℂ)
              (fieldChowSituation_dimensionFunction_of_isClosed ℂ)
              sX sX ((d : ℤ) - e) ((d : ℤ) - e) (cl ⊗ₜ[ℤ] cl)))) := by
    have htr : ∀ (s₁ : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType s₁] (hs : s₁ = sX)
        (α₁ : chowGroup (fieldChowSituation ℂ) s₁ ((d : ℤ) - e))
        (g : Limits.pullback s₁ s₁ ⟶ Limits.pullback sX sX) [LocallyOfFiniteType g]
        (hg : g = (pullback.congrHom hs hs).hom)
        [IsProper (pullback.fst (pullback.diagonal sX) g ≫ sX)],
        α₁ ≍ cl →
        ∀ (hgs : g ≫ selfProductStructure (fieldChowSituation ℂ) sX = pullback.fst s₁ s₁ ≫ s₁),
        zeroDegree ℂ (pullback.fst (pullback.diagonal sX) g ≫ sX)
          (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
          (Dc.cap g (((d : ℤ) - e) + ((d : ℤ) - e))
            (chowGroupCongr (fieldChowSituation ℂ) hgs.symm (((d : ℤ) - e) + ((d : ℤ) - e))
              (chowExteriorProduct (fieldChowSituation ℂ)
                (fieldChowSituation_dimensionFunction_of_isClosed ℂ)
                s₁ s₁ ((d : ℤ) - e) ((d : ℤ) - e) (α₁ ⊗ₜ[ℤ] α₁)))) =
        zeroDegree ℂ (pullback.fst (pullback.diagonal sX) (𝟙 (Limits.pullback sX sX)) ≫ sX)
          (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
          (Dc.cap (𝟙 (Limits.pullback sX sX)) (((d : ℤ) - e) + ((d : ℤ) - e))
            (chowGroupCongr (fieldChowSituation ℂ)
              (Category.id_comp (selfProductStructure (fieldChowSituation ℂ) sX)).symm
              (((d : ℤ) - e) + ((d : ℤ) - e))
              (chowExteriorProduct (fieldChowSituation ℂ)
                (fieldChowSituation_dimensionFunction_of_isClosed ℂ)
                sX sX ((d : ℤ) - e) ((d : ℤ) - e) (cl ⊗ₜ[ℤ] cl)))) := by
      intro s₁ _ hs α₁ g _ hg _ hα hgs
      subst hs
      obtain rfl := eq_of_heq hα
      have hg' : g = 𝟙 (Limits.pullback s₁ s₁) := by simpa using hg
      subst hg'
      rfl
    exact htr (𝟙 X ≫ sX) (Category.id_comp sX) _
      (exteriorToSelfProduct (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X)) heId_eq
      (chowGroupCongr_heq _ _ _ _)
      (exteriorToSelfProduct_comp_selfProductStructure (fieldChowSituation ℂ) sX (𝟙 X) (𝟙 X))
  rw [hstep_eId]
  have hcomp_dim : ∀ (V : irreducibleComponents W),
      deltaDimension (fieldChowSituation ℂ) (j ≫ sX)
        ⟨V.1, V.2.1, isClosed_of_mem_irreducibleComponents V.1 V.2⟩ = ((d : ℤ) - e) := by
    intro V
    have hEq := Stacks.WeilCohomology.deltaDimension_irreducibleComponent_of_relativeDimension
      ℂ (j ≫ sX) e hW V
    omega
  have hsch_le : schemeDeltaDimension (fieldChowSituation ℂ) (j ≫ sX) ≤
      (((d : ℤ) - e : ℤ) : EInt) := by
    have hle := Stacks.WeilCohomology.schemeDeltaDimension_le_of_relativeDimension (j ≫ sX) hW
    have heq : ((d : ℤ) - e) = (e : ℤ) := by omega
    simpa [heq] using hle
  have : IsClosedImmersion (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) :=
    isClosedImmersion_exteriorToSelfProduct sX j
  have hex_id :
      chowGroupCongr (fieldChowSituation ℂ)
        (Category.id_comp (selfProductStructure (fieldChowSituation ℂ) sX)).symm
        (((d : ℤ) - e) + ((d : ℤ) - e))
        (chowExteriorProduct (fieldChowSituation ℂ)
          (fieldChowSituation_dimensionFunction_of_isClosed ℂ)
          sX sX ((d : ℤ) - e) ((d : ℤ) - e) (cl ⊗ₜ[ℤ] cl)) =
      properChowPushforward (fieldChowSituation ℂ)
        ((exteriorToSelfProduct (fieldChowSituation ℂ) sX j j ≫
          𝟙 (Limits.pullback sX sX)) ≫ selfProductStructure (fieldChowSituation ℂ) sX)
        (𝟙 (Limits.pullback sX sX) ≫ selfProductStructure (fieldChowSituation ℂ) sX)
        (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) (by simp [Category.assoc])
        (((d : ℤ) - e) + ((d : ℤ) - e))
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
        (fundamentalChowClass (fieldChowSituation ℂ)
          ((exteriorToSelfProduct (fieldChowSituation ℂ) sX j j ≫
            𝟙 (Limits.pullback sX sX)) ≫ selfProductStructure (fieldChowSituation ℂ) sX)
          (((d : ℤ) - e) + ((d : ℤ) - e))) := by
    have h_lhs :
        chowExteriorProduct (fieldChowSituation ℂ)
          (fieldChowSituation_dimensionFunction_of_isClosed ℂ)
          sX sX ((d : ℤ) - e) ((d : ℤ) - e) (cl ⊗ₜ[ℤ] cl) =
        QuotientAddGroup.mk (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ)
          (pullback.fst sX sX ≫ sX)
          (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j)
          (((d : ℤ) - e) + ((d : ℤ) - e))) := by
      change QuotientAddGroup.mk (exteriorProduct (fieldChowSituation ℂ) sX sX
        ((d : ℤ) - e) ((d : ℤ) - e)
        (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ) sX j ((d : ℤ) - e))
        (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ) sX j ((d : ℤ) - e))) = _
      rw [Intersection.exteriorProduct_cycleAssociatedToClosedSubscheme ℂ sX sX j j
        (j ≫ sX) (j ≫ sX) rfl rfl hcomp_dim hsch_le]
    refine eq_of_heq ((chowGroupCongr_heq _ _ _ _).trans ?_)
    rw [h_lhs, ← properChowPushforward_fundamentalChowClass_of_isClosedImmersion
      (pullback.fst sX sX ≫ sX)
      (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j)
      (((d : ℤ) - e) + ((d : ℤ) - e))
      (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)]
    have hpf_heq : ∀ (sA sA' : (Limits.pullback (j ≫ sX) (j ≫ sX) : Scheme.{0}) ⟶
          (fieldChowSituation ℂ).S)
        (sB sB' : (Limits.pullback sX sX : Scheme.{0}) ⟶ (fieldChowSituation ℂ).S)
        [LocallyOfFiniteType sA] [LocallyOfFiniteType sA']
        [LocallyOfFiniteType sB] [LocallyOfFiniteType sB']
        (hsA : sA = sA') (hsB : sB = sB')
        (hf1 : exteriorToSelfProduct (fieldChowSituation ℂ) sX j j ≫ sB = sA)
        (hf2 : exteriorToSelfProduct (fieldChowSituation ℂ) sX j j ≫ sB' = sA'),
        properChowPushforward (fieldChowSituation ℂ) sA sB
          (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) hf1
          (((d : ℤ) - e) + ((d : ℤ) - e))
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
          (fundamentalChowClass (fieldChowSituation ℂ) sA (((d : ℤ) - e) + ((d : ℤ) - e))) ≍
        properChowPushforward (fieldChowSituation ℂ) sA' sB'
          (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) hf2
          (((d : ℤ) - e) + ((d : ℤ) - e))
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
          (fundamentalChowClass (fieldChowSituation ℂ) sA' (((d : ℤ) - e) + ((d : ℤ) - e))) := by
      rintro _ _ _ _ _ _ _ _ rfl rfl _ _; rfl
    exact hpf_heq _ _ _ _ (by simp) (by simp) rfl (by simp [Category.assoc])
  rw [hex_id]
  have : IsProper (pullback.fst (pullback.diagonal sX)
      (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j ≫ 𝟙 (Limits.pullback sX sX)) ≫ sX) :=
    inferInstance
  rw [zeroDegree_cap_properPushforward sX (selfProductStructure (fieldChowSituation ℂ) sX)
    (pullback.diagonal sX) (diagonal_comp_selfProductStructure (fieldChowSituation ℂ) sX) d Dc
    (𝟙 (Limits.pullback sX sX)) (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j)
    (((d : ℤ) - e) + ((d : ℤ) - e)) (by omega)]
  have htr_id : ∀ (g₁ g₂ : (Limits.pullback (j ≫ sX) (j ≫ sX) : Scheme.{0}) ⟶
      Limits.pullback sX sX) [LocallyOfFiniteType g₁] [LocallyOfFiniteType g₂]
      [IsProper (pullback.fst (pullback.diagonal sX) g₁ ≫ sX)]
      [IsProper (pullback.fst (pullback.diagonal sX) g₂ ≫ sX)] (hg : g₁ = g₂),
      zeroDegree ℂ (pullback.fst (pullback.diagonal sX) g₁ ≫ sX)
        (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
        (Dc.cap g₁ (((d : ℤ) - e) + ((d : ℤ) - e))
          (fundamentalChowClass (fieldChowSituation ℂ)
            (g₁ ≫ selfProductStructure (fieldChowSituation ℂ) sX)
            (((d : ℤ) - e) + ((d : ℤ) - e)))) =
      zeroDegree ℂ (pullback.fst (pullback.diagonal sX) g₂ ≫ sX)
        (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
        (Dc.cap g₂ (((d : ℤ) - e) + ((d : ℤ) - e))
          (fundamentalChowClass (fieldChowSituation ℂ)
            (g₂ ≫ selfProductStructure (fieldChowSituation ℂ) sX)
            (((d : ℤ) - e) + ((d : ℤ) - e)))) := by
    rintro _ _ _ _ _ _ rfl; rfl
  have : IsProper (pullback.fst (pullback.diagonal sX)
      (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) ≫ sX) := inferInstance
  rw [htr_id _ (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) (Category.comp_id _)]
  have hbase_eq : pullback.fst (pullback.diagonal sX)
      (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) ≫ sX =
      pullback.fst (pullback.diagonal sX)
        (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) ≫
        (pullback.diagonal sX ≫ (pullback.fst sX sX ≫ sX)) :=
    congrArg (pullback.fst (pullback.diagonal sX)
      (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j) ≫ ·)
      (diagonal_comp_selfProductStructure (fieldChowSituation ℂ) sX).symm
  refine zeroDegree_heq hbase_eq _ _ ?_
  exact bivariantClassCongrBase_cap (fieldChowSituation ℂ)
    (gysinSystemOfInvertible (fieldChowSituation ℂ)) (pullback.diagonal sX)
    (diagonal_comp_selfProductStructure (fieldChowSituation ℂ) sX) rfl (d : ℤ)
    (diagonalGysinClass (fieldChowSituation ℂ) sX sX hX)
    (exteriorToSelfProduct (fieldChowSituation ℂ) sX j j)
    (((d : ℤ) - e) + ((d : ℤ) - e)) _ _ HEq.rfl

/-- For a smooth projective scheme `X` over `Spec ℂ` of pure dimension `d = 2e` and a closed
subscheme `j : W ⟶ X` of pure dimension `e`, the Chow codimension self-intersection degree
`deg([W] · [W])` equals the zero-cycle degree of `Δ_X^! ∩ [W × W]_{2e}` on `(W × W) ×_{X × X} X`. -/
theorem codimensionDegree_closedSubschemeClass_mul_self_eq_zeroDegree_diagonalCap
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    {W : Scheme.{0}} (j : W ⟶ X.obj.left) [IsClosedImmersion j]
    {d e : ℕ} (hde : d = e + e)
    (hX : Stacks.AlgebraicGeometry.RelativeDimension X.obj.hom d)
    (hW : Stacks.AlgebraicGeometry.RelativeDimension (j ≫ X.obj.hom) e) :
    haveI : IsProper X.obj.hom := X.property.2.isProper
    haveI : IsProper (j ≫ X.obj.hom) := inferInstance
    haveI : Smooth X.obj.hom := X.property.1
    haveI : IsSeparated X.obj.hom := inferInstance
    haveI : IsProper (pullback.fst (pullback.diagonal X.obj.hom)
        (exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j) ≫
        (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))) := by
      have : IsClosedImmersion (exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j) :=
        isClosedImmersion_exteriorToSelfProduct X.obj.hom j
      infer_instance
    codimensionDegree X d
      (codimensionChowGroupCongr X.obj.hom (by omega : (e : ℤ) + e = d)
        (codimensionIntersectionProduct ℂ X.obj.hom e e
          (closedSubschemeClass X.obj.hom j e)
          (closedSubschemeClass X.obj.hom j e))) =
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal X.obj.hom)
        (exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j) ≫
        (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)))
      (by omega : ((e : ℤ) + e) - d = 0)
      ((diagonalGysinClass (fieldChowSituation ℂ) X.obj.hom X.obj.hom hX).cap
        (exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j) ((e : ℤ) + e)
        (chowGroupCongr (fieldChowSituation ℂ)
          (exteriorToSelfProduct_comp_selfProductStructure (fieldChowSituation ℂ) X.obj.hom j j).symm
          ((e : ℤ) + e)
          (fundamentalChowClass (fieldChowSituation ℂ)
            (pullback.fst (j ≫ X.obj.hom) (j ≫ X.obj.hom) ≫ (j ≫ X.obj.hom)) ((e : ℤ) + e)))) := by
  have : IsProper X.obj.hom := X.property.2.isProper
  have : Smooth X.obj.hom := X.property.1
  have : IsSeparated X.obj.hom := inferInstance
  have : IsIso (dimPart X.obj.hom d).ι := isIso_dimPart_self_ι X.obj.hom hX
  let ι := (dimPart X.obj.hom d).ι
  let sXd : (dimPart X.obj.hom d).toScheme ⟶ (fieldChowSituation ℂ).S := partBase X.obj.hom d
  have hXd : Stacks.AlgebraicGeometry.RelativeDimension sXd d := relativeDimension_partBase X.obj.hom d
  have : Smooth sXd := inferInstance
  have : IsProper sXd := inferInstance
  have : IsSeparated sXd := inferInstance
  let jd : W ⟶ (dimPart X.obj.hom d).toScheme := j ≫ inv ι
  have : IsClosedImmersion jd := inferInstance
  have hjd_ι : jd ≫ ι = j := by simp [jd]
  have hjd_s : jd ≫ sXd = j ≫ X.obj.hom := by
    change (j ≫ inv ι) ≫ (ι ≫ X.obj.hom) = j ≫ X.obj.hom
    rw [Category.assoc, IsIso.inv_hom_id_assoc]
  have hW_jd : Stacks.AlgebraicGeometry.RelativeDimension (jd ≫ sXd) e := by
    have htr : ∀ {f₁ f₂ : W ⟶ (fieldChowSituation ℂ).S} [LocallyOfFiniteType f₁]
        [LocallyOfFiniteType f₂], f₁ = f₂ →
        Stacks.AlgebraicGeometry.RelativeDimension f₁ e →
        Stacks.AlgebraicGeometry.RelativeDimension f₂ e := by
      rintro _ _ _ _ rfl h; exact h
    exact htr hjd_s.symm hW
  have hclosed_d : closedSubschemeClass X.obj.hom j e d =
      QuotientAddGroup.mk
        (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ) sXd jd ((d : ℤ) - e)) := by
    change chowGroupRestrict (fieldChowSituation ℂ) X.obj.hom sXd ι rfl ((d : ℤ) - e)
        (QuotientAddGroup.mk
          (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ) X.obj.hom j ((d : ℤ) - e))) = _
    rw [← properChowPushforward_fundamentalChowClass_of_isClosedImmersion X.obj.hom j ((d : ℤ) - e)
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)]
    rw [Stacks.WeilDeRham.chowGroupRestrict_properChowPushforward_of_isIso (fieldChowSituation ℂ)
      (j ≫ X.obj.hom) X.obj.hom sXd j rfl ι rfl ((d : ℤ) - e) _ _]
    have hpf_tr : ∀ (sA sA' : W ⟶ (fieldChowSituation ℂ).S)
        [LocallyOfFiniteType sA] [LocallyOfFiniteType sA'] (hs : sA = sA')
        (hf1 : jd ≫ sXd = sA) (hf2 : jd ≫ sXd = sA'),
        properChowPushforward (fieldChowSituation ℂ) sA sXd jd hf1 ((d : ℤ) - e)
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
          (fundamentalChowClass (fieldChowSituation ℂ) sA ((d : ℤ) - e)) =
        properChowPushforward (fieldChowSituation ℂ) sA' sXd jd hf2 ((d : ℤ) - e)
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
          (fundamentalChowClass (fieldChowSituation ℂ) sA' ((d : ℤ) - e)) := by
      rintro _ _ _ _ rfl _ _; rfl
    rw [hpf_tr (j ≫ X.obj.hom) (jd ≫ sXd) hjd_s.symm _ rfl]
    exact properChowPushforward_fundamentalChowClass_of_isClosedImmersion sXd jd ((d : ℤ) - e) _
  rw [SmoothProjectiveScheme.codimensionDegree_eq_zeroDegree X d]
  have hdeg_lhs : zeroDegree ℂ sXd (sub_self (d : ℤ))
      ((codimensionChowGroupCongr X.obj.hom (by omega : (e : ℤ) + e = d)
        (codimensionIntersectionProduct ℂ X.obj.hom e e
          (closedSubschemeClass X.obj.hom j e)
          (closedSubschemeClass X.obj.hom j e))) d) =
      zeroDegree ℂ sXd (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0)
        (dimPartIntersectionProduct ℂ X.obj.hom d ((d : ℤ) - e) ((d : ℤ) - e)
          (closedSubschemeClass X.obj.hom j e d) (closedSubschemeClass X.obj.hom j e d)) := by
    have hcongr_codim : ∀ {i₁ i₂ : ℤ} (h : i₁ = i₂)
        (α : codimensionChowGroup ℂ X.obj.hom i₁),
        codimensionChowGroupCongr X.obj.hom h α d ≍ α d := by
      rintro _ _ rfl _; rfl
    refine zeroDegree_heq rfl (sub_self (d : ℤ)) (by omega : ((d : ℤ) - e) + ((d : ℤ) - e) - d = 0) ?_
    exact (hcongr_codim (by omega : (e : ℤ) + e = d) _).trans (chowGroupDegreeEquiv_heq _ _ _ _)
  rw [hdeg_lhs, hclosed_d]
  rw [zeroDegree_selfIntersectionProduct_closedSubscheme sXd jd hde hXd hW_jd]
  have hsq_ι : IsPullback ι sXd X.obj.hom (𝟙 (fieldChowSituation ℂ).S) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩
  let fι : Limits.pullback sXd sXd ⟶ Limits.pullback X.obj.hom X.obj.hom :=
    pullback.lift (pullback.fst sXd sXd ≫ ι) (pullback.snd sXd sXd ≫ ι)
      (by rw [Category.assoc, Category.assoc]; exact pullback.condition)
  have : LocallyOfFiniteType fι := by
    have : LocallyOfFiniteType (fι ≫ pullback.fst X.obj.hom X.obj.hom) := by
      simp only [fι, pullback.lift_fst]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp fι (pullback.fst X.obj.hom X.obj.hom)
  let jj_d := exteriorToSelfProduct (fieldChowSituation ℂ) sXd jd jd
  have : IsClosedImmersion jj_d := isClosedImmersion_exteriorToSelfProduct sXd jd
  have hfι_jj : jj_d ≫ fι =
      (pullback.congrHom hjd_s hjd_s).hom ≫
        exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j := by
    apply pullback.hom_ext <;>
      simp [jj_d, fι, exteriorToSelfProduct, exteriorToSelfProductMap, hjd_ι]
  have : IsProper (pullback.fst (pullback.diagonal X.obj.hom) (jj_d ≫ fι) ≫
      (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))) := by
    rw [hfι_jj]
    have : IsClosedImmersion (exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j) :=
      isClosedImmersion_exteriorToSelfProduct X.obj.hom j
    infer_instance
  rw [zeroDegree_diagonalCap_of_isPullback X.obj.hom ι sXd X.obj.hom
    (𝟙 (fieldChowSituation ℂ).S) hsq_ι hX hXd jj_d (((d : ℤ) - e) + ((d : ℤ) - e))
    (by omega) fι rfl]
  have hdeg_eq : ((d : ℤ) - e) + ((d : ℤ) - e) = ((e : ℤ) + e) := by omega
  have htr_test :
      ∀ (g₁ g₂ : (Limits.pullback (jd ≫ sXd) (jd ≫ sXd) : Scheme.{0}) ⟶
          Limits.pullback X.obj.hom X.obj.hom)
        [LocallyOfFiniteType g₁] [LocallyOfFiniteType g₂]
        [IsProper (pullback.fst (pullback.diagonal X.obj.hom) g₁ ≫
          (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)))]
        [IsProper (pullback.fst (pullback.diagonal X.obj.hom) g₂ ≫
          (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)))]
        (hg : g₁ = g₂) {k₁ k₂ : ℤ} (hk : k₁ = k₂)
        (h1 : k₁ - d = 0) (h2 : k₂ - d = 0),
        zeroDegree ℂ
          (pullback.fst (pullback.diagonal X.obj.hom) g₁ ≫
            (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))) h1
          ((diagonalGysinClass (fieldChowSituation ℂ) X.obj.hom X.obj.hom hX).cap g₁ k₁
            (fundamentalChowClass (fieldChowSituation ℂ)
              (g₁ ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)) k₁)) =
        zeroDegree ℂ
          (pullback.fst (pullback.diagonal X.obj.hom) g₂ ≫
            (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))) h2
          ((diagonalGysinClass (fieldChowSituation ℂ) X.obj.hom X.obj.hom hX).cap g₂ k₂
            (fundamentalChowClass (fieldChowSituation ℂ)
              (g₂ ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)) k₂)) := by
    rintro _ _ _ _ _ _ rfl _ _ rfl _ _; rfl
  rw [htr_test _ _ hfι_jj hdeg_eq (by omega) (by omega)]
  have hfund_push :
      properChowPushforward (fieldChowSituation ℂ)
        (((pullback.congrHom hjd_s hjd_s).hom ≫
          exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j) ≫
          (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))
        (exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j ≫
          (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))
        (pullback.congrHom hjd_s hjd_s).hom (by simp [Category.assoc]) ((e : ℤ) + e)
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
        (fundamentalChowClass (fieldChowSituation ℂ)
          (((pullback.congrHom hjd_s hjd_s).hom ≫
            exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j) ≫
            (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)) ((e : ℤ) + e)) =
      chowGroupCongr (fieldChowSituation ℂ)
        (exteriorToSelfProduct_comp_selfProductStructure (fieldChowSituation ℂ) X.obj.hom j j).symm
        ((e : ℤ) + e)
        (fundamentalChowClass (fieldChowSituation ℂ)
          (pullback.fst (j ≫ X.obj.hom) (j ≫ X.obj.hom) ≫ (j ≫ X.obj.hom)) ((e : ℤ) + e)) := by
    rw [properChowPushforward_fundamentalChowClass_of_isIso
      (((pullback.congrHom hjd_s hjd_s).hom ≫
        exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j) ≫
        (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))
      (exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j ≫
        (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))
      (pullback.congrHom hjd_s hjd_s) (by simp [Category.assoc]) ((e : ℤ) + e)]
    exact eq_of_heq ((fundamentalChowClass_heq_base
      (exteriorToSelfProduct_comp_selfProductStructure (fieldChowSituation ℂ) X.obj.hom j j) rfl).trans
      (chowGroupCongr_heq (fieldChowSituation ℂ)
        (exteriorToSelfProduct_comp_selfProductStructure (fieldChowSituation ℂ) X.obj.hom j j).symm
        ((e : ℤ) + e)
        (fundamentalChowClass (fieldChowSituation ℂ)
          (pullback.fst (j ≫ X.obj.hom) (j ≫ X.obj.hom) ≫ (j ≫ X.obj.hom)) ((e : ℤ) + e))).symm)
  rw [← hfund_push]
  exact (zeroDegree_cap_properPushforward
    (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))
    (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom) (pullback.diagonal X.obj.hom) rfl d
    (diagonalGysinClass (fieldChowSituation ℂ) X.obj.hom X.obj.hom hX)
    (exteriorToSelfProduct (fieldChowSituation ℂ) X.obj.hom j j)
    (pullback.congrHom hjd_s hjd_s).hom ((e : ℤ) + e) (by omega) _).symm

end HodgeAtoms
