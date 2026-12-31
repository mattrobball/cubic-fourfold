module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.fundamental_class_pushforward
import HodgeConjecture.Lemmas.Topology.Dimension.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- Pullback along a compatible isomorphism of smooth connected projective complex varieties
preserves the canonical Poincaré pairing on total complex singular cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.poincare_pairing_invariance"]
theorem canonicalPoincarePairing_iso_invariance
    (Y Y' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    let eBetti : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n) →ₗ[ℂ]
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
      DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n eTop)
    ∀ x y, (canonicalPoincarePairing Y).1 (eBetti x) (eBetti y) =
      (canonicalPoincarePairing Y').1 x y := by
  intro eTop eBetti
  have hOrderIso : Y.over.left ≃o Y'.over.left :=
    { toEquiv := e.hom.homeomorph.toEquiv
      map_rel_iff' := fun {a b} => by
        simp only [Scheme.le_iff_specializes]
        exact ⟨fun h => by
          have h' : e.hom.homeomorph b ⤳ e.hom.homeomorph a := h
          have h'' := h'.map e.hom.homeomorph.symm.continuous
          rwa [e.hom.homeomorph.symm_apply_apply, e.hom.homeomorph.symm_apply_apply] at h'',
          fun h => h.map e.hom.homeomorph.continuous⟩ }
  have hdim : TopologicalSpace.dim Y.over.left = TopologicalSpace.dim Y'.over.left := by
    rw [TopologicalSpace.dim_eq_krullDim, TopologicalSpace.dim_eq_krullDim,
      Order.krullDim_eq_of_orderIso hOrderIso]
  let eCmp (T : TopCat.{0}) (j : ℕ) :
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).obj (Opposite.op T) ≃ₗ[ℂ]
        Singular.Cohomology ℂ T j :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) j).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
  have hgen : ∀ (N N' : ℕ) (hNN' : N = N')
      [SmoothOfRelativeDimension N Y.over.hom] [SmoothOfRelativeDimension N' Y'.over.hom]
      (B₁ : LinearMap.BilinForm ℂ (⨁ k : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) k))
      (B₂ : LinearMap.BilinForm ℂ (⨁ k : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) k)),
      (∀ (p q : ℕ) (α : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) p)
          (β : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) q),
        B₁ (DirectSum.of _ p α) (DirectSum.of _ q β) =
          integration N Y.over (DirectSum.of _ (p + q)
            (eCmp (TopCat.of (ComplexPoint Y.over)) (p + q)
              (((TopCat.of (ComplexPoint Y.over)).singularCup ℂ
                (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
                (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
                ((eCmp (TopCat.of (ComplexPoint Y.over)) p).symm α)
                ((eCmp (TopCat.of (ComplexPoint Y.over)) q).symm β))))) →
      (∀ (p q : ℕ) (α : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) p)
          (β : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) q),
        B₂ (DirectSum.of _ p α) (DirectSum.of _ q β) =
          integration N' Y'.over (DirectSum.of _ (p + q)
            (eCmp (TopCat.of (ComplexPoint Y'.over)) (p + q)
              (((TopCat.of (ComplexPoint Y'.over)).singularCup ℂ
                (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
                (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
                ((eCmp (TopCat.of (ComplexPoint Y'.over)) p).symm α)
                ((eCmp (TopCat.of (ComplexPoint Y'.over)) q).symm β))))) →
      ∀ x y, B₁ (eBetti x) (eBetti y) = B₂ x y := by
    intro N N' hNN' _ _ B₁ B₂ hB₁ hB₂
    subst hNN'
    have hFundZ := fundamentalClass_pushforward_of_iso Y Y' e he N
    have hnatC : integralToComplexHomology (ComplexPoint Y'.over) (2 * N)
        (Singular.homologyMap ℤ (2 * N) eTop
          (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y.over)))) =
        Singular.homologyMap ℂ (2 * N) eTop
          (integralToComplexHomology (ComplexPoint Y.over) (2 * N)
            (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y.over)))) :=
      (generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.2.2.2.2.2.2.2.2.2.1
        _ _ eTop (2 * N)
        (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y.over)))
    have hFundC : Singular.homologyMap ℂ (2 * N) eTop
        (integralToComplexHomology (ComplexPoint Y.over) (2 * N)
          (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y.over)))) =
        integralToComplexHomology (ComplexPoint Y'.over) (2 * N)
          (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y'.over))) := by
      rw [← hnatC, hFundZ]
    have hint_eq : ∀ z : ⨁ k : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) k,
        integration N Y.over (eBetti z) = integration N Y'.over z := by
      intro z
      change Singular.cohomologyEquivDualHomology ℂ (TopCat.of (ComplexPoint Y.over)) (2 * N)
          ((eBetti z) (2 * N)) _ =
        Singular.cohomologyEquivDualHomology ℂ (TopCat.of (ComplexPoint Y'.over)) (2 * N)
          (z (2 * N)) _
      have hcomp : (eBetti z) (2 * N) = Singular.cohomologyMap ℂ (2 * N) eTop (z (2 * N)) :=
        DirectSum.lmap_apply _ z (2 * N)
      rw [hcomp, Singular.cohomologyEquivDualHomology_cohomologyMap, hFundC]
    have heCmp_nat : ∀ (j : ℕ) (α : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) j).obj (Opposite.op (TopCat.of (ComplexPoint Y'.over)))),
        Singular.cohomologyMap ℂ j eTop (eCmp (TopCat.of (ComplexPoint Y'.over)) j α) =
          eCmp (TopCat.of (ComplexPoint Y.over)) j
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) eTop j).hom α) := by
      intro j α
      exact LinearMap.congr_fun (((Classical.choose_spec (betti_hc_cochain_comparison ℂ)).2.2.2.2 j).1 eTop) α
    have heCmp_symm_nat : ∀ (j : ℕ) (α : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) j),
        (eCmp (TopCat.of (ComplexPoint Y.over)) j).symm (Singular.cohomologyMap ℂ j eTop α) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) eTop j).hom
            ((eCmp (TopCat.of (ComplexPoint Y'.over)) j).symm α) := by
      intro j α
      apply (eCmp (TopCat.of (ComplexPoint Y.over)) j).injective
      rw [LinearEquiv.apply_symm_apply, ← heCmp_nat, LinearEquiv.apply_symm_apply]
    have hhomog : ∀ (p q : ℕ)
        (α : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) p)
        (β : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) q),
        B₁ (eBetti (DirectSum.of _ p α)) (eBetti (DirectSum.of _ q β)) =
          B₂ (DirectSum.of _ p α) (DirectSum.of _ q β) := by
      intro p q α β
      have hp : eBetti (DirectSum.of _ p α) =
          DirectSum.of _ p (Singular.cohomologyMap ℂ p eTop α) :=
        DirectSum.lmap_of (fun n => Singular.cohomologyMap ℂ n eTop) p α
      have hq : eBetti (DirectSum.of _ q β) =
          DirectSum.of _ q (Singular.cohomologyMap ℂ q eTop β) :=
        DirectSum.lmap_of (fun n => Singular.cohomologyMap ℂ n eTop) q β
      rw [hp, hq, hB₁, hB₂, heCmp_symm_nat p α, heCmp_symm_nat q β]
      have hcup :
          ((TopCat.of (ComplexPoint Y.over)).singularCup ℂ
              (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
              (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) eTop p).hom
              ((eCmp (TopCat.of (ComplexPoint Y'.over)) p).symm α))
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) eTop q).hom
              ((eCmp (TopCat.of (ComplexPoint Y'.over)) q).symm β)) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) eTop (p + q)).hom
            (((TopCat.of (ComplexPoint Y'.over)).singularCup ℂ
              (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
              (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
              ((eCmp (TopCat.of (ComplexPoint Y'.over)) p).symm α)
              ((eCmp (TopCat.of (ComplexPoint Y'.over)) q).symm β)) :=
        TopCat.singularCup_naturality eTop ℂ
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl
          ((eCmp (TopCat.of (ComplexPoint Y'.over)) p).symm α)
          ((eCmp (TopCat.of (ComplexPoint Y'.over)) q).symm β)
      let cupY' := ((TopCat.of (ComplexPoint Y'.over)).singularCup ℂ
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
        ((eCmp (TopCat.of (ComplexPoint Y'.over)) p).symm α)
        ((eCmp (TopCat.of (ComplexPoint Y'.over)) q).symm β)
      have heCmp_cup :
          eCmp (TopCat.of (ComplexPoint Y.over)) (p + q)
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) eTop (p + q)).hom cupY') =
          Singular.cohomologyMap ℂ (p + q) eTop (eCmp (TopCat.of (ComplexPoint Y'.over)) (p + q) cupY') :=
        (heCmp_nat (p + q) cupY').symm
      have hof : ∀ γ : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) (p + q),
          DirectSum.of _ (p + q) (Singular.cohomologyMap ℂ (p + q) eTop γ) =
          eBetti (DirectSum.of _ (p + q) γ) := fun γ =>
        (DirectSum.lmap_of (fun n => Singular.cohomologyMap ℂ n eTop) (p + q) γ).symm
      rw [hcup, heCmp_cup, hof]
      exact hint_eq _
    intro x y
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    | of p α =>
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | of q β => exact hhomog p q α β
      | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ih₁, ih₂]
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Y'.over.left) Y'.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y'.over.left) Y'.over.hom)
  exact hgen (TopologicalSpace.dim Y.over.left) (TopologicalSpace.dim Y'.over.left) hdim
    (canonicalPoincarePairing Y).1 (canonicalPoincarePairing Y').1
    (poincare_pairing (TopologicalSpace.dim Y.over.left) Y.over).choose_spec.1
    (poincare_pairing (TopologicalSpace.dim Y'.over.left) Y'.over).choose_spec.1

end HodgeAtoms
