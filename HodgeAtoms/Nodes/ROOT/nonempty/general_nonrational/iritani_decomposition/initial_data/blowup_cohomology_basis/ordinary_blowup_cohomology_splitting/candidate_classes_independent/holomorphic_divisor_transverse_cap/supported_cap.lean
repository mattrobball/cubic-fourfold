module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.cap_cup

public section

open AlgebraicTopology CategoryTheory MonoidalCategory

universe w

namespace HodgeAtoms

variable {K : Type w} [CommRing K]

/-- **Cap product with a class supported on a tube.** Let `t` be a map of pairs from a tube with
projection `π` to `B`, homotopic to `π` followed by `e`. If a relative class `Φ` pulls back to
`π^*ψ ⌣ u`, then capping its absolute image with `μ` is the pushforward along `e` of
`ψ ⌢ π_*(u ⌢ z)`, where `z` is the class of the tube which corresponds to `μ`. -/
theorem singularCap_of_tube {Q P : TopPair.{w}} {B : TopCat.{w}} (t : Q ⟶ P) (π : Q.fst ⟶ B)
    (e : B ⟶ P.fst) (he : (TopPair.Hom.fst t).hom.Homotopic (π ≫ e).hom)
    {n r q s q' m : ℕ} (hn : Even n) (h₀ : r + n = s) (h₁ : s + q = m) (h₂ : n + q' = m)
    (h₃ : r + q = q')
    (u : Q.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n)
    (z : (Q.singularHomology (𝟙_ (ModuleCat.{w} K)) m : ModuleCat.{w} K))
    (μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) m).obj (𝟙_ _)).obj P.fst)
    (hz : TopPair.singularHomologyMap t (𝟙_ (ModuleCat.{w} K)) m z =
      P.singularHomologyπ (𝟙_ (ModuleCat.{w} K)) m μ)
    (ψ : B.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) r)
    (Φ : P.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) s)
    (hΦ : TopPair.singularCohomologyMap t s Φ =
      Q.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ (𝟙_ (ModuleCat.{w} K))).hom
        r n s h₀ (TopCat.singularCohomologyMap π r ψ) u) :
    P.fst.singularCap K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom s q m h₁
        (P.singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) s Φ) μ =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q).obj (𝟙_ _)).map e
        (B.singularCap K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom
          r q q' h₃ ψ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q').obj (𝟙_ _)).map π
            (Q.singularCap K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom
              n q' m h₂ u z))) := by
  have hS := ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic (𝟙_ (ModuleCat.{w} K)) q he
  rw [TopCat.ofHom_hom, TopCat.ofHom_hom, Functor.map_comp] at hS
  rw [TopPair.singularCap_singularCohomologyπ]
  change P.singularCap K _ _ s q m h₁ Φ (P.singularHomologyπ (𝟙_ (ModuleCat.{w} K)) m μ) = _
  rw [← hz]
  have h := congrArg (fun f => f.hom z) (TopPair.singularCap_naturality t K
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom s q m h₁ Φ)
  rw [hS, hΦ] at h
  exact h.symm.trans (congrArg _ (map_singularCap_singularCup Q π hn h₀ h₁ h₂ h₃ u ψ z))

/-- **Pullback of a class supported on a tube.** If `F` maps one tube to another through `G`, the
projections commute with `a` up to homotopy and `G^*u' = u`, then the class with tube restriction
`π'^*ψ ⌣ u'` pulls back to the one with tube restriction `π^*a^*ψ ⌣ u`. -/
theorem singularCohomologyMap_of_tube {Q P Q' P' : TopPair.{w}} {B B' : TopCat.{w}}
    (t : Q ⟶ P) (t' : Q' ⟶ P') (F : P ⟶ P') (G : Q ⟶ Q') (hG : t ≫ F = G ≫ t')
    (π : Q.fst ⟶ B) (π' : Q'.fst ⟶ B') (a : B ⟶ B')
    (hπ : (TopPair.Hom.fst G ≫ π').hom.Homotopic (π ≫ a).hom)
    {n r s : ℕ} (h₀ : r + n = s)
    (u : Q.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n)
    (u' : Q'.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n)
    (hu : TopPair.singularCohomologyMap G n u' = u)
    (ψ : B'.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) r)
    (Φ : P'.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) s)
    (hΦ : TopPair.singularCohomologyMap t' s Φ =
      Q'.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ (𝟙_ (ModuleCat.{w} K))).hom
        r n s h₀ (TopCat.singularCohomologyMap π' r ψ) u') :
    TopPair.singularCohomologyMap t s (TopPair.singularCohomologyMap F s Φ) =
      Q.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ (𝟙_ (ModuleCat.{w} K))).hom
        r n s h₀ (TopCat.singularCohomologyMap π r (TopCat.singularCohomologyMap a r ψ)) u := by
  rw [← TopPair.singularCohomologyMap_comp_apply, hG, TopPair.singularCohomologyMap_comp_apply,
    hΦ, ← TopPair.singularCup_naturality, hu]
  congr 2
  exact (TopCat.singularCohomologyMap_comp_apply _ _ r ψ).symm.trans
    ((congrArg (fun f => f.hom ψ)
      (TopCat.Homotopy.congr_singularCohomologyMap hπ.some (𝟙_ (ModuleCat.{w} K)) K
        (𝟙_ (ModuleCat.{w} K)) r)).trans
      (TopCat.singularCohomologyMap_comp_apply _ _ r ψ))

end HodgeAtoms
