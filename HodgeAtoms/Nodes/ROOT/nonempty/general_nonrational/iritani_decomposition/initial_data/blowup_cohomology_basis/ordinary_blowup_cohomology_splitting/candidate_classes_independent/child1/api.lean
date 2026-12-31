module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import Mathlib.Analysis.CStarAlgebra.Classes

public section

noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Below the source dimension, the degree-two Betti Gysin map is the nonnegative
oriented Gysin map, transported along the cochain comparison at each end. -/
theorem bettiOrientedGysinPushforward_pos
    (d x : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (hx : x = d + 2) (m : ℕ) (_hm : m ≤ d)
    (hshift : m + x = (m + 2) + d)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) :
    let eD := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
        m).mapIso (bettiHcCochainIso ℂ (TopCat.of D))).toLinearEquiv
    let eX := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
        (m + 2)).mapIso (bettiHcCochainIso ℂ (TopCat.of X))).toLinearEquiv
    eX (bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) hshift α) =
      complexOrientedGysinPushforwardNat ℂ d x D X oD oX j m (m + 2) hshift (eD α) := by
  intro eD eX
  subst hx
  have hsub : (m : ℤ) - ((d : ℤ) - ((d + 2 : ℕ) : ℤ)) = ((m + 2 : ℕ) : ℤ) := by omega
  simp only [bettiOrientedGysinPushforward]
  dsimp only [eD, eX]
  erw [LinearEquiv.apply_symm_apply]
  rw [complexOrientedGysinPushforward]
  simp only [dite_eq_left (show 0 ≤ (m : ℤ) by omega),
    dite_eq_left (show 0 ≤ (m : ℤ) - ((d : ℤ) - ((d + 2 : ℕ) : ℤ)) by omega),
    hsub, Int.toNat_natCast, LinearMap.comp_apply, ← ModuleCat.comp_apply, eqToHom_trans,
    eqToHom_refl, ModuleCat.id_apply]
  have ht1 : ((m : ℤ) - ((d : ℤ) - ((d + 2 : ℕ) : ℤ))).toNat = m + 2 := by
    rw [hsub]
    exact Int.toNat_natCast _
  have htransport (t₁ : ℕ) (h₁ : t₁ = m + 2) (hs : m + (d + 2) = t₁ + d)
      (hcast : Cohomology ℂ (TopCat.of X) t₁ = Cohomology ℂ (TopCat.of X) (m + 2))
      (β : Cohomology ℂ (TopCat.of D) m) (ht : m + (d + 2) = (m + 2) + d) :
      (eqToHom hcast).hom
          (complexOrientedGysinPushforwardNat ℂ d (d + 2) D X oD oX j m t₁ hs β) =
        complexOrientedGysinPushforwardNat ℂ d (d + 2) D X oD oX j m (m + 2) ht β := by
    subst h₁
    simp only [eqToHom_refl, ModuleCat.id_apply]
  exact htransport _ ht1 _ _ (eD α) _

/-- For arbitrary coefficient ring and arbitrary nonnegative degrees related by
the dimension shift, the Betti oriented Gysin pushforward is the
nonnegative oriented Gysin pushforward, transported along the cochain
comparison at each end. -/
theorem bettiOrientedGysinPushforward_eq_nat
    (K : Type) [CommRing K] (d x : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (m t : ℕ) (hshift : m + x = t + d)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m) :
    let eD := ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ)
        m).mapIso (bettiHcCochainIso K (TopCat.of D))).toLinearEquiv
    let eX := ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ)
        t).mapIso (bettiHcCochainIso K (TopCat.of X))).toLinearEquiv
    eX (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α) =
      complexOrientedGysinPushforwardNat K d x D X oD oX j m t hshift (eD α) := by
  intro eD eX
  dsimp only [bettiOrientedGysinPushforward]
  change eX (eX.symm _) = _
  rw [eX.apply_symm_apply]
  have hm0 : 0 ≤ (m : ℤ) := by omega
  have ht0 : 0 ≤ (m : ℤ) - ((d : ℤ) - (x : ℤ)) := by omega
  have hcog := complexOrientedGysinPushforward_nonneg K d x D X oD oX j m hm0 ht0
  rw [hcog]
  simp only [LinearMap.comp_apply]
  have hsrc : ∀ (x0 : Cohomology K (TopCat.of D) m),
      (@eqToHom (ModuleCat K) _ _ _ (dite_eq_left hm0)).hom
        ((@eqToHom (ModuleCat K) _ _ _
          (by simp [hm0] : (if _hm : 0 ≤ (m : ℤ) then
            Cohomology K (TopCat.of D) (m : ℤ).toNat else ModuleCat.of K PUnit) =
            Cohomology K (TopCat.of D) m).symm).hom x0) = x0 := by
    intro x0
    rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
    rfl
  have hteq :
      (if ht : 0 ≤ (m : ℤ) - ((d : ℤ) - (x : ℤ)) then
        Cohomology K (TopCat.of X) ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat
      else ModuleCat.of K PUnit) =
        Cohomology K (TopCat.of X) ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat :=
    dite_eq_left ht0
  have htgt : ∀ (y : Cohomology K (TopCat.of X) ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat),
      (@eqToHom (ModuleCat K) _ _ _ hteq).hom
        ((@eqToHom (ModuleCat K) _ _ _ hteq.symm).hom y) = y := by
    intro y
    rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
    rfl
  rw [hsrc, htgt]
  have hnat_eq : ∀ (t' : ℕ) (ht' : t' = t) (hsh' : m + x = t' + d),
      (@eqToHom (ModuleCat K) _ _ _
        (congrArg (fun n => Cohomology K (TopCat.of X) n) ht')).hom
        (complexOrientedGysinPushforwardNat K d x D X oD oX j m t' hsh' (eD α)) =
        complexOrientedGysinPushforwardNat K d x D X oD oX j m t hshift (eD α) := by
    intro t' ht' hsh'
    subst ht'
    simp
  exact hnat_eq ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat (by omega) (by omega)

end HodgeAtoms
