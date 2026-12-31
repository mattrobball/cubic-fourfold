module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
import TauCeti.AlgebraicTopology.Singular.Reduced
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra

public section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace HodgeAtoms

/-- Detect the pushforward by capping once more with a class from the base. -/
theorem pushCapNeZeroOfTopSpanning {D Z : TopCat.{0}} (π : D ⟶ Z)
    (n m t : ℕ) (h : m + t = n) (x : D)
    (μ : ((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj D)
    (hμ : Function.Surjective (D.singularCapLinearMap ℚ (show n + 0 = n by rfl) μ))
    (u : D.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m)
    (hspan : ∀ η : D.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n,
      ∃ a : Z.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) t,
        (DirectSum.of (fun j => (D.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) n η : OrdinaryCohomologyRing D ℚ) =
          (DirectSum.of (fun j => (D.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) m u : OrdinaryCohomologyRing D ℚ) *
            DirectSum.of (fun j => (D.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) t ((TopCat.singularCohomologyMap π t).hom a)) :
    (((singularHomologyFunctor (ModuleCat ℚ) t).obj (ModuleCat.of ℚ ℚ)).map π).hom
      (D.singularCapLinearMap ℚ h μ u) ≠ 0 := by
  subst n
  letI : ∀ J : Type, CategoryTheory.Limits.PreservesColimitsOfShape (CategoryTheory.Discrete J)
      (MonoidalCategory.tensorLeft (MonoidalCategoryStruct.tensorUnit (ModuleCat.{0} ℚ))) :=
    fun _ => CategoryTheory.Limits.preservesColimitsOfShape_of_natIso
      (MonoidalCategory.leftUnitorNatIso (ModuleCat.{0} ℚ)).symm
  let R := 𝟙_ (ModuleCat.{0} ℚ)
  obtain ⟨η, hη⟩ := hμ ((TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) x).hom (1 : ℚ))
  obtain ⟨a, ha⟩ := hspan η
  rw [(singularCohomologyCupAlgebra D ℚ).1] at ha
  have he := DirectSum.of_injective (m + t) ha
  let b := (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
    (M := ModuleCat.of ℚ ℚ) π t).hom a
  let v := D.singularCapLinearMap ℚ (show m + t = m + t from rfl) μ u
  have hcap : (D.singularCap ℚ (λ_ R).inv (λ_ R).hom t 0 t rfl b).hom v =
      (TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) x).hom (1 : ℚ) := by
    rw [← hη, he, TopCat.singularCapLinearMap_apply]
    dsimp only [v]
    rw [TopCat.singularCapLinearMap_apply]
    have hassoc := TopCat.singularCap_assoc (X := D) (k := ℚ)
      (show m + t = m + t from rfl) (show t + 0 = t from rfl) u b
    rw [← MonoidalCategory.unitors_equal] at hassoc
    exact ConcreteCategory.congr_hom hassoc μ
  intro hz
  have hnat :
      (((singularHomologyFunctor (ModuleCat ℚ) 0).obj R).map π).hom
        ((D.singularCap ℚ (λ_ R).inv (λ_ R).hom t 0 t rfl b).hom v) =
      (Z.singularCap ℚ (λ_ R).inv (λ_ R).hom t 0 t rfl a).hom
        ((((singularHomologyFunctor (ModuleCat ℚ) t).obj R).map π).hom v) :=
    ConcreteCategory.congr_hom
      (TopCat.singularCap_naturality π ℚ (λ_ R).inv (λ_ R).hom t 0 t rfl a) v
  change (((singularHomologyFunctor (ModuleCat ℚ) t).obj R).map π).hom v = 0 at hz
  rw [hcap, hz, map_zero] at hnat
  have hpt : (((singularHomologyFunctor (ModuleCat ℚ) 0).obj R).map π).hom
      ((TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) x).hom (1 : ℚ)) =
      (TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) (π x)).hom (1 : ℚ) :=
    ConcreteCategory.congr_hom
      (TauCeti.singularHomology₀Section_naturality (ModuleCat.of ℚ ℚ) π x) (1 : ℚ)
  exact TauCeti.singularHomology₀Section_apply_ne_zero ℚ Z (ModuleCat.of ℚ ℚ)
    (π x) 1 one_ne_zero (hpt.symm.trans hnat)

end HodgeAtoms
