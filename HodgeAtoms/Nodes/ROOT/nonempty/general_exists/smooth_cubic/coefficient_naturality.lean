module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficients
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api

public section

open CategoryTheory

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- Pullback along a continuous map commutes with the identification of lifted coefficients. -/
theorem singularCohomologyULiftEquiv_map (k : Type) [CommRing k] {X Y : TopCat.{0}} (g : X ⟶ Y)
    (n : ℕ) (w : Y.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
      (ModuleCat.of k (ULift.{0} k)) n) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) g n).hom
        (singularCohomologyULiftEquiv k Y n w) =
      singularCohomologyULiftEquiv k X n
        ((TopCat.singularCohomologyMap (R := ModuleCat.of k (ULift.{0} k)) (k := k)
            (M := ModuleCat.of k (ULift.{0} k)) g n).hom w) := by
  rw [singularCohomologyULiftEquiv_apply, singularCohomologyULiftEquiv_apply]
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((singularCochainULiftIso_naturality k g).2 n)) w
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact h.symm

/-- The map on singular cohomology given by a homomorphism of coefficient rings commutes with
pullback along a continuous map. -/
@[blueprint "nl_coefficient_map_natural"]
theorem singularCohomologyMap_coefficientMap {k k' : Type} [CommRing k] [CommRing k']
    (ψ : k →+* k') {X Y : TopCat.{0}} (g : X ⟶ Y) (n : ℕ)
    (a : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of k' k') (k := k') (M := ModuleCat.of k' k')
        g n).hom (coefficientMap ψ Y n a) =
      coefficientMap ψ X n ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) g n).hom a) := by
  refine (congrArg _ (coefficientMap_apply ψ Y n a)).trans
    ((singularCohomologyULiftEquiv_map k' g n _).trans
      (Eq.trans ?_ (coefficientMap_apply ψ X n _).symm))
  refine congrArg (singularCohomologyULiftEquiv k' X n) ?_
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((singularCoefficientChange_naturality ψ g).2 n)) ((singularCohomologyULiftEquiv k Y n).symm a)
  have h2 : (singularCohomologyULiftEquiv k X n).symm
      ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) g n).hom a) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of k (ULift.{0} k)) (k := k)
        (M := ModuleCat.of k (ULift.{0} k)) g n).hom
          ((singularCohomologyULiftEquiv k Y n).symm a) := by
    apply (singularCohomologyULiftEquiv k X n).injective
    rw [LinearEquiv.apply_symm_apply, ← singularCohomologyULiftEquiv_map,
      LinearEquiv.apply_symm_apply]
  exact Eq.trans h1.symm (congrArg (fun z => (singularCoefficientChange ψ X).1.2 n z) h2.symm)

end HodgeAtoms
