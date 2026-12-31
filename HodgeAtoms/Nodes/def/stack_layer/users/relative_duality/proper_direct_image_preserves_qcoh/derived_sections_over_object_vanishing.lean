module

public meta import HodgeAtoms.Blueprint.Attr
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.SectionsOverObjectTruncationEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.TruncationConvergenceUnderBounds
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.derived_direct_image_bound_from_qcoh_bounded_interval
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.OlssonLaszloSituation
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncationTower
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfModuleOverObjectEssentiallySmall

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Cohomology Stacks.Cohomology.Localization.OfEssentiallySmall
open Stacks.Cohomology.OlssonLaszlo.OfEssentiallySmall

namespace HodgeAtoms.Stack

universe w
attribute [local instance] HasDerivedCategory.standard

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} R)] [EnoughInjectives (SheafOfModules.{w} R)]

/-- Derived sections over an object `U` of a complex whose cohomology lies in a class `P`,
is bounded above by `n`, and whose derived section cohomology over `U` vanishes for `P` above
degree `d`, vanish above degree `n + d`, provided the same vanishing holds over a hypercover
class `B`. -/
theorem derivedSectionsOverObject_homology_isZero_of_isLE_and_qcohBound
    (P : ObjectProperty (SheafOfModules.{w} R)) [P.IsClosedUnderIsomorphisms]
    (B : Set C)
    (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{w} U, 𝒰.sieve₀ ∈ J U ∧ ∀ i, 𝒰.X i ∈ B)
    (hvanB : ∀ V ∈ B, ∀ p : ℕ, 0 < p → ∀ F, P F → IsZero (moduleCohomology R V p F))
    (U : C) (d : ℕ)
    (hvanU : ∀ p : ℕ, d < p → ∀ F, P F → IsZero (moduleCohomology R U p F))
    (K : DerivedCategory (SheafOfModules.{w} R))
    [HasProduct fun n : ℕ ↦ (Stacks.DerivedLimit.truncGETower (SheafOfModules.{w} R) K).obj ⟨n⟩]
    (hK : ∀ n : ℤ, P ((DerivedCategory.homologyFunctor _ n).obj K))
    (n : ℤ) (hLE : K.IsLE n) (j : ℤ) (hj : n + d < j) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{w} j).obj
      ((derivedSectionsOverObject J R U).obj K)) := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, 1 - j ≤ (m : ℤ) ∧ (d : ℤ) - j + 1 ≤ (m : ℤ) :=
    ⟨(1 - j).toNat + ((d : ℤ) - j + 1).toNat, by omega, by omega⟩
  have hiso := isIso_homologyMap_derivedSectionsOverObject_truncGEπ J R U P K hK (d : ℤ)
    (fun p hp F hF => hvanU p (by exact_mod_cast hp) F hF)
    (fun L c pr δ hT hc => isIso_to_isDerivedLimit_truncGETower_of_cohomology_vanishing R K 0 le_rfl
      B hB (fun V hV p hp q _ => hvanB V hV p (by exact_mod_cast hp) _ (hK q)) L pr ⟨δ, hT⟩ c hc)
    j m hm1 hm2
  refine IsZero.of_iso ?_ (@asIso _ _ _ _ _ hiso)
  letI := Functor.IsRightDerivedFunctor.commShift (derivedSectionsOverObject J R U)
    (derivedSectionsOverObjectUnit J R U)
    (HomotopyCategory.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ)) ℤ
  haveI : (derivedSectionsOverObject J R U).IsTriangulated :=
    isTriangulated_derivedSectionsOverObject J R U
  haveI := hLE
  refine HodgeAtoms.Stack.derivedDirectImageBoundBoundedInterval_of_singleBound
    (F := derivedSectionsOverObject J R U) (P := P) (d : ℤ) ?_ (-(m : ℤ)) n
    ((DerivedCategory.TStructure.t.truncGE (-(m : ℤ))).obj K) inferInstance inferInstance ?_ j hj
  · intro M hM i hi
    exact isZero_homology_derivedSectionsOverObject_single J R U M (d : ℤ)
      (fun p hp => hvanU p (by exact_mod_cast hp) M hM) 0 i (by omega) (by omega)
  · intro i
    by_cases hi : -(m : ℤ) ≤ i
    · exact P.prop_of_iso (@asIso _ _ _ _ ((DerivedCategory.homologyFunctor _ i).map
        ((DerivedCategory.TStructure.t.truncGEπ (-(m : ℤ))).app K))
        (DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app K hi)) (hK i)
    · have hz := DerivedCategory.isZero_of_isLE K n (n + 1) (by omega)
      have hz' := DerivedCategory.isZero_of_isGE
        ((DerivedCategory.TStructure.t.truncGE (-(m : ℤ))).obj K) (-(m : ℤ)) i (by omega)
      exact P.prop_of_iso (hz.iso hz') (hK (n + 1))

/-- For a K-injective complex `I`, if the derived sections of `I` over `U` have zero
cohomology in degree `j`, the ordinary complex of sections over `U` is exact in degree `j`. -/
theorem exactAt_sectionsOverObject_of_isZero_derivedSectionsOverObject (U : C)
    (I : CochainComplex (SheafOfModules.{w} R) ℤ) [I.IsKInjective] (j : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{w} j).obj
      ((derivedSectionsOverObject J R U).obj (DerivedCategory.Q.obj I)))) :
    (((sectionsOverObject J R U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).ExactAt j := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have hu := Stacks.Cohomology.Localization.derivedUnit_isIsoOnKInjective
    (homotopySectionsOverObject J R U) (derivedSectionsOverObject J R U)
    (derivedSectionsOverObjectUnit J R U) I
  have e : DerivedCategory.Q.obj
      (((sectionsOverObject J R U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      (derivedSectionsOverObject J R U).obj (DerivedCategory.Q.obj I) :=
    ((DerivedCategory.quotientCompQhIso AddCommGrpCat.{w}).app _).symm ≪≫
      @asIso _ _ _ _ _ hu ≪≫
      (derivedSectionsOverObject J R U).mapIso
        ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} R)).app I)
  exact (h.of_iso ((DerivedCategory.homologyFunctor _ j).mapIso e)).of_iso
    ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{w} j).app _).symm

end HodgeAtoms.Stack
