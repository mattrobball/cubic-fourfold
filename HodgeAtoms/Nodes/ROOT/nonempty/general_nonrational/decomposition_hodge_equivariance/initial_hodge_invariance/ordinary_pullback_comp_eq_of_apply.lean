module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Pulling back along two continuous maps whose composite is the identity
on the source of the second map returns the original class, degreewise. -/
theorem ordinaryPullback_comp_eq_of_apply {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (g : C(B, A)) (h : ∀ z : B, f (g z) = z)
    (x : OrdinaryCohomologyRing B ℂ) :
    ordinaryCohomologyPullback ℂ g (ordinaryCohomologyPullback ℂ f x) = x := by
  ext d
  have h1 : (ordinaryCohomologyPullback ℂ f x) d =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) d (x d) :=
    HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom f) x d
  have h2 : (ordinaryCohomologyPullback ℂ g (ordinaryCohomologyPullback ℂ f x)) d =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom g) d
        ((ordinaryCohomologyPullback ℂ f x) d) :=
    HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom g)
      (ordinaryCohomologyPullback ℂ f x) d
  rw [h2, h1]
  have htop : TopCat.ofHom g ≫ TopCat.ofHom f = 𝟙 (TopCat.of B) := by
    rw [← TopCat.ofHom_comp]
    congr 1
    ext z
    simp [h z]
  have h3 : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom g ≫ TopCat.ofHom f) d (x d) =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom g) d
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) d (x d)) := by
    rw [TopCat.singularCohomologyMap_comp]
    rfl
  rw [htop, TopCat.singularCohomologyMap_id] at h3
  exact h3.symm

end HodgeAtoms
