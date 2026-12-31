module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
public import Mathlib.CategoryTheory.Abelian.RightDerived
import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.k_injective.api
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
import StacksFrontier.Algebra.Homology.QuasiIsoSingleLeftExact
import StacksFrontier.AlgebraicGeometry.Modules.ZariskiRingedToposHomModules
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.CohomologyOfModules
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

public section

open CategoryTheory AlgebraicGeometry Limits

namespace AlgebraicGeometry.Scheme.Modules

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

/-- If the higher direct images of a module vanish, then the pushforward of the module, placed in
degree zero, computes its right derived pushforward. -/
theorem isIso_rightDerivedPushforwardUnit_app_single {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules)
    (hvan : ∀ i : ℕ, 0 < i → IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj M)) :
    IsIso ((Scheme.Modules.rightDerivedPushforwardUnit f).app
      ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj M)) := by
  let KX : CochainComplex X.Modules ℤ :=
    (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj M
  let QY : CochainComplex Y.Modules ℤ ⥤ DerivedCategory Y.Modules :=
    DerivedCategory.Q (C := Y.Modules)
  let QX : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules :=
    DerivedCategory.Q (C := X.Modules)
  let G := Functor.mapHomologicalComplex (Scheme.Modules.pushforward f) (ComplexShape.up ℤ)
  let R := Stacks.Duality.derivedPushforward f
  let β := Scheme.Modules.rightDerivedPushforwardUnit f
  have hlim : PreservesFiniteLimits (Scheme.Modules.pushforward f) := by
    have hall : PreservesLimitsOfSize.{0, 0} (Scheme.Modules.pushforward f) :=
      (Scheme.Modules.pullbackPushforwardAdjunction f).rightAdjoint_preservesLimits
    exact PreservesLimitsOfSize0.preservesFiniteLimits _
  have hQ : QX.obj KX = (DerivedCategory.singleFunctor X.Modules 0).obj M :=
    DerivedCategory.Q_obj_single_obj _ _ _
  have hZsrcOf : ∀ q : ℤ, q ≠ 0 → Limits.IsZero
      ((DerivedCategory.homologyFunctor Y.Modules q).obj (QY.obj (G.obj KX))) := by
    intro q hq
    have hX2 : Limits.IsZero ((G.obj KX).X q) := by
      change Limits.IsZero ((Scheme.Modules.pushforward f).obj (KX.X q))
      exact (Scheme.Modules.pushforward f).map_isZero
        (HomologicalComplex.isZero_single_obj_X (c := ComplexShape.up ℤ) 0 M q hq)
    have hH : Limits.IsZero ((G.obj KX).homology q) :=
      ShortComplex.isZero_homology_of_isZero_X₂ ((G.obj KX).sc q) hX2
    exact Limits.IsZero.of_iso hH
      ((DerivedCategory.homologyFunctorFactors Y.Modules q).app (G.obj KX))
  have hβ : IsIso (β.app KX) := by
    rw [DerivedCategory.isIso_iff]
    intro q
    rcases lt_trichotomy q 0 with hj | hj | hj
    · have hZtgt : Limits.IsZero ((DerivedCategory.homologyFunctor Y.Modules q).obj
          (R.obj (QX.obj KX))) := by
        rw [hQ]
        exact Stacks.Duality.isZero_homology_derivedPushforward_of_neg f M q hj
      have hX0 := hZsrcOf q (ne_of_lt hj)
      exact ⟨⟨0, hX0.eq_of_src _ _, hZtgt.eq_of_src _ _⟩⟩
    · subst hj
      have : EnoughInjectives X.Modules :=
        Stacks.Cohomology.SiteModules.moduleSheavesEnoughInjectives X.ringCatSheaf
      obtain ⟨L, i, hi, hLinj, hLst⟩ :=
        CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective KX 0
      have := hLst
      have := hLinj
      have hKinj : L.IsKInjective := CochainComplex.isKInjective_of_injective L 0
      have := hKinj
      have hQL : IsIso (QX.map i) := inferInstance
      have hβL : IsIso (β.app L) := by
        exact Scheme.Modules.isIso_rightDerivedPushforwardUnit_app_of_isKInjective f L
      have := hβL
      have hnat_i := β.naturality i
      rw [Functor.comp_map, Functor.comp_map] at hnat_i
      have hqi : QuasiIsoAt (G.map i) 0 :=
        Stacks.LeftExactHomology.quasiIsoAt_zero_map_of_preservesFiniteLimits
          (Scheme.Modules.pushforward f) i
      have hH : IsIso (HomologicalComplex.homologyMap (G.map i) 0) :=
        (quasiIsoAt_iff_isIso_homologyMap _ _).mp hqi
      have hfac := DerivedCategory.homologyFunctorFactors_hom_naturality (G.map i) 0
      have hB : IsIso ((DerivedCategory.homologyFunctor Y.Modules 0).map
          (QY.map (G.map i))) := by
        have hcomp : IsIso
            ((DerivedCategory.homologyFunctor Y.Modules 0).map (QY.map (G.map i)) ≫
              (DerivedCategory.homologyFunctorFactors Y.Modules 0).hom.app (G.obj L)) := by
          rw [hfac]
          infer_instance
        have := hcomp
        have : IsIso ((DerivedCategory.homologyFunctorFactors Y.Modules 0).hom.app (G.obj L)) :=
          inferInstance
        exact IsIso.of_isIso_comp_right
          ((DerivedCategory.homologyFunctor Y.Modules 0).map (QY.map (G.map i)))
          ((DerivedCategory.homologyFunctorFactors Y.Modules 0).hom.app (G.obj L))
      have hHnat := congrArg ((DerivedCategory.homologyFunctor Y.Modules 0).map) hnat_i
      simp only [Functor.map_comp] at hHnat
      have hA : IsIso ((DerivedCategory.homologyFunctor Y.Modules 0).map
          (R.map (QX.map i))) := by
        let := hQL
        infer_instance
      have := hB
      have := hβL
      have h2 : IsIso ((DerivedCategory.homologyFunctor Y.Modules 0).map (β.app KX) ≫
          (DerivedCategory.homologyFunctor Y.Modules 0).map
            (R.map (QX.map i))) := by
        rw [← hHnat]
        infer_instance
      have := hQL
      have := h2
      exact IsIso.of_isIso_comp_right
        ((DerivedCategory.homologyFunctor Y.Modules 0).map (β.app KX))
        ((DerivedCategory.homologyFunctor Y.Modules 0).map (R.map (QX.map i)))
    · obtain ⟨p, rfl, hp⟩ : ∃ p : ℕ, q = (p : ℤ) ∧ 0 < p := ⟨q.toNat, by omega, by omega⟩
      obtain ⟨e⟩ :=
        Stacks.Duality.nonempty_homology_derivedPushforward_iso_rightDerived f M p
      have hZtgt : Limits.IsZero
          ((DerivedCategory.homologyFunctor Y.Modules (p : ℤ)).obj
            (R.obj (QX.obj KX))) := by
        rw [hQ]
        exact Limits.IsZero.of_iso (hvan p hp) e
      have hX0 := hZsrcOf (p : ℤ) (by omega)
      exact ⟨⟨0, hX0.eq_of_src _ _, hZtgt.eq_of_src _ _⟩⟩
  exact hβ

end AlgebraicGeometry.Scheme.Modules
