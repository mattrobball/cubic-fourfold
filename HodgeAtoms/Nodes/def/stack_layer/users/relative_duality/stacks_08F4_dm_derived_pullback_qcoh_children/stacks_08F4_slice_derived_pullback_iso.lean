module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import StacksFrontier.Algebra.Homology.DerivedCategory.LeftDerivedOfExactFunctor

public section
namespace HodgeAtoms.Stack

open CategoryTheory Limits

universe w

/-- The total left derived pullback along a slice projection `r`, whose ordinary module
pullback is identified with restriction of modules to the slice, is the functor induced on
derived categories by that exact restriction functor, in the same derived category of
modules over the slice ring. The slice rings `(ringCatSheaf R).over U` and
`ringCatSheaf (R.over U)` are equal by `rfl`; the derived functor induced by restriction
is therefore formed here with codomain modules over `ringCatSheaf (R.over U)` and with
that form's derived-category instance, so it is the same target localization as `Lf*`,
with all instances preserved.
`Lf*` is `totalLeftDerived` of the degreewise module pullback (supplied by the flat
K-flat comparison), and uniqueness of left derived functors for the exact restriction
functor gives the isomorphism. -/
@[blueprint "stacks_08F4_slice_derived_pullback_iso"]
theorem stacks08F4SliceDerivedPullbackIso {C : Type w} [Category.{w} C] [HasPullbacks C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))]
    [hDerS : HasDerivedCategory.{w} (SheafOfModules.{w}
      (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (hr : Sheaf.modulePullback R (R.over U) r ≅
      SheafOfModules.overFunctor.{w} (TauCeti.SheafOfModules.ringCatSheaf R) U)
    [hGadd : (SheafOfModules.overFunctor.{w}
      (TauCeti.SheafOfModules.ringCatSheaf R) U).Additive]
    [hGlim : PreservesFiniteLimits (SheafOfModules.overFunctor.{w}
      (TauCeti.SheafOfModules.ringCatSheaf R) U)]
    [hGcolim : PreservesFiniteColimits (SheafOfModules.overFunctor.{w}
      (TauCeti.SheafOfModules.ringCatSheaf R) U)] :
    Nonempty (Sheaf.ringedToposTotalLeftPullback R (R.over U) r ≅
      @Functor.mapDerivedCategory _ _ _ _
        (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf (R.over U))) _ _ hDerS
        (SheafOfModules.overFunctor.{w} (TauCeti.SheafOfModules.ringCatSheaf R) U)
        hGadd hGlim hGcolim) := by
  letI hAdd : (Sheaf.modulePullback R (R.over U) r).Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R (R.over U) r)
  letI hDerived : ((Sheaf.modulePullback R (R.over U) r).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (Classical.choose_spec
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R (R.over U) r)).2
  have hLF : Sheaf.ringedToposTotalLeftPullback R (R.over U) r =
      @Functor.totalLeftDerived _ _ _ _ _ _
        ((@Functor.mapHomotopyCategory _ _ _ _ _ _ _
            (Sheaf.modulePullback R (R.over U) r) hAdd (ComplexShape.up ℤ)) ⋙
          DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso
          (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R)) (ComplexShape.up ℤ))
        _ hDerived := by
    unfold Sheaf.ringedToposTotalLeftPullback
    apply Functor.totalLeftDerived.congr_simp
    · rfl
    · rfl
    · rfl
  rw [hLF]
  haveI : @Functor.Additive (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))
      (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))
      (inferInstanceAs (Category.{w} (SheafOfModules.{w}
        (TauCeti.SheafOfModules.ringCatSheaf R))))
      (inferInstanceAs (Category.{w} (SheafOfModules.{w}
        (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))))
      (inferInstanceAs (Preadditive (SheafOfModules.{w}
        (TauCeti.SheafOfModules.ringCatSheaf R))))
      (inferInstanceAs (Preadditive (SheafOfModules.{w}
        (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))))
      (SheafOfModules.overFunctor.{w} (TauCeti.SheafOfModules.ringCatSheaf R) U) :=
    hGadd
  haveI : @PreservesFiniteLimits (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))
      (inferInstanceAs (Category.{w} (SheafOfModules.{w}
        (TauCeti.SheafOfModules.ringCatSheaf R))))
      (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))
      (inferInstanceAs (Category.{w} (SheafOfModules.{w}
        (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))))
      (SheafOfModules.overFunctor.{w} (TauCeti.SheafOfModules.ringCatSheaf R) U) :=
    hGlim
  haveI : @PreservesFiniteColimits (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))
      (inferInstanceAs (Category.{w} (SheafOfModules.{w}
        (TauCeti.SheafOfModules.ringCatSheaf R))))
      (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))
      (inferInstanceAs (Category.{w} (SheafOfModules.{w}
        (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))))
      (SheafOfModules.overFunctor.{w} (TauCeti.SheafOfModules.ringCatSheaf R) U) :=
    hGcolim
  exact ⟨Stacks.Homology.leftDerivedIsoMapDerivedCategoryOfIso _ _
    (@Functor.totalLeftDerived _ _ _ _ _ _
      ((@Functor.mapHomotopyCategory _ _ _ _ _ _ _
          (Sheaf.modulePullback R (R.over U) r) hAdd (ComplexShape.up ℤ)) ⋙
        DerivedCategory.Qh)
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso
        (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R)) (ComplexShape.up ℤ))
      _ hDerived)
    (@Functor.totalLeftDerivedCounit _ _ _ _ _ _
      ((@Functor.mapHomotopyCategory _ _ _ _ _ _ _
          (Sheaf.modulePullback R (R.over U) r) hAdd (ComplexShape.up ℤ)) ⋙
        DerivedCategory.Qh)
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso
        (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R)) (ComplexShape.up ℤ))
      _ hDerived)
    hr⟩

end HodgeAtoms.Stack
