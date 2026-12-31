module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.exact_pullback_cochain_comparison
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.DerivedAdjunction
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- The comparison with degree-`n` cohomology agrees on cochains with the canonical
derived pullback comparison and the isomorphism for ordinary pullback preserving
homology. -/
@[blueprint "derived_pullback_homology_comparison"]
def IsDerivedPullbackHomologyComparison (g : Sheaf.RingedToposMorphism R S) (n : ℤ)
    (i : DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) n ⋙ Sheaf.modulePullback R S g ≅
      Sheaf.ringedToposTotalLeftPullback R S g ⋙ DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n) :
    Prop :=
  let F := Sheaf.modulePullback R S g
  letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S g).choose
  ∃ h : F.PreservesHomology,
    letI := h
    ∀ A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      let comparison := (Sheaf.ringedToposPullbackCochainComparison R S g).app A
      let A' := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A
      i.hom.app (DerivedCategory.Q.obj A) ≫
          (DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).map comparison ≫
          (DerivedCategory.homologyFunctorFactors (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app A' =
        F.map ((DerivedCategory.homologyFunctorFactors (SheafOfModules.{w} (ringCatSheaf R)) n).hom.app A) ≫
          ((A.sc n).mapHomologyIso F).inv

/-- For a ringed-topos morphism whose module pullback preserves finite limits and
colimits, the total left derived pullback computes degree-`n` cohomology by first
deriving module pullback on cochains and then taking homology: there is a natural
isomorphism between `homologyFunctor R n ⋙ modulePullback` and
`ringedToposTotalLeftPullback ⋙ homologyFunctor S n`, given by the comparison of
cohomology for the exact functor `modulePullback` precomposed with the canonical
isomorphism from the exact extension of the module pullback to the total left derived
pullback. -/
theorem exact_pullback_homology_comparison
    (φ : Sheaf.RingedToposMorphism R S)
    [Limits.PreservesFiniteLimits (Sheaf.modulePullback R S φ)]
    [Limits.PreservesFiniteColimits (Sheaf.modulePullback R S φ)]
    (n : ℤ) :
    ∃ i : DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) n ⋙
        Sheaf.modulePullback R S φ ≅
      Sheaf.ringedToposTotalLeftPullback R S φ ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n,
      IsDerivedPullbackHomologyComparison φ n i := by
  have hAdd : (Sheaf.modulePullback R S φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  letI : (Sheaf.modulePullback R S φ).Additive := hAdd
  letI hHasLD : ((Sheaf.modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    ((Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec).2
  have hLD : (Sheaf.modulePullback R S φ).mapDerivedCategory.IsLeftDerivedFunctor
      (Sheaf.modulePullback R S φ).mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    Stacks.DerivedFunctor.isLeftDerivedFunctor_mapDerivedCategory
      (Sheaf.modulePullback R S φ)
  have hIso : IsIso (Functor.leftDerivedLift
      (((Sheaf.modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh).totalLeftDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)))
      (Functor.totalLeftDerivedCounit _ _ _)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))
      (Sheaf.modulePullback R S φ).mapDerivedCategory
      (Sheaf.modulePullback R S φ).mapDerivedCategoryFactorsh.hom) :=
    (Functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift _
      (Functor.totalLeftDerivedCounit _ _ _) _
      (Sheaf.modulePullback R S φ).mapDerivedCategory
      (Sheaf.modulePullback R S φ).mapDerivedCategoryFactorsh.hom).mp hLD
  obtain ⟨ginv, hg1, hg2⟩ := hIso.out
  let e : (Sheaf.modulePullback R S φ).mapDerivedCategory ≅
      Sheaf.ringedToposTotalLeftPullback R S φ :=
    { hom := Functor.leftDerivedLift
        (((Sheaf.modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).totalLeftDerived DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
            (ComplexShape.up ℤ)))
        (Functor.totalLeftDerivedCounit _ _ _)
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ))
        (Sheaf.modulePullback R S φ).mapDerivedCategory
        (Sheaf.modulePullback R S φ).mapDerivedCategoryFactorsh.hom
      inv := ginv
      hom_inv_id := hg1
      inv_hom_id := hg2 }
  have he : e.hom = Functor.leftDerivedLift
      (((Sheaf.modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh).totalLeftDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)))
      (Functor.totalLeftDerivedCounit _ _ _)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))
      (Sheaf.modulePullback R S φ).mapDerivedCategory
      (Sheaf.modulePullback R S φ).mapDerivedCategoryFactorsh.hom := rfl
  let eH := (Sheaf.modulePullback R S φ).mapDerivedCategoryCompHomologyFunctorIso n
  let H_S := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n
  refine ⟨eH.symm ≪≫ Functor.isoWhiskerRight e H_S, ?_⟩
  show ∃ h : (Sheaf.modulePullback R S φ).PreservesHomology,
    ∀ A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      (eH.symm ≪≫ Functor.isoWhiskerRight e H_S).hom.app (DerivedCategory.Q.obj A) ≫
          (DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).map
            ((Sheaf.ringedToposPullbackCochainComparison R S φ).app A) ≫
          (DerivedCategory.homologyFunctorFactors
            (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app
            (((Sheaf.modulePullback R S φ).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj A) =
        (Sheaf.modulePullback R S φ).map
            ((DerivedCategory.homologyFunctorFactors
              (SheafOfModules.{w} (ringCatSheaf R)) n).hom.app A) ≫
          ((A.sc n).mapHomologyIso
            (Sheaf.modulePullback R S φ)).inv
  refine ⟨inferInstance, fun A => ?_⟩
  have hee : e.hom.app (DerivedCategory.Q.obj A) ≫
      (Sheaf.ringedToposPullbackCochainComparison R S φ).app A =
      (Sheaf.modulePullback R S φ).mapDerivedCategoryFactors.hom.app A := by
    rw [he, Sheaf.ringedToposPullbackCochainComparison_app]
    exact exactFunctor_leftDerivedLift_counit
      (Sheaf.modulePullback R S φ) A
  have key1 : eH.inv.app (DerivedCategory.Q.obj A) ≫
      H_S.map ((Sheaf.modulePullback R S φ).mapDerivedCategoryFactors.hom.app A) ≫
        (DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app
          (((Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) ≫
      ((A.sc n).mapHomologyIso (Sheaf.modulePullback R S φ)).hom ≫
        (Sheaf.modulePullback R S φ).map
          ((DerivedCategory.homologyFunctorFactors
            (SheafOfModules.{w} (ringCatSheaf R)) n).inv.app A) =
      𝟙 _ := by
    rw [show H_S.map ((Sheaf.modulePullback R S φ).mapDerivedCategoryFactors.hom.app A) ≫
          (DerivedCategory.homologyFunctorFactors
            (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app
            (((Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) ≫
          ((A.sc n).mapHomologyIso (Sheaf.modulePullback R S φ)).hom ≫
            (Sheaf.modulePullback R S φ).map
              ((DerivedCategory.homologyFunctorFactors
                (SheafOfModules.{w} (ringCatSheaf R)) n).inv.app A) =
        eH.hom.app (DerivedCategory.Q.obj A) from
      (Functor.mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj
        (Sheaf.modulePullback R S φ) n A).symm]
    exact Iso.inv_hom_id_app eH (DerivedCategory.Q.obj A)
  have key2 : eH.inv.app (DerivedCategory.Q.obj A) ≫
      H_S.map ((Sheaf.modulePullback R S φ).mapDerivedCategoryFactors.hom.app A) ≫
        (DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app
          (((Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) ≫
      ((A.sc n).mapHomologyIso (Sheaf.modulePullback R S φ)).hom =
      (Sheaf.modulePullback R S φ).map
        ((DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{w} (ringCatSheaf R)) n).hom.app A) := by
    have h := congrArg (· ≫ (Sheaf.modulePullback R S φ).map
        ((DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{w} (ringCatSheaf R)) n).hom.app A)) key1
    simp only [Category.assoc] at h
    rw [show (Sheaf.modulePullback R S φ).map
          ((DerivedCategory.homologyFunctorFactors
            (SheafOfModules.{w} (ringCatSheaf R)) n).inv.app A) ≫
          (Sheaf.modulePullback R S φ).map
            ((DerivedCategory.homologyFunctorFactors
              (SheafOfModules.{w} (ringCatSheaf R)) n).hom.app A) = 𝟙 _ from by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
      exact CategoryTheory.Functor.map_id _ _] at h
    exact h
  have key3 : eH.inv.app (DerivedCategory.Q.obj A) ≫
      H_S.map ((Sheaf.modulePullback R S φ).mapDerivedCategoryFactors.hom.app A) ≫
        (DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app
          (((Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) =
      (Sheaf.modulePullback R S φ).map
        ((DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{w} (ringCatSheaf R)) n).hom.app A) ≫
        ((A.sc n).mapHomologyIso (Sheaf.modulePullback R S φ)).inv := by
    have h := congrArg (· ≫ ((A.sc n).mapHomologyIso
      (Sheaf.modulePullback R S φ)).inv) key2
    simp only [Category.assoc] at h
    rw [Iso.hom_inv_id] at h
    rwa [Category.comp_id] at h
  calc (eH.symm ≪≫ Functor.isoWhiskerRight e H_S).hom.app (DerivedCategory.Q.obj A) ≫
        H_S.map ((Sheaf.ringedToposPullbackCochainComparison R S φ).app A) ≫
          (DerivedCategory.homologyFunctorFactors
            (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app
            (((Sheaf.modulePullback R S φ).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj A)
      = eH.inv.app (DerivedCategory.Q.obj A) ≫
          H_S.map (e.hom.app (DerivedCategory.Q.obj A)) ≫
            H_S.map ((Sheaf.ringedToposPullbackCochainComparison R S φ).app A) ≫
              (DerivedCategory.homologyFunctorFactors
                (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app
                (((Sheaf.modulePullback R S φ).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj A) := rfl
    _ = eH.inv.app (DerivedCategory.Q.obj A) ≫
          H_S.map ((Sheaf.modulePullback R S φ).mapDerivedCategoryFactors.hom.app A) ≫
            (DerivedCategory.homologyFunctorFactors
              (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app
              (((Sheaf.modulePullback R S φ).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj A) := by
        simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, hee]
    _ = (Sheaf.modulePullback R S φ).map
          ((DerivedCategory.homologyFunctorFactors
            (SheafOfModules.{w} (ringCatSheaf R)) n).hom.app A) ≫
          ((A.sc n).mapHomologyIso
            (Sheaf.modulePullback R S φ)).inv := key3

end HodgeAtoms.Stack
