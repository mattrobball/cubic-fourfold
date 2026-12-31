module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf


/-- The identity comparison `totalPullbackIdentityComparison R` is compatible with the counit of
the total left derived pullback of the identity morphism: on the image of a cochain complex `X`,
it equals the counit followed by the image in the derived category of the ordinary identity
comparison of `modulePullback_coherence`. -/
theorem totalPullbackIdentityComparison_counit
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [(modulePullback R R (RingedToposMorphism.id R)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    (Functor.totalLeftDerivedCounit
        ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
        ((HomotopyCategory.quotient _ _).obj X) ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
        ((NatIso.mapHomologicalComplex (modulePullbackIdIso R)
          (ComplexShape.up ℤ)).hom.app X ≫
          (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app X)) =
      (totalPullbackIdentityComparison R).hom.app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) :=
  (ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec.choose_spec.choose_spec.1 R X

/-- Uniqueness of the identity comparison: every natural isomorphism `L(id_R)^* ≅ 𝟭 _`
compatible with the counit of the total left derived pullback and the ordinary identity
comparison of `modulePullback_coherence` (as in `totalPullbackIdentityComparison_counit`)
equals `totalPullbackIdentityComparison R`. Thus the comparison does not depend on the witness
chosen from `ringedToposTotalLeftPullback_coherence`. -/
theorem totalPullbackIdentityComparison_unique
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [(modulePullback R R (RingedToposMorphism.id R)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (e : Functor.totalLeftDerived
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ≅ 𝟭 _)
    (he : ∀ (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
      (Functor.totalLeftDerivedCounit
          ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj X) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
          ((NatIso.mapHomologicalComplex (modulePullbackIdIso R)
            (ComplexShape.up ℤ)).hom.app X ≫
            (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app X)) =
        e.hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X))) :
    e = totalPullbackIdentityComparison R := by
  let c := ComplexShape.up ℤ
  let q := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) c
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c
  let Fid := (modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory c ⋙
    DerivedCategory.Qh
  let Lid := Functor.totalLeftDerived Fid DerivedCategory.Qh W
  let εid := Functor.totalLeftDerivedCounit Fid DerivedCategory.Qh W
  let τ : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      Fid.obj (q.obj X) ≅ DerivedCategory.Qh.obj (q.obj X) :=
    fun X => DerivedCategory.Qh.mapIso (q.mapIso
      ((NatIso.mapHomologicalComplex (modulePullbackIdIso R) c).app X ≪≫
        (Functor.mapHomologicalComplexIdIso _ c).app X))
  refine derivedPullback_iso_eq_of_counit
    (F₁ := Fid) (F₂ := DerivedCategory.Qh) (L₁ := Lid) (G := 𝟭 _)
    εid e (totalPullbackIdentityComparison R)
    (fun X => 𝟙 (DerivedCategory.Qh.obj (q.obj X))) τ
    (fun X => (Category.comp_id _).trans (he X).symm)
    (fun X => (Category.comp_id _).trans (totalPullbackIdentityComparison_counit R X).symm)

end CategoryTheory.Sheaf
