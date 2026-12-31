module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangent_pullback_to_dm_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare.cotangentPullbackToDm_sourceModel

public section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Over a 2-Cartesian square, the cotangent descent comparison is invertible in degree zero
and surjective in degree minus one. -/
theorem relativeDmCotangentDescent_lowDegree
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ h)
    (hcart : HodgeAtoms.IsTwoCartesianWithCell f h g f' e)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f') :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val) := by
  let H := relativeDmCotangentCommonRefinement A A' g h e
  let B := H.choose
  let P := H.choose_spec.1.some
  let Q := H.choose_spec.2.choose
  letI : AlgebraicGeometry.Flat Q.baseMap := H.choose_spec.2.choose_spec.1
  letI : IsIso (Q.cotangentMap hX' hX' hS' hS') :=
    relativeDmCotangentRefinement_isIso Q H.choose_spec.2.choose_spec.2 hX' hS'
  let r : A'.cotangentObject hX' hS' ⟶ B.cotangentObject hX' hS' :=
    (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
      Q.cotangentMap hX' hX' hS' hS'
  letI : IsIso r := by dsimp only [r]; infer_instance
  let k := P.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS'
  have hDref : (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫ r =
      P.cotangentMap hX hX' hS hS' := by
    simpa only [r] using
      relativeDmCotangentDescent_refinement (hX := hX) (hX' := hX')
        (hS := hS) (hS' := hS') (g := g) (h := h) (e := e) (A := A) (A' := A') B P Q
  have hD1 : (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val =
      P.cotangentMap hX hX' hS hS' ≫ inv r := by
    have h := congrArg (fun m => m ≫ inv r) hDref
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using h
  obtain ⟨e₀, he₀⟩ := P.cotangentPullbackToDm_sourceModel hX hX' hS hS'
  have hD_eq : (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val =
      e₀.hom ≫ (k.2 ≫ inv r) := by
    calc
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val
          = P.cotangentMap hX hX' hS hS' ≫ inv r := hD1
      _ = (e₀.hom ≫ k.2) ≫ inv r := by rw [he₀]
      _ = e₀.hom ≫ (k.2 ≫ inv r) := by rw [Category.assoc]
  obtain ⟨-, hk_epi, hk_mono⟩ :=
    cotangentPullbackToDm_homology_epi_mono hcart P hX.isAlgebraicStack hX' hS hS'
  have hk0_iso : IsIso ((DerivedCategory.homologyFunctor _ 0).map k.2) := by
    haveI : Epi ((DerivedCategory.homologyFunctor _ 0).map k.2) := hk_epi 0 (by omega)
    haveI : Mono ((DerivedCategory.homologyFunctor _ 0).map k.2) := hk_mono 0 (by omega)
    exact isIso_of_mono_of_epi _
  have hkm1_epi : Epi ((DerivedCategory.homologyFunctor _ (-1)).map k.2) :=
    hk_epi (-1) (by omega)
  constructor
  · rw [hD_eq, Functor.map_comp, Functor.map_comp]
    haveI : IsIso ((DerivedCategory.homologyFunctor _ 0).map k.2) := hk0_iso
    haveI : IsIso ((DerivedCategory.homologyFunctor _ 0).map (inv r)) := by infer_instance
    haveI : IsIso ((DerivedCategory.homologyFunctor _ 0).map e₀.hom) := by infer_instance
    infer_instance
  · rw [hD_eq, Functor.map_comp, Functor.map_comp]
    haveI : Epi ((DerivedCategory.homologyFunctor _ (-1)).map k.2) := hkm1_epi
    haveI : Epi ((DerivedCategory.homologyFunctor _ (-1)).map (inv r)) := by infer_instance
    haveI : Epi ((DerivedCategory.homologyFunctor _ (-1)).map e₀.hom) := by infer_instance
    infer_instance

/-- Over a 2-Cartesian square, the derived pullback of the obstruction morphism and the
cotangent descent comparison are both invertible in degree zero and surjective in
degree minus one. -/
@[blueprint "relative_obstruction_descent_low_degree"]
theorem RelativePerfectObstructionTheory.descent_lowDegree
    {X B X' B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'}
    (E : RelativePerfectObstructionTheory p hX hB)
    (g : StackInGroupoids.Hom X' X) (i : StackInGroupoids.Hom B' B)
    (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ i)
    (square : TwoCartesianSquare p i) (apex : square.apex = X'.toSchPseudofunctor)
    (first : HEq square.fst g) (second : HEq square.snd p') (comm : HEq square.comm e)
    (P' : RelativeDmCotangentPresentation p') :
    IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) 0).map
      ((dmStackDerivedPullback g hX hX').map E.morphism)) ∧
    Epi ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) (-1)).map
      ((dmStackDerivedPullback g hX hX').map E.morphism)) ∧
    IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) 0).map
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e E.presentation P').val) ∧
    Epi ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) (-1)).map
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e E.presentation P').val) := by
  have hcart : HodgeAtoms.IsTwoCartesianWithCell p i g p' e :=
    HodgeAtoms.IsTwoCartesianWithCell.of_square square apex first second comm
  have hA : IsIso ((DerivedCategory.homologyFunctor _ 0).map
        ((dmStackDerivedPullback g hX hX').map E.morphism)) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map
        ((dmStackDerivedPullback g hX hX').map E.morphism)) := by
    refine HodgeAtoms.dmStackDerivedPullback_homology_iso_epi g hX hX' E.morphism
      ?_ ?_ E.isoH0 E.epiHMinus1
    · haveI : E.resolution.IsStrictlyLE 0 := E.boundedAbove
      haveI : E.resolution.IsLE 0 := inferInstance
      infer_instance
    · exact relativeDmCotangent_isLE E.presentation hX hB
  have hB : IsIso ((DerivedCategory.homologyFunctor _ 0).map
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e E.presentation P').val) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e E.presentation P').val) :=
    relativeDmCotangentDescent_lowDegree (f := p) (f' := p') hX hX' hB hB' g i e hcart
      E.presentation P'
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

end HodgeAtoms.Stack
