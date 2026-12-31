module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change_descent

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false

/-- **Base change of an obstruction theory along an étale map to the fibre product.** Let `X' ⟶ B'` lie
over `X ⟶ B` such that `X'` is étale over the fibre product of `X` and `B'`. An obstruction theory of
`X` over `B` pulls back to one of `X'` over `B'`, with the same ranks. -/
theorem RelativePerfectObstructionTheory.exists_etaleBaseChange {X B X' B' : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'} {hX : IsDeligneMumford X}
    (hX' : IsDeligneMumford X') {hB : IsAlgebraicStack B} (hB' : IsAlgebraicStack B')
    (E : RelativePerfectObstructionTheory p hX hB) (g : StackInGroupoids.Hom X' X)
    (b : StackInGroupoids.Hom B' B) (c : Cell(X', B; g.vcomp p, p'.vcomp b))
    (_ : IsRepresentableWith (HoldsViaSome @Etale)
      (show X'.toSchPseudofunctor ⟶ (twoFibreProductStack p b).toSchPseudofunctor from
        twoFibreProductLift.{0, 1} p b g p' c))
    (P : RelativeDmCotangentPresentation p') :
    ∃ E' : RelativePerfectObstructionTheory p' hX' hB', E'.presentation = P ∧
      E.IsBaseChangeCompatible E' g b c ∧ ∀ r₁ r₀ : ℕ, E.HasRanks r₁ r₀ → E'.HasRanks r₁ r₀ := by
  rename_i het
  have hach : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p b g p' c) := het
  have hdesc := relativeDmCotangentDescent_lowDegree_of_lift hX hX' hB hB' g b c hach
    E.presentation P
  obtain ⟨R, hRge, hRle, hRf1, hRf0, compR, hRrank⟩ :=
    RelativePerfectObstructionTheory.exists_pulledBackResolution (hX' := hX') E g
  have hdesc0 : IsIso ((DerivedCategory.homologyFunctor
      (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X'.toSchPseudofunctor))) 0).map
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g b c E.presentation P).val) := hdesc.1
  have hdescm1 : Epi ((DerivedCategory.homologyFunctor
      (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X'.toSchPseudofunctor))) (-1)).map
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g b c E.presentation P).val) := hdesc.2
  have hEmap :
      IsIso ((DerivedCategory.homologyFunctor
          (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X'.toSchPseudofunctor))) 0).map
        ((dmStackDerivedPullback g hX hX').map E.morphism)) ∧
      Epi ((DerivedCategory.homologyFunctor
          (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X'.toSchPseudofunctor))) (-1)).map
        ((dmStackDerivedPullback g hX hX').map E.morphism)) := by
    refine HodgeAtoms.dmStackDerivedPullback_homology_iso_epi g hX hX' E.morphism ?_ ?_
      E.isoH0 E.epiHMinus1
    · haveI : E.resolution.IsStrictlyLE 0 := E.boundedAbove
      haveI : E.resolution.IsLE 0 := inferInstance
      infer_instance
    · exact relativeDmCotangent_isLE E.presentation hX hB
  let φ : DerivedCategory.Q.obj R ⟶ P.cotangentObject hX' hB' :=
    compR.inv ≫ ((dmStackDerivedPullback g hX hX').map E.morphism ≫
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g b c E.presentation P).val)
  have hφ0 :
      IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) 0).map φ) := by
    haveI : IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) 0).map
        ((dmStackDerivedPullback g hX hX').map E.morphism)) := hEmap.1
    haveI : IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) 0).map
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g b c E.presentation P).val) := hdesc0
    dsimp only [φ]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  have hφm1 :
      Epi ((DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) (-1)).map φ) := by
    haveI : Epi ((DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) (-1)).map
        ((dmStackDerivedPullback g hX hX').map E.morphism)) := hEmap.2
    haveI : Epi ((DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) (-1)).map
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g b c E.presentation P).val) := hdescm1
    dsimp only [φ]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  have hcomm : compR.hom ≫ φ =
      (dmStackDerivedPullback g hX hX').map E.morphism ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g b c E.presentation P).val := by
    dsimp only [φ]
    rw [Iso.hom_inv_id_assoc]
  let E' : RelativePerfectObstructionTheory p' hX' hB' :=
    { presentation := P
      resolution := R
      boundedBelow := hRge
      boundedAbove := hRle
      finiteLocallyFreeMinusOne := hRf1
      finiteLocallyFreeZero := hRf0
      morphism := φ
      isoH0 := hφ0
      epiHMinus1 := hφm1 }
  refine ⟨E', rfl, ⟨compR, ?_⟩, ?_⟩
  · exact hcomm
  · intro r₁ r₀ hr
    exact hRrank r₁ r₀ hr

end HodgeAtoms.Stack
