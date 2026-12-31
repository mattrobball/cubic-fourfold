module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare.cotangentPullbackToDm_sourceModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

/-- The Čech source model of a composite presentation map is the derived
pullback of the Čech source model of its first factor, compatibly with the
maps to the final cotangent object, when the source stacks are Deligne–Mumford.
Both Čech source models are identified with derived pullbacks of the source cotangent
object by `cotangentPullbackToDm_sourceModel`, and the comparison for the
composite is `cotangentMap_comp` intertwined by `dmDerivedPullbackCompIso`. -/
theorem RelativeDmCotangentPresentationMap.cotangentPullbackToDm_comp_dm
    {X S X' S' X'' S'' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {A'' : RelativeDmCotangentPresentation f''}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h} {e' : g' ≫ f' ≅ f'' ≫ h'}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (P' : RelativeDmCotangentPresentationMap A' A'' g' h' e')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X''))] :
    ∃ iso : (dmStackDerivedPullback g' hX' hX'').obj
        (P.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').1 ≅
        ((P'.comp P).cotangentPullbackToDm hX.isAlgebraicStack hX'' hS hS'').1,
      iso.hom ≫ ((P'.comp P).cotangentPullbackToDm hX.isAlgebraicStack hX'' hS hS'').2 =
        (dmStackDerivedPullback g' hX' hX'').map
          (P.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').2 ≫
          P'.cotangentMap hX' hX'' hS' hS'' := by
  obtain ⟨eP, heP⟩ := P.cotangentPullbackToDm_sourceModel hX hX' hS hS'
  obtain ⟨eC, heC⟩ := (P'.comp P).cotangentPullbackToDm_sourceModel hX hX'' hS hS''
  have hcomp := RelativeDmCotangentPresentationMap.cotangentMap_comp
    hX hX' hX'' hS hS' hS'' P' P
  have hP2 : eP.inv ≫ P.cotangentMap hX hX' hS hS' =
      (P.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').2 :=
    (Iso.inv_comp_eq eP).mpr heP.symm
  refine ⟨((dmStackDerivedPullback g' hX' hX'').mapIso eP).symm ≪≫
    (dmDerivedPullbackCompIso g g' hX hX' hX'').symm.app
      (A.cotangentObject hX hS) ≪≫ eC, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  rw [heC, hcomp]
  have hcan : ((dmDerivedPullbackCompIso g g' hX hX' hX'').symm.app
        (A.cotangentObject hX hS)).hom ≫
      (dmDerivedPullbackCompIso g g' hX hX' hX'').hom.app
        (A.cotangentObject hX hS) = 𝟙 _ := by
    simp only [Iso.app_hom, Iso.symm_hom, Iso.inv_hom_id_app]
  rw [reassoc_of% hcan]
  simp only [Category.id_comp, ← Category.assoc, ← Functor.map_comp, hP2]

end HodgeAtoms.Stack
