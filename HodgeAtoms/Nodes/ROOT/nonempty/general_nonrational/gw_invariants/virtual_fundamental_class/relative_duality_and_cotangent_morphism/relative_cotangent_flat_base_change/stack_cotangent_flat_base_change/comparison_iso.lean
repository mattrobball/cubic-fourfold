module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_map_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_flat_first_leg

@[expose] public noncomputable section

namespace HodgeAtoms

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

set_option backward.isDefEq.respectTransparency false in
/-- Under a flat representable 2-cartesian base change, the canonical comparison of
the full relative cotangent complexes is an isomorphism for every compatible presentation
and derived localization. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.stack_cotangent_flat_base_change_comparison_iso"]
theorem stackCotangentFlatBaseChange_comparison_iso
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hrep : IsRepresentableWith (fun _ _ _ => True) h)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (hflat : IsFlatMorphismDMStacks h ∨ IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h)
    (hcart : ∀ T : AlgebraicGeometry.Scheme.{u},
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
        (X'.toSchPseudofunctor.obj ⟨op T⟩)).obj
        ({ fst := (h'.app ⟨op T⟩).toFunctor
           snd := (f'.app ⟨op T⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := comm.hom.as.app ⟨op T⟩
               inv := comm.inv.as.app ⟨op T⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
            (X'.toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence) :
    ∀ (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
      (locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X)))
      (locX' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))),
      IsIso (@RelativeDmCotangentDescent X S X' S' hX hX' hS hS' f f'
        h' h comm A A' locX locX').val := by
  intro A A' locX locX'
  letI := locX
  letI := locX'
  let H := relativeDmCotangentCommonRefinement_flatCartesian A A' h' h comm hrep hflat hcart
  let B := H.choose
  let P := H.choose_spec.choose
  let Q := H.choose_spec.choose_spec.choose
  let hPFlatEtale : AlgebraicGeometry.Flat P.baseMap ∧
      AlgebraicGeometry.Etale (CategoryTheory.Limits.pullback.lift P.sourceMap B.chartMap P.chartsComm) :=
    relativeDmCotangentFlatBaseChange_firstLegFlatEtale hX hX' hS hS' f f' h hrep h' comm
      hflat hcart A A'
  let hPFlat : AlgebraicGeometry.Flat P.baseMap := hPFlatEtale.1
  let hPEtale : AlgebraicGeometry.Etale
      (CategoryTheory.Limits.pullback.lift P.sourceMap B.chartMap P.chartsComm) := hPFlatEtale.2
  let hQFlat : AlgebraicGeometry.Flat Q.baseMap :=
    H.choose_spec.choose_spec.choose_spec.2.2.1
  let hQEtale : AlgebraicGeometry.Etale
      (CategoryTheory.Limits.pullback.lift Q.sourceMap B.chartMap Q.chartsComm) :=
    H.choose_spec.choose_spec.choose_spec.2.2.2
  let I := (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS')
  letI : AlgebraicGeometry.Flat P.baseMap := hPFlat
  letI : AlgebraicGeometry.Flat Q.baseMap := hQFlat
  letI : IsIso (P.cotangentMap hX hX' hS hS') :=
    relativeDmCotangentFlatMap_isIso hrep hflat hcart P hPEtale hX hX' hS hS'
  letI : IsIso (Q.cotangentMap hX' hX' hS' hS') :=
    relativeDmCotangentRefinement_isIso Q hQEtale hX' hS'
  have hDesc := relativeDmCotangentDescent_refinement h' h comm A A' hX hX' hS hS' B P Q
  have hEq : (@RelativeDmCotangentDescent X S X' S' hX hX' hS hS' f f'
        h' h comm A A' locX locX').val =
      P.cotangentMap hX hX' hS hS' ≫
        inv ((dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
          Q.cotangentMap hX' hX' hS' hS') := by
    calc (@RelativeDmCotangentDescent X S X' S' hX hX' hS hS' f f'
          h' h comm A A' locX locX').val =
        (@RelativeDmCotangentDescent X S X' S' hX hX' hS hS' f f'
          h' h comm A A' locX locX').val ≫
          ((dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
            Q.cotangentMap hX' hX' hS' hS') ≫
          inv ((dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
            Q.cotangentMap hX' hX' hS' hS') := by
          simp
      _ = P.cotangentMap hX hX' hS hS' ≫
          inv ((dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
            Q.cotangentMap hX' hX' hS' hS') := by
          rw [← Category.assoc, hDesc]
  rw [hEq]
  infer_instance

end HodgeAtoms
