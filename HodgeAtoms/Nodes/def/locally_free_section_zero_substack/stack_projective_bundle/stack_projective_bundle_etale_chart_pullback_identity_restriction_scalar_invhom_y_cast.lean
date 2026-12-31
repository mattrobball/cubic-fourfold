module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.AlgebraicGeometry.Modules.Presheaf

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction_site

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

/-- Transporting the sheafification unit of the structure presheaf of `Y`, applied
to the section at the direct restricted chart object determined by `a`, along the
equality of that object with the slice-composite chart object, equals the
sheafification unit at the slice-composite object applied to the transported section. -/
@[blueprint "stack_projective_bundle_etale_chart_pullback_identity_restriction_scalar_invhom_y_cast"]
theorem etaleChartIdentityScalar_invHomY_cast {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (W : T.Opensᵒᵖ) (a : T.ringCatSheaf.obj.obj W) :
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let GT : T.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
      zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
    let H : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      GT ⋙ sliceChartFunctor hY Z ⋙ Over.forget Z
    let V := H.obj W.unop
    let D := (zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx).obj W.unop
    let hobj : V = D :=
      congrArg (fun F : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor => F.obj W.unop)
        (etaleChartIdentitySite hY x hx)
    cast (congrArg (fun Z => ((sheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj Z : Type (u + 1)))
      (congrArg Opposite.op hobj).symm)
      ((toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app
        (op D)
        ((representedGlobalSectionsEvaluation
            ((T.restrictFunctor ⋙ Over.forget T).obj W.unop)).symm
          ((T.restrictFunctorΓ.inv.app W).hom a))) =
    (toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app
      (op V)
      (cast (congrArg (fun Z => (((structurePresheaf Y.toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj Z) : Type (u + 1)))
        (congrArg Opposite.op hobj).symm)
        ((representedGlobalSectionsEvaluation
            ((T.restrictFunctor ⋙ Over.forget T).obj W.unop)).symm
          ((T.restrictFunctorΓ.inv.app W).hom a))) := by
  intro chart Z GT H V D hobj
  have key : ∀ {X Y0 : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ} (h : X = Y0)
      (s : (((structurePresheaf Y.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj Y0) : Type (u + 1))),
      cast (congrArg (fun Z => ((sheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj Z : Type (u + 1))) h.symm)
        ((toSheafify (etaleTopology Y.toSchPseudofunctor)
            (structurePresheaf Y.toSchPseudofunctor ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app Y0 s) =
      (toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app X
        (cast (congrArg (fun Z => (((structurePresheaf Y.toSchPseudofunctor ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj Z) : Type (u + 1))) h.symm) s) := by
    intro X Y0 h s
    cases h
    rfl
  exact key (congrArg Opposite.op hobj) _

end HodgeAtoms.Stack
