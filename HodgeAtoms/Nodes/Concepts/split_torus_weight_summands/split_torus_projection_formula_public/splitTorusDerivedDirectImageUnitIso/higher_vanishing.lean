module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.group_product_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.direct_image_higher_vanishing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_etale_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.LocallyFreeSite
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite

/-!
# Higher direct images along the split torus projection

The projection `T ×_S Y ⟶ Y` of a split torus is affine, so quasi-coherent modules have no higher
direct images along it.
-/

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] _root_.Child1

/-- The structure sheaf of a stack is quasi-coherent as a module over itself, on the small étale
site. -/
theorem structureSheafUnit_isQuasicoherent (X : StackInGroupoids.{u}) :
    (SheafOfModules.unit
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).IsQuasicoherent :=
  (Stacks.SheafOfModules.Site.unitQuasicoherentData
    (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).isQuasicoherent

/-- The structure sheaf of a stack is locally free as a module over itself, on the small étale
site. -/
private theorem structureSheafUnit_isLocallyFree (X : StackInGroupoids.{u}) :
    (SheafOfModules.unit
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).IsLocallyFree :=
  Stacks.Modules.isLocallyFree_of_free_iso_family
    (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    (M := SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (I := AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (A := fun _ => PUnit.{u + 2}) id
    (Stacks.SheafOfModules.Site.unitQuasicoherentData
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).coversTop
    (fun Y => Stacks.SheafOfModules.Site.freePUnitIso
        (R := (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over Y) ≪≫
      Stacks.SheafOfModules.FiniteTypeKernel.unitOverIso Y)

/-- The comparison of the derived pullback of the structure sheaf in degree zero with its pullback
is an isomorphism. -/
theorem structureSheafUnit_singleComparison_isIso {X Y : StackInGroupoids.{u}}
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))] :
    IsIso (ringedToposSinglePullbackComparison φ 0
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :=
  singlePullbackIsIsoOfFiniteLocallyFree _ _ φ _
    ⟨structureSheafUnit_isLocallyFree X,
      Stacks.SheafOfModules.Site.unit_isFinitePresentation
        (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))⟩

/-- Let `f : P ⟶ Y` be a morphism of Deligne–Mumford stacks such that every affine étale chart of
`Y` admits a cartesian section pair from an affine étale chart of `P`. The derived direct image along
`f` of a quasi-coherent module in degree zero has no cohomology in positive degrees. -/
@[blueprint "derived_direct_image_higher_vanishing_of_affine_charts"]
theorem directImage_single_homology_isZero_of_charts {P Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom P Y) (hY : IsDeligneMumford Y) (hP : IsDeligneMumford P)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    (h : ∀ V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor, IsAffineEtaleObject V →
      ∃ (W : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
        (s : (sectionPairPresheaf f V hY hP).obj (op W)), IsAffineEtaleObject W ∧
        ∀ T : AlgebraicSpaceEtaleObject P.toSchPseudofunctor,
          Function.Bijective (fun a : T ⟶ W => (sectionPairPresheaf f V hY hP).map a.op s))
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))
    (hN : N.IsQuasicoherent) (q : ℤ) (hq : 0 < q) :
    IsZero ((HomologicalComplexUpToQuasiIso.homologyFunctor (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hY hP)).obj
          ((DerivedCategory.singleFunctor _ 0).obj N))) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = ((n + 1 : ℕ) : ℤ) := ⟨(q - 1).toNat, by omega⟩
  obtain ⟨i⟩ := homologyUnboundedTotalDirectImageSingle (inducedEtaleRingedToposMorphism f hY hP)
    N (n + 1)
  refine IsZero.of_iso ?_ i
  refine isZero_rightDerived_directImage_of_cartesian f hY hP N (fun V hV => ?_) n
  obtain ⟨W, s, hW, hs⟩ := h V hV
  exact ⟨W, s, hs, fun m hm => etale_vanishing hP W hW m hm N hN⟩

/-- Let `G` be affine over `S`, `Y` a Deligne–Mumford stack over `S` and `p : G ×_S Y ⟶ Y` the
projection. Every affine étale chart of `Y` admits a cartesian section pair for `p` from an affine
étale chart of `G ×_S Y`. -/
private theorem groupSchemeActionProjection_exists_affine_chart {S : Scheme.{u}} (G : Over S)
    [IsAffineHom G.hom] (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford (groupSchemeActionProduct G Y).X)
    (V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) (hV : IsAffineEtaleObject V) :
    ∃ (W : AlgebraicSpaceEtaleObject (groupSchemeActionProduct G Y).X.toSchPseudofunctor)
      (s : (sectionPairPresheaf (groupSchemeActionProjectionPseudofunctor G Y) V hY hP).obj (op W)),
      IsAffineEtaleObject W ∧
      ∀ T : AlgebraicSpaceEtaleObject (groupSchemeActionProduct G Y).X.toSchPseudofunctor,
        Function.Bijective (fun a : T ⟶ W =>
          (sectionPairPresheaf (groupSchemeActionProjectionPseudofunctor G Y) V hY hP).map a.op
            s) := by
  obtain ⟨U, hU, ⟨eV⟩⟩ := id hV
  obtain ⟨f, w, hw, s, hs, hfst, hcart⟩ := exists_groupProduct_chart G Y hY hP V eV
  exact ⟨_, s, ⟨_, isAffine_of_isAffineHom (pullback.snd G.hom f), ⟨Iso.refl _⟩⟩, hcart⟩

/-- Let `T` be the split torus of rank `r` over `S`, `Y` a Deligne–Mumford stack over `S` and
`p : T ×_S Y ⟶ Y` the projection. The derived direct image along `p` of a quasi-coherent module in
degree zero has no cohomology in positive degrees. -/
theorem splitTorus_directImage_homology_isZero {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
      (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)))]
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor)))
    (hN : N.IsQuasicoherent) (q : ℤ) (hq : 0 < q) :
    IsZero ((HomologicalComplexUpToQuasiIso.homologyFunctor (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism
          (groupSchemeActionProjectionPseudofunctor
            (splitTorusOver S (ULift.{u} (Fin r))).X Y) hY hP)).obj
          ((DerivedCategory.singleFunctor _ 0).obj N))) := by
  exact directImage_single_homology_isZero_of_charts _ hY hP
    (groupSchemeActionProjection_exists_affine_chart _ Y hY hP) N hN q hq

end HodgeAtoms
