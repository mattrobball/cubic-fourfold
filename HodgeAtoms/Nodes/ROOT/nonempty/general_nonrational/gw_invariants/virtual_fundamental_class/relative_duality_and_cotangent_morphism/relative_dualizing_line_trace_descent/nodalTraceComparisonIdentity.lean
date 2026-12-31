module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareUniqueness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalChartLineIdentity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineOnCompositeChart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.structure_sheaf_pullback_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

/-- Factor the étale module pullback two-cell isomorphism for `rightUnitor f` through
the composition isomorphism, a given ringed-topos comparison `c`, and the ringed-topos left unitor. -/
theorem etaleModuleTwoIso_rightUnitor_eq_comp
    {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (M : Mod[X])
    (c : RingedToposMorphism.Iso
      (RingedToposMorphism.comp
        (E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX])
        (E[f,hX,hY]))
      (RingedToposMorphism.comp
        (RingedToposMorphism.id (Oet[X])) (E[f,hX,hY])))
    (hc_eq :
      etaleRingedToposTwoCellIso
        (f := f.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor))
        (g := f) hX hY (Pseudofunctor.StrongTrans.rightUnitor f) =
      (etaleRingedToposCompositionIso
        (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) f hX hX hY).trans
        (c.trans (RingedToposMorphism.leftUnitor (E[f,hX,hY])))) :
    (etaleModuleTwoIso
      (f := f.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor))
      (g := f) (Pseudofunctor.StrongTrans.rightUnitor f) hX hY).hom.app M =
      (modulePullbackTwoIso.{u + 1}
          (etaleRingedToposCompositionIso
            (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) f hX hX hY)).hom.app M ≫
        (modulePullbackTwoIso.{u + 1} c).hom.app M ≫
        (modulePullbackTwoIso.{u + 1}
          (RingedToposMorphism.leftUnitor (E[f,hX,hY]))).hom.app M := by
  have h1 :
      (etaleModuleTwoIso
        (f := f.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor))
        (g := f) (Pseudofunctor.StrongTrans.rightUnitor f) hX hY).hom.app M =
        (modulePullbackTwoIso.{u + 1}
          (etaleRingedToposTwoCellIso
            (f := f.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor))
            (g := f) hX hY (Pseudofunctor.StrongTrans.rightUnitor f))).hom.app M :=
    congrArg (fun η => η.hom.app M)
      (etaleModuleTwoIso_eq (X := X) (Y := Y)
        (f := f.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor))
        (g := f) (a := Pseudofunctor.StrongTrans.rightUnitor f) hX hY)
  have h2 :
      (modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso
          (f := f.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor))
          (g := f) hX hY (Pseudofunctor.StrongTrans.rightUnitor f))).hom.app M =
        (modulePullbackTwoIso.{u + 1}
          ((etaleRingedToposCompositionIso
            (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) f hX hX hY).trans
            (c.trans (RingedToposMorphism.leftUnitor (E[f,hX,hY]))))).hom.app M :=
    congrArg (fun η => (modulePullbackTwoIso.{u + 1} η).hom.app M) hc_eq
  have h3 :
      (modulePullbackTwoIso.{u + 1}
        ((etaleRingedToposCompositionIso
          (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) f hX hX hY).trans
          (c.trans (RingedToposMorphism.leftUnitor (E[f,hX,hY]))))).hom.app M =
        (modulePullbackTwoIso.{u + 1}
          (etaleRingedToposCompositionIso
            (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) f hX hX hY)).hom.app M ≫
          (modulePullbackTwoIso.{u + 1}
            (c.trans (RingedToposMorphism.leftUnitor (E[f,hX,hY])))).hom.app M :=
    modulePullbackTwoIso_trans_app.{u + 1}
      (etaleRingedToposCompositionIso
        (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) f hX hX hY)
      (c.trans (RingedToposMorphism.leftUnitor (E[f,hX,hY]))) M
  have h4 :
      (modulePullbackTwoIso.{u + 1}
        (c.trans (RingedToposMorphism.leftUnitor (E[f,hX,hY])))).hom.app M =
        (modulePullbackTwoIso.{u + 1} c).hom.app M ≫
          (modulePullbackTwoIso.{u + 1}
            (RingedToposMorphism.leftUnitor (E[f,hX,hY]))).hom.app M :=
    modulePullbackTwoIso_trans_app.{u + 1} c
      (RingedToposMorphism.leftUnitor (E[f,hX,hY])) M
  have h34 :
      (modulePullbackTwoIso.{u + 1}
        ((etaleRingedToposCompositionIso
          (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) f hX hX hY).trans
          (c.trans (RingedToposMorphism.leftUnitor (E[f,hX,hY]))))).hom.app M =
        (modulePullbackTwoIso.{u + 1}
          (etaleRingedToposCompositionIso
            (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) f hX hX hY)).hom.app M ≫
          (modulePullbackTwoIso.{u + 1} c).hom.app M ≫
          (modulePullbackTwoIso.{u + 1}
            (RingedToposMorphism.leftUnitor (E[f,hX,hY]))).hom.app M := by
    rw [h3, h4]
  exact h1.trans (h2.trans h34)

/-- Right unit coherence for étale module pullbacks: composing `etaleModuleCompIso (id X) f`
with `f* (etaleModuleIdIso X)` equals `etaleModuleTwoIso (rightUnitor f)`. -/
theorem etaleModuleCompIso_id_eq_etaleModuleTwoIso
    {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (M : Mod[X]) :
    (etaleModuleCompIso (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) f hX hX hY).hom.app M ≫
        (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map ((etaleModuleIdIso X hX).hom.app M) =
      (etaleModuleTwoIso
        (f := f.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor))
        (g := f) (Pseudofunctor.StrongTrans.rightUnitor f) hX hY).hom.app M := by
  obtain ⟨c, hc_alpha, hc_eq⟩ :=
    HodgeAtoms.Stack.etaleRingedTopos_rightUnit hX hY f
  obtain ⟨-, -, -, hUnit, hNat⟩ :=
    (CategoryTheory.Sheaf.modulePullback_coherence.{u + 1})
  obtain ⟨c0, hc0_alpha, hc0_sq⟩ :=
    (hNat (E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX])
      (RingedToposMorphism.id (Oet[X])) (E[f,hX,hY]) (E[f,hX,hY])).1
      (etaleRingedToposIdentityIso X hX)
  have hc_eq_c0 : c = c0 :=
    CategoryTheory.Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq c c0
      (hc_alpha.trans hc0_alpha.symm)
  have hwhiskerR :
      (Functor.isoWhiskerRight (modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX))
          (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY]))).hom.app M =
        (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
          ((modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX)).hom.app M) := by
    rw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  have hwhiskerId :
      (Functor.isoWhiskerRight (modulePullbackIdIso.{u + 1} (Oet[X]))
          (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY]))).hom.app M =
        (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
          ((modulePullbackIdIso.{u + 1} (Oet[X])).hom.app M) := by
    rw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  have hleftUnit_app :
      (Functor.leftUnitor (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY]))).hom.app M =
        𝟙 ((modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).obj M) :=
    Functor.leftUnitor_hom_app (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])) M
  have hsq_app : (modulePullbackTwoIso.{u + 1} c).hom.app M ≫
        (modulePullbackCompIso.{u + 1} (RingedToposMorphism.id (Oet[X]))
          (E[f,hX,hY])).hom.app M =
      (modulePullbackCompIso.{u + 1} (E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX])
          (E[f,hX,hY])).hom.app M ≫
        (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
          ((modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX)).hom.app M) := by
    rw [hc_eq_c0]
    have h := congrArg (fun i => i.hom.app M) hc0_sq
    simpa only [Iso.trans_hom, NatTrans.comp_app, hwhiskerR] using h
  have hleft_app :
      (modulePullbackCompIso.{u + 1} (RingedToposMorphism.id (Oet[X]))
          (E[f,hX,hY])).hom.app M ≫
        (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
          ((modulePullbackIdIso.{u + 1} (Oet[X])).hom.app M) =
      (modulePullbackTwoIso.{u + 1}
          (RingedToposMorphism.leftUnitor (E[f,hX,hY]))).hom.app M := by
    have h := congrArg (fun i => i.hom.app M) ((hUnit (E[f,hX,hY])).1)
    simp only [Iso.trans_hom, NatTrans.comp_app, hwhiskerId, hleftUnit_app,
      Functor.id_obj] at h
    have hcomp : (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
          ((modulePullbackIdIso.{u + 1} (Oet[X])).hom.app M) ≫
        𝟙 ((modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).obj M) =
      (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
        ((modulePullbackIdIso.{u + 1} (Oet[X])).hom.app M) := by
      simpa only [Functor.id_obj] using Category.comp_id
        ((modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
          ((modulePullbackIdIso.{u + 1} (Oet[X])).hom.app M))
    rw [hcomp] at h
    exact h
  have hIdmap :
      (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map ((etaleModuleIdIso X hX).hom.app M) =
        (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
            ((modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX)).hom.app M) ≫
          (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
            ((modulePullbackIdIso.{u + 1} (Oet[X])).hom.app M) := by
    rw [etaleModuleIdIso_eq X hX]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp]
  have hLHS :
      (etaleModuleCompIso (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
          f hX hX hY).hom.app M ≫
        (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map ((etaleModuleIdIso X hX).hom.app M) =
      (modulePullbackTwoIso.{u + 1}
          (etaleRingedToposCompositionIso (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
            f hX hX hY)).hom.app M ≫
        (modulePullbackCompIso.{u + 1}
            (E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX])
            (E[f,hX,hY])).hom.app M ≫
          (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
            ((modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX)).hom.app M) ≫
          (modulePullback (Oet[X]) (Oet[Y]) (E[f,hX,hY])).map
            ((modulePullbackIdIso.{u + 1} (Oet[X])).hom.app M) := by
    rw [etaleModuleCompIso_hom_app, hIdmap]
    simp only [Category.assoc]
  have hRHS :
      (etaleModuleTwoIso
        (f := f.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor))
        (g := f) (Pseudofunctor.StrongTrans.rightUnitor f) hX hY).hom.app M =
        (modulePullbackTwoIso.{u + 1}
            (etaleRingedToposCompositionIso (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
              f hX hX hY)).hom.app M ≫
          (modulePullbackTwoIso.{u + 1} c).hom.app M ≫
          (modulePullbackTwoIso.{u + 1}
            (RingedToposMorphism.leftUnitor (E[f,hX,hY]))).hom.app M :=
    etaleModuleTwoIso_rightUnitor_eq_comp f hX hY M c hc_eq
  have hcancel : ∀ {X0 X1 X2 X3 X4 Z : Mod[Y]}
      {A : X0 ⟶ X1} {B : X1 ⟶ X2} {C' : X2 ⟶ X3}
      {D : X3 ⟶ X4} {E : Z ⟶ X3} {CI : X1 ⟶ Z} {L : Z ⟶ X4},
      B ≫ C' = CI ≫ E → E ≫ D = L → A ≫ B ≫ C' ≫ D = A ≫ CI ≫ L := by
    intro _ _ _ _ _ _ A B C' D E CI L hBC hD
    rw [← Category.assoc B C' D, hBC, Category.assoc CI E D, hD]
  exact hLHS.trans ((hcancel (hsq_app.symm) hleft_app).trans hRHS.symm)

/-- For an identity square with the canonical unitor cell the line and derived trace comparisons equal the corresponding pullback unit isomorphisms. -/
theorem nodalTraceComparisonIdentity (tr : SchemeNodalTraceFamily.{u}) (htr : IsNormalizedSchemeTraceFamily tr)
    (descent : ∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S), hasAffineNodalSchemeCharts f →
    NodalTraceDescent f hX hS tr)
    (lineBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T}, Square[Y.toSchPseudofunctor; k, p; f, a] →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
      (P(E[k,hX,hY])).obj (descent f hX hS hf).data.line ≅ (descent p hY hT hp).data.line)
    (traceBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
    let D := (descent f hX hS hf).data
    let D' := (descent p hY hT hp).data
    let traceMap := nodalCartesianTraceBaseChange sq D.line D'.line
      (lineBaseChange sq hX hS hY hT hf hp).hom
    IsIso traceMap ∧ traceMap ≫ D'.trace =
      (L(E[a,hS,hT])).map D.trace ≫ etaleStructureSheafPullback a hS hT)
    (normalizedLineBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]),
    (descent f hX hS hf).lineBaseChangeOnChart (descent p hY hT hp) sq
      (lineBaseChange sq hX hS hY hT hf hp) V outer) :
    (∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f),
    let idX := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
    let idS := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor
    ∀ (sq : Square[X.toSchPseudofunctor; idX, f; f, idS]),
      cartesianSquareCell sq = Pseudofunctor.StrongTrans.leftUnitor f ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor f).symm →
      let D := (descent f hX hS hf).data
      (lineBaseChange sq hX hS hX hS hf hf).hom = (etaleModuleIdIso X hX).hom.app D.line) ∧
    (∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f),
    let idX := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
    let idS := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor
    ∀ (sq : Square[X.toSchPseudofunctor; idX, f; f, idS]),
      cartesianSquareCell sq = Pseudofunctor.StrongTrans.leftUnitor f ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor f).symm →
      let D := (descent f hX hS hf).data
      nodalCartesianTraceBaseChange sq D.line D.line
        (lineBaseChange sq hX hS hX hS hf hf).hom =
        (dmDerivedPullbackIdentityIso S hS).hom.app (nodalLineImage f hX hS D.line)) := by
  have hline : (∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f),
    let idX := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
    let idS := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor
    ∀ (sq : Square[X.toSchPseudofunctor; idX, f; f, idS]),
      cartesianSquareCell sq = Pseudofunctor.StrongTrans.leftUnitor f ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor f).symm →
      let D := (descent f hX hS hf).data
      (lineBaseChange sq hX hS hX hS hf hf).hom = (etaleModuleIdIso X hX).hom.app D.line) := by
    intro X S f hX hS hf
    dsimp only
    intro sq hcellSq
    have htrace_b' :
        nodalCartesianTraceBaseChange sq (descent f hX hS hf).data.line
          (descent f hX hS hf).data.line
          ((etaleModuleIdIso X hX).hom.app (descent f hX hS hf).data.line) =
        (dmDerivedPullbackIdentityIso S hS).hom.app
          (nodalLineImage f hX hS (descent f hX hS hf).data.line) := by
      rw [nodalCartesianTraceBaseChange_def]
      rw [shiftedLinePullback_id X hX (descent f hX hS hf).data.line]
      exact nodalCartesianDerivedComparison_identity f hX hS sq hcellSq
        ((Shift[X]).obj (descent f hX hS hf).data.line)
    have htrace_b'tr :
        nodalCartesianTraceBaseChange sq (descent f hX hS hf).data.line
          (descent f hX hS hf).data.line
          ((etaleModuleIdIso X hX).hom.app (descent f hX hS hf).data.line) ≫
          (descent f hX hS hf).data.trace =
        (L(E[Pseudofunctor.StrongTrans.id S.toSchPseudofunctor,hS,hS])).map
            (descent f hX hS hf).data.trace ≫
          etaleStructureSheafPullback (Pseudofunctor.StrongTrans.id S.toSchPseudofunctor) hS hS := by
      rw [htrace_b', etaleStructureSheafPullback_id S hS]
      exact (CategoryTheory.NatTrans.naturality (dmDerivedPullbackIdentityIso S hS).hom
        (descent f hX hS hf).data.trace).symm
    have hchart_b' : ∀ (V : NodalSchemeChart f)
        (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
          V.toCurve.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor),
          schemeStackMap V.family; f,
          V.toBase.vcomp (Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)]),
        (descent f hX hS hf).lineBaseChangeOnChart (descent f hX hS hf) sq
          ((etaleModuleIdIso X hX).app (descent f hX hS hf).data.line) V outer := by
      intro V outer
      rw [NodalTraceDescent.lineBaseChangeOnChart_iff]
      intro houter
      have hringed_cell : (cartesianSquareCell outer).hom =
          Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
            ((Pseudofunctor.StrongTrans.leftUnitor f).hom ≫
              (Pseudofunctor.StrongTrans.rightUnitor f).inv)
            (cartesianSquareCell V.cartesian).hom := by
        have houter' := congrArg Iso.hom houter
        rw [hcellSq] at houter'
        simpa only [asIso_hom, Iso.trans_hom, Iso.symm_hom] using houter'
      have hchartV := nodalChartLineIdentity (X := X) (S := S) (f := f)
        (hX := hX) (hS := hS) (tr := tr) (descent f hX hS hf) V outer hringed_cell
      have hmod := etaleModuleCompIso_id_eq_etaleModuleTwoIso
        (X := X) (Y := schemeStack V.curve) (f := V.toCurve)
        (hX := hX) (hY := DM[V.curve]) (M := (descent f hX hS hf).data.line)
      have hb'_hom :
          ((etaleModuleIdIso X hX).app (descent f hX hS hf).data.line).hom =
            (etaleModuleIdIso X hX).hom.app (descent f hX hS hf).data.line := rfl
      rw [hb'_hom, ← Category.assoc, hmod, hchartV, NodalTraceDescent.lineOnCompositeChart_def]
    have huniq : (etaleModuleIdIso X hX).app (descent f hX hS hf).data.line =
        lineBaseChange sq hX hS hX hS hf hf :=
      nodalLineBaseChangeUniqueOfChartTrace
        (X := X) (S := S) (Y := X) (T := S)
        (f := f) (a := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)
        (k := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) (p := f)
        (sq := sq) (hX := hX) (hS := hS) (hY := hX) (hT := hS)
        (tr := tr) (D := descent f hX hS hf) (D' := descent f hX hS hf)
        (b := lineBaseChange sq hX hS hX hS hf hf)
        (b' := (etaleModuleIdIso X hX).app (descent f hX hS hf).data.line)
        (fun V outer => normalizedLineBaseChange sq hX hS hX hS hf hf V outer)
        (traceBaseChange sq hX hS hX hS hf hf).2
        (traceBaseChange sq hX hS hX hS hf hf).1
        hchart_b' htrace_b'tr
    exact congrArg Iso.hom huniq.symm
  refine ⟨hline, ?_⟩
  intro X S f hX hS hf
  dsimp only
  intro sq hcellSq
  rw [hline (X := X) (S := S) f hX hS hf sq hcellSq]
  rw [nodalCartesianTraceBaseChange_def]
  rw [shiftedLinePullback_id X hX (descent f hX hS hf).data.line]
  exact nodalCartesianDerivedComparison_identity f hX hS sq hcellSq
    ((Shift[X]).obj (descent f hX hS hf).data.line)

end HodgeAtoms
