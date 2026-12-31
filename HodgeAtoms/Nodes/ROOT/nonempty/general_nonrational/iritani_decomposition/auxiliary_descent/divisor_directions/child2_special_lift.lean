module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_first_chern_pullback_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.base_kirwan_images.exceptional_basis_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.analytic_linearization_fixed_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2_special_lift_section_hypothesis
import Mathlib.Topology.FiberBundle.Constructions
import TauCeti.Topology.FiberBundle.Pullback
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_pullback_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import TauCeti.Topology.VectorBundle.Section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.pullback_frame_coordinate_unit
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.normal_case

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- Fibrewise identity of the analytic lift of `O(D̂)` at one special-component point. -/
private theorem divisorRestrictionSpecial_lift_trivial_at
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : G[X,I]) (h : DegenerationHyperplaneClasses g)
    (t : ℂˣ) (x : ComplexPoint Bl[X,I])
    (v :
      let Wbl : Over S := Bl[X ⊗ Pline, C[X,I]]
      letI : ModObj (Grp.X T) Wbl :=
        letI := g.action
        letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
        ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
      (topologicalLineBundleOnPoints Wbl
        (g.deformationCartier.toInvertibleSheaf.dual).obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          (g.deformationCartier.toInvertibleSheaf.dual).obj)).Fiber
        (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x)) :
    let Wbl : Over S := Bl[X ⊗ Pline, C[X,I]]
    letI : ModObj (Grp.X T) Wbl :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Wbl) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    HEq (h.analyticDivisor.lift t
      (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x) v) v := by
  let Wbl : Over S := Bl[X ⊗ Pline, C[X,I]]
  let actBl : ModObj (Grp.X T) Wbl :=
    letI := g.action
    letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
  letI : ModObj (Grp.X T) Wbl := actBl
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Wbl) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Wbl) := complexPoint_continuousSMul Wbl
  let Ldual := g.deformationCartier.toInvertibleSheaf.dual
  let frames := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible Ldual.obj
  let core := topologicalLineBundleOnPoints Wbl Ldual.obj frames
  let y : ComplexPoint Wbl :=
    Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x
  -- (1) special-component points are fixed for the transported action
  have hfix : t • y = y := by
    -- On W, special factors through the fixed locus.
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let incl : Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I] :=
      coprod.inr ≫ coprod.inl
    have hincl :
        incl ≫ coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
          g.special := by
      simp [incl, Category.assoc, coprod.inr_desc, coprod.inl_desc]
    have hW := masterFixedInclusion_equivariant g incl hincl t x
    -- y = iso.hom ∘ special(x); ofIso transports fixed points.
    have hy :
        y = Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.special x) := by
      simp [y, Point.continuousMap, Point.map_comp_apply]
    -- Equivariance of iso.hom for ofIso: t • iso(w) = iso(t • w).
    have hequiv (w : ComplexPoint W[X,I]) :
        t • Point.continuousMap (masterBlowupIso X I).hom w =
          Point.continuousMap (masterBlowupIso X I).hom (t • w) := by
      let iso := masterBlowupIso X I
      -- Unfold ℂˣ-actions to Hom.smul, then ofIso.smul.
      simp only [Point.continuousMap, MulAction.compHom_smul_def, Hom.smul_def]
      -- LHS: lift(t, w ≫ iso.hom) ≫ actBl.smul
      -- RHS: lift(t, w) ≫ g.action.smul ≫ iso.hom
      -- After unfolding, goal is
      -- lift(t, w ≫ iso.hom) ≫ (T ◁ iso.inv) ≫ γ ≫ iso.hom
      --   = lift(t, w) ≫ γ ≫ iso.hom
      change lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ iso.hom) ≫
          (Grp.X T ◁ iso.inv) ≫
            (ModObj.smul (M := Grp.X T) (X := W[X,I])) ≫ iso.hom =
        lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (ModObj.smul (M := Grp.X T) (X := W[X,I])) ≫ iso.hom
      -- lift(t, w ≫ iso.hom) ≫ (T ◁ iso.inv) = lift(t, w)
      rw [← Category.assoc (lift _ (w ≫ iso.hom)) (Grp.X T ◁ iso.inv),
        lift_whiskerLeft]
      simp [Iso.hom_inv_id_assoc]
    calc
      t • y = t • Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.special x) := by rw [hy]
      _ = Point.continuousMap (masterBlowupIso X I).hom
          (t • Point.continuousMap g.special x) := hequiv _
      _ = Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.special x) := by rw [← hW]
      _ = y := hy.symm
  -- (2) section hypothesis at c = 1 on the special component (repaired child:
  -- y is the image of x under special composed with masterBlowupIso)
  have hsec := divisorRestrictionSpecial_section_hypothesis X I g h t x hfix
  -- (3) analyticLinearization_fixed_scalar at c = 1, then HEq
  have hscale :=
    @analyticLinearization_fixed_scalar Wbl.left Wbl.hom actBl Ldual
      h.divisorLinearization h.analyticDivisor t y hfix (1 : ℂ) hsec v
  have hcast :
      (cast (congrArg core.Fiber hfix) (h.analyticDivisor.lift t y v) : core.Fiber y) = v := by
    simpa [one_smul] using hscale
  exact (heq_of_cast_eq (congrArg core.Fiber hfix) hcast.symm).symm

/-- The analytic linearization of `O(D̂)` is fibrewise trivial over the special
component `X̃` (composed with the blowup isomorphism `W → Wbl`): at a point of the
special component, which is fixed, the lifted action is the identity on the fibre. -/
theorem divisorRestrictionSpecial_lift_trivial
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : G[X,I]) (h : DegenerationHyperplaneClasses g) :
    let Wbl : Over S := Bl[X ⊗ Pline, C[X,I]]
    let actBl : ModObj (Grp.X T) Wbl :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI : ModObj (Grp.X T) Wbl := actBl
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Wbl) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Wbl) := complexPoint_continuousSMul Wbl
    let core := topologicalLineBundleOnPoints Wbl
      (g.deformationCartier.toInvertibleSheaf.dual).obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        (g.deformationCartier.toInvertibleSheaf.dual).obj)
    let Xt : Over S := Bl[X,I]
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    ∀ (t : ℂˣ) (x : ComplexPoint Xt)
      (v : core.Fiber (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x)),
      HEq (h.analyticDivisor.lift t
        (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x) v) v := by
  exact fun t x v => divisorRestrictionSpecial_lift_trivial_at X I g h t x v

end HodgeAtoms
