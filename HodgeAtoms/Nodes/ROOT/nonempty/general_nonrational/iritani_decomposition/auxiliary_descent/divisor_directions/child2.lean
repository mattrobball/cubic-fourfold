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
import Mathlib.Topology.FiberBundle.Constructions
import TauCeti.Topology.FiberBundle.Pullback
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_pullback_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import TauCeti.Topology.VectorBundle.Section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.pullback_frame_coordinate_unit
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.normal_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2_special_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2_special_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.trivial_action_chern_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_hyperplane_fixed_center_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability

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

/-- The curried inclusion section of `O(D̂)` is invariant under the coherent
linearization from `DegenerationHyperplaneClasses`: pulling back along the action
and the projection agree after the divisor linearization isomorphism. -/
theorem canonicalSectionCoherentInvariance
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : G[X,I]) (h : DegenerationHyperplaneClasses g) :
    let Wbl : Over S := Bl[X ⊗ Pline, C[X,I]]
    let actBl : ModObj (Grp.X T) Wbl :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI : ModObj (Grp.X T) Wbl := actBl
    letI : ModObj (Grp.X T) (Over.mk Wbl.hom) := actBl
    let aS : (Grp.X T ⊗ Wbl).left ⟶ Wbl.left := (ModObj.smul (M := Grp.X T) (X := Wbl)).left
    let qS : (Grp.X T ⊗ Wbl).left ⟶ Wbl.left := (snd (Grp.X T) Wbl).left
    let Edata := (masterBlowupCentre X I).exceptionalDivisor
    let iota : g.deformationCartier.toInvertibleSheaf.obj ⟶ 𝟙_ Wbl.left.Modules :=
      eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ Edata.sheafι
    let sigmaMor : 𝟙_ Wbl.left.Modules ⟶ (g.deformationCartier.toInvertibleSheaf.dual).obj :=
      MonoidalClosed.curry ((rightUnitor _).hom ≫ iota) ≫
        eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj _).symm
    (Scheme.Modules.pullbackObjUnitIso aS).inv ≫
        (Scheme.Modules.pullback aS).map sigmaMor ≫
        h.divisorLinearization.pullbackIso.hom =
      (Scheme.Modules.pullbackObjUnitIso qS).inv ≫
        (Scheme.Modules.pullback qS).map sigmaMor := by
  let Wbl : Over S := Bl[X ⊗ Pline, C[X,I]]
  let actBl : ModObj (Grp.X T) Wbl :=
    letI := g.action
    letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
  letI : ModObj (Grp.X T) Wbl := actBl
  let Edata := (masterBlowupCentre X I).exceptionalDivisor
  let iota : g.deformationCartier.toInvertibleSheaf.obj ⟶ 𝟙_ Wbl.left.Modules :=
    eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ Edata.sheafι
  let sigmaMor : 𝟙_ Wbl.left.Modules ⟶ (g.deformationCartier.toInvertibleSheaf.dual).obj :=
    MonoidalClosed.curry ((rightUnitor _).hom ≫ iota) ≫
      eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj _).symm
  have hkey : ∀ (b : (Grp.X T ⊗ Wbl).left ⟶ Wbl.left)
      (gm : g.deformationCartier.toInvertibleSheaf.obj ⊗ (𝟙_ Wbl.left.Modules) ⟶
        𝟙_ Wbl.left.Modules),
      (Scheme.Modules.pullback b).map (MonoidalClosed.curry gm) ≫
        ((Scheme.Modules.pullback b).ihomComparison
          g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) =
      MonoidalClosed.curry (Functor.LaxMonoidal.μ (Scheme.Modules.pullback b)
        g.deformationCartier.toInvertibleSheaf.obj (𝟙_ Wbl.left.Modules) ≫
        (Scheme.Modules.pullback b).map gm) := by
    intro b gm
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [CategoryTheory.Functor.ihomComparison_ev,
      CategoryTheory.Functor.LaxMonoidal.μ_natural_right_assoc,
      ← Functor.map_comp, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have hunitlaw : ∀ b : (Grp.X T ⊗ Wbl).left ⟶ Wbl.left,
      ((Scheme.Modules.pullback b).obj g.deformationCartier.toInvertibleSheaf.obj ◁
        (Scheme.Modules.pullbackObjUnitIso b).inv) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pullback b)
          g.deformationCartier.toInvertibleSheaf.obj (𝟙_ Wbl.left.Modules) ≫
        (Scheme.Modules.pullback b).map
          (rightUnitor g.deformationCartier.toInvertibleSheaf.obj).hom =
      (rightUnitor ((Scheme.Modules.pullback b).obj
        g.deformationCartier.toInvertibleSheaf.obj)).hom := by
    intro b
    have hh := CategoryTheory.Functor.LaxMonoidal.whiskerRight_tensorUnit_comp_rightUnitor_hom
      (Scheme.Modules.pullback b)
      (𝟙 ((Scheme.Modules.pullback b).obj g.deformationCartier.toInvertibleSheaf.obj))
    rw [AlgebraicGeometry.Scheme.Modules.pullback_ε] at hh
    simpa using hh.symm
  have hclaim : ∀ b : (Grp.X T ⊗ Wbl).left ⟶ Wbl.left,
      (Scheme.Modules.pullbackObjUnitIso b).inv ≫ (Scheme.Modules.pullback b).map sigmaMor ≫
        ((Scheme.Modules.pullback b).map
          (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
            g.deformationCartier.toInvertibleSheaf)) ≫
        ((Scheme.Modules.pullback b).ihomComparison
          g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
        (ihom ((Scheme.Modules.pullback b).obj
          g.deformationCartier.toInvertibleSheaf.obj)).map
          (Scheme.Modules.pullbackObjUnitIso b).hom) =
      MonoidalClosed.curry
        ((rightUnitor ((Scheme.Modules.pullback b).obj
          g.deformationCartier.toInvertibleSheaf.obj)).hom ≫
        (Scheme.Modules.pullback b).map iota ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom) := by
    intro b
    have hsig : sigmaMor =
        MonoidalClosed.curry ((rightUnitor
          g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota) ≫
        eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
          g.deformationCartier.toInvertibleSheaf).symm := rfl
    rw [hsig, Functor.map_comp]
    have hmid : ((Scheme.Modules.pullback b).map
        (MonoidalClosed.curry ((rightUnitor
          g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota)) ≫
        (Scheme.Modules.pullback b).map
          (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
            g.deformationCartier.toInvertibleSheaf).symm)) ≫
        ((Scheme.Modules.pullback b).map
          (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
            g.deformationCartier.toInvertibleSheaf)) ≫
        (((Scheme.Modules.pullback b).ihomComparison
          g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
        (ihom ((Scheme.Modules.pullback b).obj
          g.deformationCartier.toInvertibleSheaf.obj)).map
          (Scheme.Modules.pullbackObjUnitIso b).hom)) =
      (Scheme.Modules.pullback b).map
        (MonoidalClosed.curry ((rightUnitor
          g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota)) ≫
        (((Scheme.Modules.pullback b).ihomComparison
          g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
        (ihom ((Scheme.Modules.pullback b).obj
          g.deformationCartier.toInvertibleSheaf.obj)).map
          (Scheme.Modules.pullbackObjUnitIso b).hom) := by
      have hmid0 : ((Scheme.Modules.pullback b).map
          (MonoidalClosed.curry ((rightUnitor
            g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota)) ≫
          (Scheme.Modules.pullback b).map
            (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
              g.deformationCartier.toInvertibleSheaf).symm)) ≫
          (Scheme.Modules.pullback b).map
            (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
              g.deformationCartier.toInvertibleSheaf)) =
        (Scheme.Modules.pullback b).map
          (MonoidalClosed.curry ((rightUnitor
            g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota)) := by
        have e1 : (MonoidalClosed.curry ((rightUnitor
              g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota) ≫
            eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
              g.deformationCartier.toInvertibleSheaf).symm) ≫
            eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
              g.deformationCartier.toInvertibleSheaf) =
          MonoidalClosed.curry ((rightUnitor
            g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota) :=
          (Category.assoc _ _ _).trans
            ((congrArg (MonoidalClosed.curry ((rightUnitor
                  g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota) ≫ ·)
                (show eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                    g.deformationCartier.toInvertibleSheaf).symm ≫
                  eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                    g.deformationCartier.toInvertibleSheaf) = 𝟙 _ by
                  exact Iso.inv_hom_id (eqToIso
                    (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                      g.deformationCartier.toInvertibleSheaf)))).trans
              (Category.comp_id _))
        exact (congrArg (· ≫ (Scheme.Modules.pullback b).map
            (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
              g.deformationCartier.toInvertibleSheaf)))
          (Functor.map_comp _ _ _).symm).trans
          ((Functor.map_comp _ _ _).symm.trans (congrArg _ e1))
      rw [← Category.assoc, hmid0]
      exact rfl
    rw [hmid]
    rw [show ((Scheme.Modules.pullback b).map
        (MonoidalClosed.curry ((rightUnitor
          g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota)) ≫
        ((Scheme.Modules.pullback b).ihomComparison
          g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
        (ihom ((Scheme.Modules.pullback b).obj
          g.deformationCartier.toInvertibleSheaf.obj)).map
          (Scheme.Modules.pullbackObjUnitIso b).hom) =
      MonoidalClosed.curry (Functor.LaxMonoidal.μ (Scheme.Modules.pullback b)
        g.deformationCartier.toInvertibleSheaf.obj (𝟙_ Wbl.left.Modules) ≫
        (Scheme.Modules.pullback b).map
          ((rightUnitor g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota) ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom) from ?_]
    · apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_curry, Functor.map_comp]
      simp only [Category.assoc]
      rw [← Category.assoc (Functor.LaxMonoidal.μ (Scheme.Modules.pullback b)
          g.deformationCartier.toInvertibleSheaf.obj (𝟙_ Wbl.left.Modules))
        ((Scheme.Modules.pullback b).map (rightUnitor
          g.deformationCartier.toInvertibleSheaf.obj).hom)
        ((Scheme.Modules.pullback b).map iota ≫
          (Scheme.Modules.pullbackObjUnitIso b).hom), ← Category.assoc]
      exact congrArg (· ≫ ((Scheme.Modules.pullback b).map iota ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom)) (hunitlaw b)
    · rw [← Category.assoc, hkey b ((rightUnitor
        g.deformationCartier.toInvertibleSheaf.obj).hom ≫ iota)]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_curry, Category.assoc]
  let aS : (Grp.X T ⊗ Wbl).left ⟶ Wbl.left :=
    (ModObj.smul (M := Grp.X T) (X := Wbl)).left
  let qS : (Grp.X T ⊗ Wbl).left ⟶ Wbl.left := (snd (Grp.X T) Wbl).left
  letI : ModObj (Grp.X T) (Over.mk Wbl.hom) := actBl
  have hdual' : ((Scheme.Modules.pullback aS).map
        (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
          g.deformationCartier.toInvertibleSheaf)) ≫
      ((Scheme.Modules.pullback aS).ihomComparison
        g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
      (ihom ((Scheme.Modules.pullback aS).obj
        g.deformationCartier.toInvertibleSheaf.obj)).map
        (Scheme.Modules.pullbackObjUnitIso aS).hom) ≫
      (MonoidalClosed.pre h.idealLinearization.pullbackIso.inv).app
        (𝟙_ (Grp.X T ⊗ Wbl).left.Modules) =
    h.divisorLinearization.pullbackIso.hom ≫
      ((Scheme.Modules.pullback qS).map
        (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
          g.deformationCartier.toInvertibleSheaf)) ≫
      ((Scheme.Modules.pullback qS).ihomComparison
        g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
      (ihom ((Scheme.Modules.pullback qS).obj
        g.deformationCartier.toInvertibleSheaf.obj)).map
        (Scheme.Modules.pullbackObjUnitIso qS).hom) :=
    h.divisorLinearization_dual
  have hincl' : h.idealLinearization.pullbackIso.hom ≫
      (Scheme.Modules.pullback qS).map iota ≫
      (Scheme.Modules.pullbackObjUnitIso qS).hom =
    (Scheme.Modules.pullback aS).map iota ≫
      (Scheme.Modules.pullbackObjUnitIso aS).hom :=
    h.idealLinearization_inclusion
  have hincl_inv : h.idealLinearization.pullbackIso.inv ≫
      (Scheme.Modules.pullback aS).map iota ≫
      (Scheme.Modules.pullbackObjUnitIso aS).hom =
    (Scheme.Modules.pullback qS).map iota ≫
      (Scheme.Modules.pullbackObjUnitIso qS).hom := by
    have hh := congrArg (fun φ => h.idealLinearization.pullbackIso.inv ≫ φ)
      hincl'.symm
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using hh
  have happ : IsIso (((Scheme.Modules.pullback qS).ihomComparison
      g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules)) := by
    have hiso : IsIso ((Scheme.Modules.pullback qS).ihomComparison
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
          Wbl.left).obj g.deformationCartier.toInvertibleSheaf).obj) :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isIso_pullback_ihomComparison _ _
    exact (NatTrans.isIso_iff_isIso_app _).mp hiso _
  haveI : IsIso (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
      g.deformationCartier.toInvertibleSheaf)) :=
    ⟨eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
        g.deformationCartier.toInvertibleSheaf).symm,
     Iso.hom_inv_id (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
        g.deformationCartier.toInvertibleSheaf)),
     Iso.inv_hom_id (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
        g.deformationCartier.toInvertibleSheaf))⟩
  have hmap1 : IsIso ((Scheme.Modules.pullback qS).map
      (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
        g.deformationCartier.toInvertibleSheaf))) :=
    Functor.map_isIso _ _
  have hmap2 : IsIso ((ihom ((Scheme.Modules.pullback qS).obj
      g.deformationCartier.toInvertibleSheaf.obj)).map
      (Scheme.Modules.pullbackObjUnitIso qS).hom) :=
    Functor.map_isIso _ _
  haveI : IsIso ((Scheme.Modules.pullback qS).map
      (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
        g.deformationCartier.toInvertibleSheaf)) ≫
    ((Scheme.Modules.pullback qS).ihomComparison
      g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
    (ihom ((Scheme.Modules.pullback qS).obj
      g.deformationCartier.toInvertibleSheaf.obj)).map
      (Scheme.Modules.pullbackObjUnitIso qS).hom) :=
    IsIso.comp_isIso' hmap1 (IsIso.comp_isIso' happ hmap2)
  have hEq : (Scheme.Modules.pullbackObjUnitIso aS).inv ≫
      (Scheme.Modules.pullback aS).map sigmaMor ≫
      h.divisorLinearization.pullbackIso.hom =
    (Scheme.Modules.pullbackObjUnitIso qS).inv ≫
      (Scheme.Modules.pullback qS).map sigmaMor := by
    rw [← cancel_mono ((Scheme.Modules.pullback qS).map
      (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
        g.deformationCartier.toInvertibleSheaf)) ≫
    ((Scheme.Modules.pullback qS).ihomComparison
      g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
    (ihom ((Scheme.Modules.pullback qS).obj
      g.deformationCartier.toInvertibleSheaf.obj)).map
      (Scheme.Modules.pullbackObjUnitIso qS).hom)]
    calc ((Scheme.Modules.pullbackObjUnitIso aS).inv ≫
          (Scheme.Modules.pullback aS).map sigmaMor ≫
          h.divisorLinearization.pullbackIso.hom) ≫
        ((Scheme.Modules.pullback qS).map
          (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
            g.deformationCartier.toInvertibleSheaf)) ≫
        ((Scheme.Modules.pullback qS).ihomComparison
          g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
        (ihom ((Scheme.Modules.pullback qS).obj
          g.deformationCartier.toInvertibleSheaf.obj)).map
          (Scheme.Modules.pullbackObjUnitIso qS).hom)
      = (Scheme.Modules.pullbackObjUnitIso aS).inv ≫
          (Scheme.Modules.pullback aS).map sigmaMor ≫
          (((Scheme.Modules.pullback aS).map
            (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
              g.deformationCartier.toInvertibleSheaf)) ≫
          ((Scheme.Modules.pullback aS).ihomComparison
            g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
          (ihom ((Scheme.Modules.pullback aS).obj
            g.deformationCartier.toInvertibleSheaf.obj)).map
            (Scheme.Modules.pullbackObjUnitIso aS).hom) ≫
          (MonoidalClosed.pre h.idealLinearization.pullbackIso.inv).app
            (𝟙_ (Grp.X T ⊗ Wbl).left.Modules)) := by
              simpa only [Category.assoc] using congrArg (fun φ => (Scheme.Modules.pullbackObjUnitIso aS).inv ≫ (Scheme.Modules.pullback aS).map sigmaMor ≫ φ) hdual'.symm
    _ = MonoidalClosed.curry ((rightUnitor ((Scheme.Modules.pullback aS).obj
            g.deformationCartier.toInvertibleSheaf.obj)).hom ≫
          (Scheme.Modules.pullback aS).map iota ≫
          (Scheme.Modules.pullbackObjUnitIso aS).hom) ≫
          (MonoidalClosed.pre h.idealLinearization.pullbackIso.inv).app
            (𝟙_ (Grp.X T ⊗ Wbl).left.Modules) := by
              simpa only [Category.assoc] using congrArg (· ≫ (MonoidalClosed.pre h.idealLinearization.pullbackIso.inv).app (𝟙_ (Grp.X T ⊗ Wbl).left.Modules)) (hclaim aS)
    _ = MonoidalClosed.curry ((rightUnitor ((Scheme.Modules.pullback qS).obj
            g.deformationCartier.toInvertibleSheaf.obj)).hom ≫
          (Scheme.Modules.pullback qS).map iota ≫
          (Scheme.Modules.pullbackObjUnitIso qS).hom) := by
              rw [MonoidalClosed.curry_pre_app]
              congr 1
              rw [← Category.assoc, MonoidalCategory.rightUnitor_naturality]
              simp only [Category.assoc]
              exact congrArg ((rightUnitor ((Scheme.Modules.pullback qS).obj g.deformationCartier.toInvertibleSheaf.obj)).hom ≫ ·) hincl_inv
    _ = ((Scheme.Modules.pullbackObjUnitIso qS).inv ≫
          (Scheme.Modules.pullback qS).map sigmaMor) ≫
        ((Scheme.Modules.pullback qS).map
          (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
            g.deformationCartier.toInvertibleSheaf)) ≫
        ((Scheme.Modules.pullback qS).ihomComparison
          g.deformationCartier.toInvertibleSheaf.obj).app (𝟙_ Wbl.left.Modules) ≫
        (ihom ((Scheme.Modules.pullback qS).obj
          g.deformationCartier.toInvertibleSheaf.obj)).map
          (Scheme.Modules.pullbackObjUnitIso qS).hom) := by
              simpa only [Category.assoc] using (hclaim qS).symm
  exact hEq

/-- The coordinate, in a second rank-one frame, of the image of a first frame's basis
section under a module isomorphism is a unit multiple of the second basis section, so its
value at a complex point of the overlap is nonzero. -/
theorem evaluate_pullbackIsoFrameCoordinate_ne_zero
    {Y : Over (Spec (CommRingCat.of ℂ))} (z : ComplexPoint Y) (M₁ M₂ : Y.left.Modules)
    {V₁ V₂ U : Y.left.Opens}
    (e₁ : SheafOfModules.free (R := Y.left.ringCatSheaf.over V₁) PUnit ≅ M₁.over V₁)
    (e₂ : SheafOfModules.free (R := Y.left.ringCatSheaf.over V₂) PUnit ≅ M₂.over V₂)
    (i₁ : U ⟶ V₁) (i₂ : U ⟶ V₂) (ψ : M₁ ≅ M₂) (hzU : z ∈ Point.overOpen U) :
    Point.evaluate U (Scheme.Modules.trivializationCoordinate M₂ e₂ i₂
      (ψ.hom.app U (M₁.presheaf.map i₁.op
        (Scheme.Modules.trivializationGenerator M₁ e₁)))) z ≠ 0 := by
  let linOver : M₁.over V₁ ≅ M₂.over V₁ := (SheafOfModules.overFunctor _ V₁).mapIso ψ
  let e12 : SheafOfModules.free (R := Y.left.ringCatSheaf.over V₁) PUnit ≅ M₂.over V₁ :=
    e₁ ≪≫ linOver
  have hcoord_e12 : ∀ s : Γ(M₂, V₁),
      Scheme.Modules.trivializationCoordinate M₂ e12 (𝟙 V₁) s =
        Scheme.Modules.trivializationCoordinate M₁ e₁ (𝟙 V₁)
          (linOver.inv.val.app (Opposite.op (Over.mk (𝟙 V₁))) s) := by
    intro s
    have hci : Scheme.Modules.trivializationCoordinateIso M₂ e12 =
        linOver.symm ≪≫ Scheme.Modules.trivializationCoordinateIso M₁ e₁ := by
      have h1 : e12 = TauCeti.SheafOfModules.freePUnitIsoUnit
          (Y.left.ringCatSheaf.over V₁) ≪≫
          ((TauCeti.SheafOfModules.freePUnitIsoUnit
            (Y.left.ringCatSheaf.over V₁)).symm ≪≫ e₁ ≪≫ linOver) := by
        show (e₁ ≪≫ linOver) = _
        simp [← Iso.trans_assoc]
      have h2 : e₁ = TauCeti.SheafOfModules.freePUnitIsoUnit
          (Y.left.ringCatSheaf.over V₁) ≪≫
          ((TauCeti.SheafOfModules.freePUnitIsoUnit
            (Y.left.ringCatSheaf.over V₁)).symm ≪≫ e₁) := by
        simp [← Iso.trans_assoc]
      rw [h1, h2, Scheme.Modules.trivializationCoordinateIso_freePUnitIsoUnit_trans,
        Scheme.Modules.trivializationCoordinateIso_freePUnitIsoUnit_trans]
      simp [Iso.trans_symm, Iso.trans_assoc]
    rw [Scheme.Modules.trivializationCoordinate_apply M₂ e12 (𝟙 V₁) s, hci,
      Scheme.Modules.trivializationCoordinate_apply M₁ e₁ (𝟙 V₁)
        (linOver.inv.val.app (Opposite.op (Over.mk (𝟙 V₁))) s)]
    simp
    rfl
  have hgen12 : Scheme.Modules.trivializationGenerator M₂ e12 =
      ψ.hom.app V₁ (Scheme.Modules.trivializationGenerator M₁ e₁) := by
    apply (Scheme.Modules.trivializationCoordinate M₂ e12 (𝟙 V₁)).injective
    rw [Scheme.Modules.trivializationCoordinate_trivializationGenerator, hcoord_e12]
    have hinv : linOver.inv.val.app (Opposite.op (Over.mk (𝟙 V₁)))
        (ψ.hom.app V₁ (Scheme.Modules.trivializationGenerator M₁ e₁)) =
        Scheme.Modules.trivializationGenerator M₁ e₁ := by
      show ψ.inv.app V₁ (ψ.hom.app V₁
        (Scheme.Modules.trivializationGenerator M₁ e₁)) =
        Scheme.Modules.trivializationGenerator M₁ e₁
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
        Scheme.Modules.Hom.id_app]
      rfl
    rw [hinv]
    exact (Scheme.Modules.trivializationCoordinate_trivializationGenerator M₁ e₁).symm
  obtain ⟨u, hu, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M₂ e12 e₂
    i₁ i₂
  have hcoord1 : Scheme.Modules.trivializationCoordinate M₂ e₂ i₂
      (M₂.presheaf.map i₁.op (Scheme.Modules.trivializationGenerator M₂ e12)) =
      (u : Γ(Y.left, U)) := by
    rw [hu, LinearEquiv.map_smul,
      Scheme.Modules.trivializationCoordinate_map_trivializationGenerator, smul_eq_mul, mul_one]
  have hmapgen : M₂.presheaf.map i₁.op
      (ψ.hom.app V₁ (Scheme.Modules.trivializationGenerator M₁ e₁)) =
      ψ.hom.app U (M₁.presheaf.map i₁.op
        (Scheme.Modules.trivializationGenerator M₁ e₁)) :=
    (ψ.hom.mapPresheaf.naturality_apply i₁.op
      (Scheme.Modules.trivializationGenerator M₁ e₁)).symm
  have hd1 : Point.evaluate U (Scheme.Modules.trivializationCoordinate M₂ e₂ i₂
      (ψ.hom.app U (M₁.presheaf.map i₁.op
        (Scheme.Modules.trivializationGenerator M₁ e₁)))) z =
      Point.evaluate U (u : Γ(Y.left, U)) z := by
    rw [← hmapgen, ← hgen12]
    exact congrArg (fun s : Γ(Y.left, U) => Point.evaluate U s z) hcoord1
  rw [hd1, ← Point.evaluationHom_apply U ⟨z, hzU⟩]
  exact (u.isUnit.map _).ne_zero

/-- Evaluation at the identity point of the base, in a frame of the pullback of a module
along a complex point, is scalar-linear over the identification of global functions on
`Spec ℂ` with `ℂ`, pulls sections back from the overlap open by evaluating their frame
coordinate, and does not vanish on the pulled-back basis section. -/
theorem pointFrameEvaluation
    {Y : Over S} (z : ComplexPoint Y) (M : Y.left.Modules)
    {V U : Y.left.Opens}
    (e : SheafOfModules.free (R := Y.left.ringCatSheaf.over V) PUnit ≅ M.over V)
    (iU : U ⟶ V) (hzU : z ∈ Point.overOpen U) (htop : ⊤ ≤ z.left ⁻¹ᵁ U)
    (eZ : SheafOfModules.free
      (R := (Over.mk (𝟙 S)).left.ringCatSheaf.over (z.left ⁻¹ᵁ V)) PUnit ≅
      ((Scheme.Modules.pullback z.left).obj M).over (z.left ⁻¹ᵁ V)) :
    (∀ (r : Γ((Over.mk (𝟙 S)).left, ⊤)) (s : Γ((Scheme.Modules.pullback z.left).obj M, ⊤)),
      Point.evaluate (z.left ⁻¹ᵁ V)
        (Scheme.Modules.trivializationCoordinate ((Scheme.Modules.pullback z.left).obj M) eZ
          (𝟙 (z.left ⁻¹ᵁ V))
          (((Scheme.Modules.pullback z.left).obj M).presheaf.map (homOfLE le_top).op (r • s)))
        (𝟙 (Over.mk (𝟙 S))) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom r *
        Point.evaluate (z.left ⁻¹ᵁ V)
          (Scheme.Modules.trivializationCoordinate ((Scheme.Modules.pullback z.left).obj M) eZ
            (𝟙 (z.left ⁻¹ᵁ V))
            (((Scheme.Modules.pullback z.left).obj M).presheaf.map (homOfLE le_top).op s))
          (𝟙 (Over.mk (𝟙 S)))) ∧
    (∀ sU : Γ(M, U),
      Point.evaluate (z.left ⁻¹ᵁ V)
        (Scheme.Modules.trivializationCoordinate ((Scheme.Modules.pullback z.left).obj M) eZ
          (𝟙 (z.left ⁻¹ᵁ V))
          (((Scheme.Modules.pullback z.left).obj M).presheaf.map (homOfLE le_top).op
            (z.left.pullbackSectionsLE M U ⊤ htop sU)))
        (𝟙 (Over.mk (𝟙 S))) =
      Point.evaluate (z.left ⁻¹ᵁ V)
        (Scheme.Modules.trivializationCoordinate ((Scheme.Modules.pullback z.left).obj M) eZ
          (𝟙 (z.left ⁻¹ᵁ V))
          (((Scheme.Modules.pullback z.left).obj M).presheaf.map (homOfLE le_top).op
            (z.left.pullbackSectionsLE M U ⊤ htop
              (M.presheaf.map iU.op (Scheme.Modules.trivializationGenerator M e)))))
        (𝟙 (Over.mk (𝟙 S))) *
      Point.evaluate U (Scheme.Modules.trivializationCoordinate M e iU sU) z) ∧
    Point.evaluate (z.left ⁻¹ᵁ V)
      (Scheme.Modules.trivializationCoordinate ((Scheme.Modules.pullback z.left).obj M) eZ
        (𝟙 (z.left ⁻¹ᵁ V))
        (((Scheme.Modules.pullback z.left).obj M).presheaf.map (homOfLE le_top).op
          (z.left.pullbackSectionsLE M U ⊤ htop
            (M.presheaf.map iU.op (Scheme.Modules.trivializationGenerator M e)))))
      (𝟙 (Over.mk (𝟙 S))) ≠ 0 := by
  let ptS : ComplexPoint (Over.mk (𝟙 S)) := 𝟙 _
  let Nz := (Scheme.Modules.pullback z.left).obj M
  let Wz : (Over.mk (𝟙 S)).left.Opens := z.left ⁻¹ᵁ V
  let genM : Γ(M, V) := Scheme.Modules.trivializationGenerator M e
  let φ : Γ(Nz, ⊤) → ℂ := fun s => Point.evaluate Wz
    (Scheme.Modules.trivializationCoordinate Nz eZ (𝟙 Wz)
      (Nz.presheaf.map (homOfLE le_top).op s)) ptS
  have hptmem : ptS ∈ Point.overOpen Wz := by
    show ptS.underlying ∈ Wz
    have h1 : z.left ptS.underlying ∈ V := by
      letI : Subsingleton ↥(Over.mk (𝟙 S)).left :=
        inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of ℂ)))
      have hx : ptS.underlying = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      have hxx : z.left ptS.underlying = z.underlying := by rw [hx]; rfl
      rw [hxx]
      exact iU.le hzU
    exact h1
  have hΓeval : ∀ r : Γ((Over.mk (𝟙 S)).left, ⊤),
      Point.evaluate ⊤ r ptS = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom r := by
    intro r
    rw [AlgebraicGeometry.ComplexPoint.evaluate_top_eq_appTop]
    congr 1
  have hgen_ne : φ (z.left.pullbackSectionsLE M U ⊤ htop
      (M.presheaf.map iU.op genM)) ≠ 0 := by
    have hptmemInf : ptS ∈ Point.overOpen (z.left ⁻¹ᵁ V ⊓ Wz) := ⟨hptmem, hptmem⟩
    have hzmem : (𝟙 (Over.mk (𝟙 S))) ∈
        Point.overOpen ((𝟙 ((Over.mk (𝟙 S)).left)) ⁻¹ᵁ (z.left ⁻¹ᵁ V ⊓ Wz)) :=
      ⟨hptmem, hptmem⟩
    have hunit := pullbackFrameCoordinate_isUnit (𝟙 ((Over.mk (𝟙 S)).left)) z.left M e
      (by
        intro x
        letI : Subsingleton ↥(Over.mk (𝟙 S)).left :=
          inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of ℂ)))
        have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
        have hxx : z.left ((𝟙 ((Over.mk (𝟙 S)).left)) x) = z.underlying := by
          rw [hx]; rfl
        rw [hxx]
        exact iU.le hzU) eZ
    have h1 : IsUnit (Point.evaluate ((𝟙 ((Over.mk (𝟙 S)).left)) ⁻¹ᵁ (z.left ⁻¹ᵁ V ⊓ Wz))
        (Scheme.Hom.app (𝟙 ((Over.mk (𝟙 S)).left)) (z.left ⁻¹ᵁ V ⊓ Wz)
          (Scheme.Modules.trivializationCoordinate Nz eZ
            (TopologicalSpace.Opens.infLERight (z.left ⁻¹ᵁ V) Wz)
            (Nz.presheaf.map (TopologicalSpace.Opens.infLELeft (z.left ⁻¹ᵁ V) Wz).op
              (((Scheme.Modules.pullbackPushforwardAdjunction z.left).unit.app M).app V
                (Scheme.Modules.trivializationGenerator M e)))))
        (𝟙 (Over.mk (𝟙 S)))) := by
      rw [← Point.evaluationHom_apply _ ⟨(𝟙 (Over.mk (𝟙 S))), hzmem⟩]
      exact hunit.map _
    have hWzU : Wz ≤ z.left ⁻¹ᵁ U := le_top.trans htop
    have hsec : Nz.presheaf.map (homOfLE le_top).op
        (z.left.pullbackSectionsLE M U ⊤ htop
          (M.presheaf.map iU.op genM)) =
        ((Scheme.Modules.pullbackPushforwardAdjunction z.left).unit.app M).app V genM := by
      rw [Scheme.Hom.presheaf_map_pullbackSectionsLE]
      show z.left.pullbackSectionsLE M U Wz hWzU
          (M.presheaf.map iU.op genM) = _
      rw [Scheme.Hom.pullbackSectionsLE_map z.left M V Wz le_rfl
          iU hWzU genM,
        Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
      have hmorph : (homOfLE (le_rfl : Wz ≤ z.left ⁻¹ᵁ V)).op = 𝟙 (Opposite.op Wz) :=
        Subsingleton.elim _ _
      rw [hmorph]
      exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _) _
    have hcoordsec : Scheme.Modules.trivializationCoordinate Nz eZ
        (TopologicalSpace.Opens.infLERight (z.left ⁻¹ᵁ V) Wz)
        (Nz.presheaf.map (TopologicalSpace.Opens.infLELeft (z.left ⁻¹ᵁ V) Wz).op
          (((Scheme.Modules.pullbackPushforwardAdjunction z.left).unit.app M).app V genM)) =
        (Over.mk (𝟙 S)).left.presheaf.map (TopologicalSpace.Opens.infLERight (z.left ⁻¹ᵁ V) Wz).op
          (Scheme.Modules.trivializationCoordinate Nz eZ (𝟙 Wz)
            (((Scheme.Modules.pullbackPushforwardAdjunction z.left).unit.app M).app V genM)) := by
      exact Scheme.Modules.trivializationCoordinate_map Nz eZ (𝟙 Wz)
        (TopologicalSpace.Opens.infLELeft (z.left ⁻¹ᵁ V) Wz) _
    have hev : φ (z.left.pullbackSectionsLE M U ⊤ htop
        (M.presheaf.map iU.op genM)) = Point.evaluate (z.left ⁻¹ᵁ V ⊓ Wz)
        (Scheme.Modules.trivializationCoordinate Nz eZ
          (TopologicalSpace.Opens.infLERight (z.left ⁻¹ᵁ V) Wz)
          (Nz.presheaf.map (TopologicalSpace.Opens.infLELeft (z.left ⁻¹ᵁ V) Wz).op
            (((Scheme.Modules.pullbackPushforwardAdjunction z.left).unit.app M).app V
              genM))) ptS := by
      show Point.evaluate Wz (Scheme.Modules.trivializationCoordinate Nz eZ (𝟙 Wz)
          (Nz.presheaf.map (homOfLE le_top).op
            (z.left.pullbackSectionsLE M U ⊤ htop
              (M.presheaf.map iU.op genM)))) ptS = _
      rw [hsec, hcoordsec]
      exact Point.evaluate_res inf_le_right _ ptS hptmemInf
    have hev2 : Point.evaluate (z.left ⁻¹ᵁ V ⊓ Wz)
        (Scheme.Modules.trivializationCoordinate Nz eZ
          (TopologicalSpace.Opens.infLERight (z.left ⁻¹ᵁ V) Wz)
          (Nz.presheaf.map (TopologicalSpace.Opens.infLELeft (z.left ⁻¹ᵁ V) Wz).op
            (((Scheme.Modules.pullbackPushforwardAdjunction z.left).unit.app M).app V
              genM))) ptS =
        Point.evaluate ((Over.Hom.left (𝟙 (Over.mk (𝟙 S)))) ⁻¹ᵁ (z.left ⁻¹ᵁ V ⊓ Wz))
          (Scheme.Hom.app (Over.Hom.left (𝟙 (Over.mk (𝟙 S)))) (z.left ⁻¹ᵁ V ⊓ Wz)
            (Scheme.Modules.trivializationCoordinate Nz eZ
              (TopologicalSpace.Opens.infLERight (z.left ⁻¹ᵁ V) Wz)
              (Nz.presheaf.map (TopologicalSpace.Opens.infLELeft (z.left ⁻¹ᵁ V) Wz).op
                (((Scheme.Modules.pullbackPushforwardAdjunction z.left).unit.app M).app V
                  genM)))) (𝟙 (Over.mk (𝟙 S))) := by
      rw [← Point.evaluate_map (𝟙 (Over.mk (𝟙 S))) _ _ (𝟙 (Over.mk (𝟙 S)))]
      congr 1
    rw [hev, hev2]
    exact h1.ne_zero
  have hφ_smul : ∀ (r : Γ((Over.mk (𝟙 S)).left, ⊤)) (s : Γ(Nz, ⊤)),
      φ (r • s) = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom r * φ s := by
    intro r s
    show Point.evaluate Wz (Scheme.Modules.trivializationCoordinate Nz eZ (𝟙 Wz)
        (Nz.presheaf.map (homOfLE le_top).op (r • s))) ptS =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom r * φ s
    rw [show Nz.presheaf.map (homOfLE (le_top : Wz ≤ ⊤)).op (r • s) =
        ((Over.mk (𝟙 S)).left.presheaf.map (homOfLE (le_top : Wz ≤ ⊤)).op r) •
          Nz.presheaf.map (homOfLE (le_top : Wz ≤ ⊤)).op s from
        PresheafOfModules.map_smul Nz.val (homOfLE (le_top : Wz ≤ ⊤)).op r s,
      LinearEquiv.map_smul, smul_eq_mul,
      ← Point.evaluationHom_apply Wz ⟨ptS, hptmem⟩, map_mul, Point.evaluationHom_apply,
      Point.evaluationHom_apply, ← Point.evaluate_res (le_top : Wz ≤ ⊤) r ptS hptmem, hΓeval]
  have hφ_pull : ∀ sU : Γ(M, U),
      φ (z.left.pullbackSectionsLE M U ⊤ htop sU) =
        φ (z.left.pullbackSectionsLE M U ⊤ htop (M.presheaf.map iU.op genM)) *
          Point.evaluate U (Scheme.Modules.trivializationCoordinate M e iU sU) z := by
    intro sU
    have hexp : sU = (Scheme.Modules.trivializationCoordinate M e iU sU) •
        M.presheaf.map iU.op genM :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M e iU sU
    have hΓapp : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((z.left.appLE U ⊤ htop).hom
          (Scheme.Modules.trivializationCoordinate M e iU sU)) =
        Point.evaluate U (Scheme.Modules.trivializationCoordinate M e iU sU) z := by
      rw [← hΓeval]
      have hmap := Point.evaluate_map z U
        (Scheme.Modules.trivializationCoordinate M e iU sU) ptS
      rw [show Point.map z ptS = z from by
        simp only [AlgebraicGeometry.Point.map]
        exact CategoryTheory.Category.id_comp z] at hmap
      rw [hmap, Point.evaluate_res htop _ ptS trivial]
      rfl
    conv_lhs => rw [hexp]
    rw [map_smulₛₗ, hφ_smul, hΓapp, mul_comm]
  exact ⟨hφ_smul, hφ_pull, hgen_ne⟩

set_option backward.isDefEq.respectTransparency false in
/-- Given the coherent invariance of the curried inclusion section, its evaluated
values are equivariant for the analytic linearization of `O(D̂)`. -/
theorem canonicalSectionEquivariantOfInvariant
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : G[X,I]) (h : DegenerationHyperplaneClasses g) :
    let Wbl : Over S := Bl[X ⊗ Pline, C[X,I]]
    let actBl : ModObj (Grp.X T) Wbl :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI : ModObj (Grp.X T) Wbl := actBl
    letI : ModObj (Grp.X T) (Over.mk Wbl.hom) := actBl
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Wbl) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let core := topologicalLineBundleOnPoints Wbl
      (g.deformationCartier.toInvertibleSheaf.dual).obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        (g.deformationCartier.toInvertibleSheaf.dual).obj)
    let Edata := (masterBlowupCentre X I).exceptionalDivisor
    let iota : g.deformationCartier.toInvertibleSheaf.obj ⟶ 𝟙_ Wbl.left.Modules :=
      eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ Edata.sheafι
    let sigmaMor : 𝟙_ Wbl.left.Modules ⟶ (g.deformationCartier.toInvertibleSheaf.dual).obj :=
      MonoidalClosed.curry ((rightUnitor _).hom ≫ iota) ≫
        eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj _).symm
    let sigma := Scheme.Modules.unitHomEquivTop _ sigmaMor
    let tfr := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      (g.deformationCartier.toInvertibleSheaf.dual).obj
    let aS : (Grp.X T ⊗ Wbl).left ⟶ Wbl.left := (ModObj.smul (M := Grp.X T) (X := Wbl)).left
    let qS : (Grp.X T ⊗ Wbl).left ⟶ Wbl.left := (snd (Grp.X T) Wbl).left
    ((Scheme.Modules.pullbackObjUnitIso aS).inv ≫
        (Scheme.Modules.pullback aS).map sigmaMor ≫
        h.divisorLinearization.pullbackIso.hom =
      (Scheme.Modules.pullbackObjUnitIso qS).inv ≫
        (Scheme.Modules.pullback qS).map sigmaMor) →
    ∀ (t : ℂˣ) (y : ComplexPoint Wbl),
      h.analyticDivisor.lift t y
        ((Point.evaluate (tfr.X (core.indexAt y))
          (Scheme.Modules.trivializationCoordinate _
            (tfr.iso (core.indexAt y)) (𝟙 _)
            ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
              (homOfLE le_top).op sigma)) y : ℂ)) =
      ((Point.evaluate (tfr.X (core.indexAt (t • y)))
        (Scheme.Modules.trivializationCoordinate _
          (tfr.iso (core.indexAt (t • y))) (𝟙 _)
          ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
            (homOfLE le_top).op sigma)) (t • y) : ℂ)) := by
  intro Wbl actBl core Edata iota sigmaMor sigma tfr aS qS hcoh t y
  letI : ModObj (Grp.X T) (Over.mk Wbl.hom) := actBl
  letI : ModObj (Grp.X T) Wbl := actBl
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Wbl) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let Lobj := (g.deformationCartier.toInvertibleSheaf.dual).obj
  let fA : (Grp.X T ⊗ Wbl) ⟶ Wbl := ModObj.smul (M := Grp.X T) (X := Wbl)
  let fQ : (Grp.X T ⊗ Wbl) ⟶ Wbl := snd (Grp.X T) Wbl
  let i := core.indexAt y
  let j := core.indexAt (t • y)
  let Vq : (Grp.X T ⊗ Wbl).left.Opens := qS ⁻¹ᵁ tfr.X i
  let Va : (Grp.X T ⊗ Wbl).left.Opens := aS ⁻¹ᵁ tfr.X j
  let U : (Grp.X T ⊗ Wbl).left.Opens := Vq ⊓ Va
  let tPoint : ComplexPoint (Grp.X T) :=
    toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
  let zPt : ComplexPoint (Grp.X T ⊗ Wbl) := CartesianMonoidalCategory.lift tPoint y
  let sigAt (k : tfr.I) : Γ(Lobj, tfr.X k) :=
    Lobj.presheaf.map (homOfLE le_top).op sigma
  let Na := (Scheme.Modules.pullback aS).obj Lobj
  let Nq := (Scheme.Modules.pullback qS).obj Lobj
  let eQ : SheafOfModules.free (R := (Grp.X T ⊗ Wbl).left.ringCatSheaf.over Vq) PUnit ≅
      Nq.over Vq :=
    (Scheme.Modules.overIsoFreeOfRestrictIsoFree _ _
      ((Scheme.Modules.unitIsoRestrictPullback qS le_rfl
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict (tfr.iso i))).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm
  let eA : SheafOfModules.free (R := (Grp.X T ⊗ Wbl).left.ringCatSheaf.over Va) PUnit ≅
      Na.over Va :=
    (Scheme.Modules.overIsoFreeOfRestrictIsoFree _ _
      ((Scheme.Modules.unitIsoRestrictPullback aS le_rfl
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict (tfr.iso j))).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm
  let sigA : Γ(Na, Va) := aS.pullbackSections Lobj (tfr.X j) (sigAt j)
  let sigQ : Γ(Nq, Vq) := qS.pullbackSections Lobj (tfr.X i) (sigAt i)
  let sigAU : Γ(Na, U) := Na.presheaf.map (TopologicalSpace.Opens.infLERight Vq Va).op sigA
  let sigQU : Γ(Nq, U) := Nq.presheaf.map (TopologicalSpace.Opens.infLELeft Vq Va).op sigQ
  let genA : Γ(Na, Va) := Scheme.Modules.trivializationGenerator Na eA
  let genQ : Γ(Nq, Vq) := Scheme.Modules.trivializationGenerator Nq eQ
  let target : Γ(Na, U) := aS.pullbackSectionsLE Lobj (tfr.X j) U inf_le_right
    (Scheme.Modules.trivializationGenerator Lobj (tfr.iso j))
  let source : Γ(Nq, U) := qS.pullbackSectionsLE Lobj (tfr.X i) U inf_le_left
    (Scheme.Modules.trivializationGenerator Lobj (tfr.iso i))
  let sY : ℂ := Point.evaluate (tfr.X i)
    (Scheme.Modules.trivializationCoordinate Lobj (tfr.iso i) (𝟙 _) (sigAt i)) y
  let sAy : ℂ := Point.evaluate (tfr.X j)
    (Scheme.Modules.trivializationCoordinate Lobj (tfr.iso j) (𝟙 _) (sigAt j)) (t • y)
  let uaVal : ℂ := Point.evaluate (aS ⁻¹ᵁ tfr.X j ⊓ Va)
    (Scheme.Modules.trivializationCoordinate Na eA
      (TopologicalSpace.Opens.infLERight (aS ⁻¹ᵁ tfr.X j) Va)
      (Na.presheaf.map (TopologicalSpace.Opens.infLELeft (aS ⁻¹ᵁ tfr.X j) Va).op
        (((Scheme.Modules.pullbackPushforwardAdjunction aS).unit.app Lobj).app (tfr.X j)
          (Scheme.Modules.trivializationGenerator Lobj (tfr.iso j))))) zPt
  let uqVal : ℂ := Point.evaluate (qS ⁻¹ᵁ tfr.X i ⊓ Vq)
    (Scheme.Modules.trivializationCoordinate Nq eQ
      (TopologicalSpace.Opens.infLERight (qS ⁻¹ᵁ tfr.X i) Vq)
      (Nq.presheaf.map (TopologicalSpace.Opens.infLELeft (qS ⁻¹ᵁ tfr.X i) Vq).op
        (((Scheme.Modules.pullbackPushforwardAdjunction qS).unit.app Lobj).app (tfr.X i)
          (Scheme.Modules.trivializationGenerator Lobj (tfr.iso i))))) zPt
  let dVal : ℂ := Point.evaluate U
    (Scheme.Modules.trivializationCoordinate Nq eQ (TopologicalSpace.Opens.infLELeft Vq Va)
      (h.divisorLinearization.pullbackIso.hom.app U
        (Na.presheaf.map (TopologicalSpace.Opens.infLERight Vq Va).op genA))) zPt
  have hmapQ : Point.map fQ zPt = y :=
    CartesianMonoidalCategory.lift_snd tPoint y
  have hmapA : Point.map fA zPt = t • y := by
    have hsmul : t • y =
        CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t) y ≫ fA := rfl
    rw [hsmul]
    show CartesianMonoidalCategory.lift tPoint y ≫ fA = _
    congr 2
  have hzU : zPt ∈ Point.overOpen U := by
    refine ⟨?_, ?_⟩
    · show qS zPt.underlying ∈ tfr.X i
      have h1 : qS zPt.underlying = y.underlying := by
        simpa using congrArg Point.underlying hmapQ
      rw [h1]
      exact core.mem_baseSet_at y
    · show aS zPt.underlying ∈ tfr.X j
      have h1 : aS zPt.underlying = (t • y).underlying := by
        simpa using congrArg Point.underlying hmapA
      rw [h1]
      exact core.mem_baseSet_at (t • y)
  let oneU : Γ(𝟙_ (Grp.X T ⊗ Wbl).left.Modules, U) := (1 : Γ((Grp.X T ⊗ Wbl).left, U))
  let oneTop : Γ(𝟙_ (Grp.X T ⊗ Wbl).left.Modules, ⊤) := (1 : Γ((Grp.X T ⊗ Wbl).left, ⊤))
  let oneW : Γ(𝟙_ Wbl.left.Modules, ⊤) := (1 : Γ(Wbl.left, ⊤))
  have hinner : ∀ (b : (Grp.X T ⊗ Wbl).left ⟶ Wbl.left)
      (sigb : Γ((Scheme.Modules.pullback b).obj Lobj, U)) (Vb : Wbl.left.Opens)
      (hVb : U ≤ b ⁻¹ᵁ Vb)
      (hsigb : sigb = b.pullbackSectionsLE Lobj Vb U hVb
        (Lobj.presheaf.map (homOfLE (show Vb ≤ (⊤ : Wbl.left.Opens) from
          le_top)).op sigma)),
      ((Scheme.Modules.pullback b).map sigmaMor).app U
        ((Scheme.Modules.pullbackObjUnitIso b).inv.app U oneU) = sigb := by
    intro b sigb Vb hVb hsigb
    have hinvtop : (Scheme.Modules.pullbackObjUnitIso b).inv.app ⊤ oneTop =
        b.pullbackSections (𝟙_ Wbl.left.Modules) ⊤ oneW :=
      AlgebraicGeometry.Scheme.Hom.pullbackObjUnitIso_inv_app_one b
    have htop : ((Scheme.Modules.pullback b).map sigmaMor).app ⊤
        ((Scheme.Modules.pullbackObjUnitIso b).inv.app ⊤ oneTop) =
        b.pullbackSections Lobj ⊤ sigma := by
      rw [hinvtop]
      exact (Scheme.Hom.pullbackSections_naturality b (𝟙_ Wbl.left.Modules) ⊤ sigmaMor
        oneW).trans
        (congrArg (b.pullbackSections Lobj ⊤)
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_apply Lobj sigmaMor).symm)
    have hnat : ((Scheme.Modules.pullback b).map sigmaMor).app U
        ((Scheme.Modules.pullbackObjUnitIso b).inv.app U oneU) =
        ((Scheme.Modules.pullback b).obj Lobj).presheaf.map (homOfLE le_top).op
          (((Scheme.Modules.pullback b).map sigmaMor).app ⊤
            ((Scheme.Modules.pullbackObjUnitIso b).inv.app ⊤ oneTop)) := by
      have hinvU : (Scheme.Modules.pullbackObjUnitIso b).inv.app U oneU =
          ((Scheme.Modules.pullback b).obj (𝟙_ Wbl.left.Modules)).presheaf.map
            (homOfLE le_top).op
            ((Scheme.Modules.pullbackObjUnitIso b).inv.app ⊤ oneTop) := by
        have h2 := (Scheme.Modules.pullbackObjUnitIso b).inv.mapPresheaf.naturality_apply
          (homOfLE (show U ≤ (⊤ : (Grp.X T ⊗ Wbl).left.Opens) from le_top)).op oneTop
        have hmap1 : ((𝟙_ (Grp.X T ⊗ Wbl).left.Modules).presheaf.map
            (homOfLE (show U ≤ (⊤ : (Grp.X T ⊗ Wbl).left.Opens) from le_top)).op) oneTop =
            oneU := by
          show ((Grp.X T ⊗ Wbl).left.presheaf.map
              (homOfLE (show U ≤ (⊤ : (Grp.X T ⊗ Wbl).left.Opens) from le_top)).op)
            (1 : Γ((Grp.X T ⊗ Wbl).left, ⊤)) = (1 : Γ((Grp.X T ⊗ Wbl).left, U))
          exact map_one _
        rw [hmap1] at h2
        exact h2
      rw [hinvU]
      exact ((Scheme.Modules.pullback b).map sigmaMor).mapPresheaf.naturality_apply
        (homOfLE (show U ≤ (⊤ : (Grp.X T ⊗ Wbl).left.Opens) from le_top)).op
        ((Scheme.Modules.pullbackObjUnitIso b).inv.app ⊤ oneTop)
    rw [hnat, htop, hsigb]
    exact (Scheme.Hom.pullbackSectionsLE_apply b Lobj ⊤ U le_top sigma).symm.trans
      (Scheme.Hom.pullbackSectionsLE_map b Lobj ⊤ U le_top (homOfLE le_top) hVb sigma).symm
  have hsigbA : sigAU = aS.pullbackSectionsLE Lobj (tfr.X j) U inf_le_right
      (Lobj.presheaf.map (homOfLE le_top).op sigma) :=
    (Scheme.Hom.pullbackSectionsLE_apply aS Lobj (tfr.X j) U inf_le_right _).symm
  have hsigbQ : sigQU = qS.pullbackSectionsLE Lobj (tfr.X i) U inf_le_left
      (Lobj.presheaf.map (homOfLE le_top).op sigma) :=
    (Scheme.Hom.pullbackSectionsLE_apply qS Lobj (tfr.X i) U inf_le_left _).symm
  have htransU : h.divisorLinearization.pullbackIso.hom.app U sigAU = sigQU := by
    have h1 := congrArg (fun φ => φ.app U oneU) hcoh
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1
    have keyA : ((Scheme.Modules.pullback aS).map sigmaMor).app U
        ((Scheme.Modules.pullbackObjUnitIso aS).inv.app U oneU) = sigAU :=
      hinner aS sigAU (tfr.X j) inf_le_right hsigbA
    have keyQ : ((Scheme.Modules.pullback qS).map sigmaMor).app U
        ((Scheme.Modules.pullbackObjUnitIso qS).inv.app U oneU) = sigQU :=
      hinner qS sigQU (tfr.X i) inf_le_left hsigbQ
    rw [keyA] at h1
    exact h1.trans keyQ
  have hcoordA : Point.evaluate U
      (Scheme.Modules.trivializationCoordinate Na eA (TopologicalSpace.Opens.infLERight Vq Va) sigAU) zPt =
      sAy * uaVal := by
    have h := evaluate_pullbackFrameCoordinate fA Lobj (tfr.iso j) (𝟙 _) (sigAt j) eA
      (TopologicalSpace.Opens.infLERight Vq Va) (TopologicalSpace.Opens.infLERight Vq Va) zPt hzU
    rw [hmapA] at h
    have hsigAeq : sigAU = Na.presheaf.map (TopologicalSpace.Opens.infLERight Vq Va).op
        (((Scheme.Modules.pullbackPushforwardAdjunction aS).unit.app Lobj).app
          (tfr.X j) (sigAt j)) := by
      show Na.presheaf.map _ (aS.pullbackSections Lobj (tfr.X j) (sigAt j)) = _
      rw [Scheme.Hom.pullbackSections_apply]
    have htargeteq : target = Na.presheaf.map (homOfLE inf_le_right).op
        (((Scheme.Modules.pullbackPushforwardAdjunction aS).unit.app Lobj).app
          (tfr.X j) (Scheme.Modules.trivializationGenerator Lobj (tfr.iso j))) := by
      show aS.pullbackSectionsLE Lobj (tfr.X j) U inf_le_right _ = _
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    rw [hsigAeq]
    exact h.trans (congrArg₂ (· * ·) rfl rfl)
  have hcoordQ : Point.evaluate U
      (Scheme.Modules.trivializationCoordinate Nq eQ (TopologicalSpace.Opens.infLELeft Vq Va) sigQU) zPt =
      sY * uqVal := by
    have h := evaluate_pullbackFrameCoordinate fQ Lobj (tfr.iso i) (𝟙 _) (sigAt i) eQ
      (TopologicalSpace.Opens.infLELeft Vq Va) (TopologicalSpace.Opens.infLELeft Vq Va) zPt hzU
    rw [hmapQ] at h
    have hsigQeq : sigQU = Nq.presheaf.map (TopologicalSpace.Opens.infLELeft Vq Va).op
        (((Scheme.Modules.pullbackPushforwardAdjunction qS).unit.app Lobj).app
          (tfr.X i) (sigAt i)) := by
      show Nq.presheaf.map _ (qS.pullbackSections Lobj (tfr.X i) (sigAt i)) = _
      rw [Scheme.Hom.pullbackSections_apply]
    have hsourceeq : source = Nq.presheaf.map (homOfLE inf_le_left).op
        (((Scheme.Modules.pullbackPushforwardAdjunction qS).unit.app Lobj).app
          (tfr.X i) (Scheme.Modules.trivializationGenerator Lobj (tfr.iso i))) := by
      show qS.pullbackSectionsLE Lobj (tfr.X i) U inf_le_left _ = _
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    rw [hsigQeq]
    exact h.trans (congrArg₂ (· * ·) rfl rfl)
  have htargetexp : target =
      Scheme.Modules.trivializationCoordinate Na eA (TopologicalSpace.Opens.infLERight Vq Va) target •
        Na.presheaf.map (TopologicalSpace.Opens.infLERight Vq Va).op genA :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator Na eA
      (TopologicalSpace.Opens.infLERight Vq Va) target
  have hua_ne : uaVal ≠ 0 := by
    have hzmem : (𝟙 (Over.mk (𝟙 S))) ∈
        Point.overOpen (zPt.left ⁻¹ᵁ (aS ⁻¹ᵁ tfr.X j ⊓ Va)) := ⟨hzU.2, hzU.2⟩
    have hunit := pullbackFrameCoordinate_isUnit zPt.left aS Lobj (tfr.iso j)
      (by
        intro x
        letI : Subsingleton ↥(Over.mk (𝟙 S)).left :=
          inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of ℂ)))
        have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
        have hxx : aS (zPt.left x) = (t • y).underlying := by
          rw [hx]
          exact congrArg Point.underlying hmapA
        rw [hxx]
        exact core.mem_baseSet_at (t • y)) eA
    have h1 : IsUnit (Point.evaluate (zPt.left ⁻¹ᵁ (aS ⁻¹ᵁ tfr.X j ⊓ Va))
        (zPt.left.app (aS ⁻¹ᵁ tfr.X j ⊓ Va)
          (Scheme.Modules.trivializationCoordinate Na eA
            (TopologicalSpace.Opens.infLERight (aS ⁻¹ᵁ tfr.X j) Va)
            (Na.presheaf.map (TopologicalSpace.Opens.infLELeft (aS ⁻¹ᵁ tfr.X j) Va).op
              (((Scheme.Modules.pullbackPushforwardAdjunction aS).unit.app Lobj).app (tfr.X j)
                (Scheme.Modules.trivializationGenerator Lobj (tfr.iso j))))))
        (𝟙 (Over.mk (𝟙 S)))) := by
      rw [← Point.evaluationHom_apply _ ⟨(𝟙 (Over.mk (𝟙 S))), hzmem⟩]
      exact hunit.map _
    have hev : Point.evaluate (aS ⁻¹ᵁ tfr.X j ⊓ Va)
        (Scheme.Modules.trivializationCoordinate Na eA
          (TopologicalSpace.Opens.infLERight (aS ⁻¹ᵁ tfr.X j) Va)
          (Na.presheaf.map (TopologicalSpace.Opens.infLELeft (aS ⁻¹ᵁ tfr.X j) Va).op
            (((Scheme.Modules.pullbackPushforwardAdjunction aS).unit.app Lobj).app (tfr.X j)
              (Scheme.Modules.trivializationGenerator Lobj (tfr.iso j))))) zPt =
        Point.evaluate (zPt.left ⁻¹ᵁ (aS ⁻¹ᵁ tfr.X j ⊓ Va))
          (zPt.left.app (aS ⁻¹ᵁ tfr.X j ⊓ Va)
            (Scheme.Modules.trivializationCoordinate Na eA
              (TopologicalSpace.Opens.infLERight (aS ⁻¹ᵁ tfr.X j) Va)
              (Na.presheaf.map (TopologicalSpace.Opens.infLELeft (aS ⁻¹ᵁ tfr.X j) Va).op
                (((Scheme.Modules.pullbackPushforwardAdjunction aS).unit.app Lobj).app (tfr.X j)
                  (Scheme.Modules.trivializationGenerator Lobj (tfr.iso j))))))
          (𝟙 (Over.mk (𝟙 S))) := by
      rw [← Point.evaluate_map zPt _ _ (𝟙 (Over.mk (𝟙 S)))]
      congr 1
    show Point.evaluate (aS ⁻¹ᵁ tfr.X j ⊓ Va)
        (Scheme.Modules.trivializationCoordinate Na eA
          (TopologicalSpace.Opens.infLERight (aS ⁻¹ᵁ tfr.X j) Va)
          (Na.presheaf.map (TopologicalSpace.Opens.infLELeft (aS ⁻¹ᵁ tfr.X j) Va).op
            (((Scheme.Modules.pullbackPushforwardAdjunction aS).unit.app Lobj).app (tfr.X j)
              (Scheme.Modules.trivializationGenerator Lobj (tfr.iso j))))) zPt ≠ 0
    rw [hev]
    exact h1.ne_zero
  have huq_ne : uqVal ≠ 0 := by
    have hzmem : (𝟙 (Over.mk (𝟙 S))) ∈
        Point.overOpen (zPt.left ⁻¹ᵁ (qS ⁻¹ᵁ tfr.X i ⊓ Vq)) := ⟨hzU.1, hzU.1⟩
    have hunit := pullbackFrameCoordinate_isUnit zPt.left qS Lobj (tfr.iso i)
      (by
        intro x
        letI : Subsingleton ↥(Over.mk (𝟙 S)).left :=
          inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of ℂ)))
        have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
        have hxx : qS (zPt.left x) = y.underlying := by
          rw [hx]
          exact congrArg Point.underlying hmapQ
        rw [hxx]
        exact core.mem_baseSet_at y) eQ
    have h1 : IsUnit (Point.evaluate (zPt.left ⁻¹ᵁ (qS ⁻¹ᵁ tfr.X i ⊓ Vq))
        (zPt.left.app (qS ⁻¹ᵁ tfr.X i ⊓ Vq)
          (Scheme.Modules.trivializationCoordinate Nq eQ
            (TopologicalSpace.Opens.infLERight (qS ⁻¹ᵁ tfr.X i) Vq)
            (Nq.presheaf.map (TopologicalSpace.Opens.infLELeft (qS ⁻¹ᵁ tfr.X i) Vq).op
              (((Scheme.Modules.pullbackPushforwardAdjunction qS).unit.app Lobj).app (tfr.X i)
                (Scheme.Modules.trivializationGenerator Lobj (tfr.iso i))))))
        (𝟙 (Over.mk (𝟙 S)))) := by
      rw [← Point.evaluationHom_apply _ ⟨(𝟙 (Over.mk (𝟙 S))), hzmem⟩]
      exact hunit.map _
    have hev : Point.evaluate (qS ⁻¹ᵁ tfr.X i ⊓ Vq)
        (Scheme.Modules.trivializationCoordinate Nq eQ
          (TopologicalSpace.Opens.infLERight (qS ⁻¹ᵁ tfr.X i) Vq)
          (Nq.presheaf.map (TopologicalSpace.Opens.infLELeft (qS ⁻¹ᵁ tfr.X i) Vq).op
            (((Scheme.Modules.pullbackPushforwardAdjunction qS).unit.app Lobj).app (tfr.X i)
              (Scheme.Modules.trivializationGenerator Lobj (tfr.iso i))))) zPt =
        Point.evaluate (zPt.left ⁻¹ᵁ (qS ⁻¹ᵁ tfr.X i ⊓ Vq))
          (zPt.left.app (qS ⁻¹ᵁ tfr.X i ⊓ Vq)
            (Scheme.Modules.trivializationCoordinate Nq eQ
              (TopologicalSpace.Opens.infLERight (qS ⁻¹ᵁ tfr.X i) Vq)
              (Nq.presheaf.map (TopologicalSpace.Opens.infLELeft (qS ⁻¹ᵁ tfr.X i) Vq).op
                (((Scheme.Modules.pullbackPushforwardAdjunction qS).unit.app Lobj).app (tfr.X i)
                  (Scheme.Modules.trivializationGenerator Lobj (tfr.iso i))))))
          (𝟙 (Over.mk (𝟙 S))) := by
      rw [← Point.evaluate_map zPt _ _ (𝟙 (Over.mk (𝟙 S)))]
      congr 1
    show Point.evaluate (qS ⁻¹ᵁ tfr.X i ⊓ Vq)
        (Scheme.Modules.trivializationCoordinate Nq eQ
          (TopologicalSpace.Opens.infLERight (qS ⁻¹ᵁ tfr.X i) Vq)
          (Nq.presheaf.map (TopologicalSpace.Opens.infLELeft (qS ⁻¹ᵁ tfr.X i) Vq).op
            (((Scheme.Modules.pullbackPushforwardAdjunction qS).unit.app Lobj).app (tfr.X i)
              (Scheme.Modules.trivializationGenerator Lobj (tfr.iso i))))) zPt ≠ 0
    rw [hev]
    exact h1.ne_zero
  have hd_ne : dVal ≠ 0 :=
    evaluate_pullbackIsoFrameCoordinate_ne_zero zPt Na Nq eA eQ
      (TopologicalSpace.Opens.infLERight Vq Va) (TopologicalSpace.Opens.infLELeft Vq Va)
      h.divisorLinearization.pullbackIso hzU
  have hua_eq : Point.evaluate U
      (Scheme.Modules.trivializationCoordinate Na eA (TopologicalSpace.Opens.infLERight Vq Va)
        target) zPt = uaVal := by
    have htargeteq : target = Na.presheaf.map (homOfLE inf_le_right).op
        (((Scheme.Modules.pullbackPushforwardAdjunction aS).unit.app Lobj).app (tfr.X j)
          (Scheme.Modules.trivializationGenerator Lobj (tfr.iso j))) := by
      show aS.pullbackSectionsLE Lobj (tfr.X j) U inf_le_right _ = _
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    have hmorph : (TopologicalSpace.Opens.infLERight Vq Va) =
        (homOfLE inf_le_right) ≫ (𝟙 Va) := Subsingleton.elim _ _
    rw [htargeteq, hmorph, Scheme.Modules.trivializationCoordinate_map,
      ← Point.evaluate_res inf_le_right _ zPt hzU,
      show uaVal = Point.evaluate (aS ⁻¹ᵁ tfr.X j ⊓ Va)
        (Scheme.Modules.trivializationCoordinate Na eA
          (TopologicalSpace.Opens.infLERight (aS ⁻¹ᵁ tfr.X j) Va)
          (Na.presheaf.map (TopologicalSpace.Opens.infLELeft (aS ⁻¹ᵁ tfr.X j) Va).op
            (((Scheme.Modules.pullbackPushforwardAdjunction aS).unit.app Lobj).app (tfr.X j)
              (Scheme.Modules.trivializationGenerator Lobj (tfr.iso j))))) zPt from rfl,
      Point.evaluate_res (show Va ≤ aS ⁻¹ᵁ tfr.X j ⊓ Va from le_inf le_rfl le_rfl) _ zPt hzU.2]
    have hmorph2 : (TopologicalSpace.Opens.infLERight (aS ⁻¹ᵁ tfr.X j) Va) =
        (TopologicalSpace.Opens.infLELeft (aS ⁻¹ᵁ tfr.X j) Va) ≫ (𝟙 Va) :=
      Subsingleton.elim _ _
    rw [hmorph2, Scheme.Modules.trivializationCoordinate_map]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    have hmid : (homOfLE (show Va ≤ aS ⁻¹ᵁ tfr.X j ⊓ Va from le_inf le_rfl le_rfl)) ≫
        (TopologicalSpace.Opens.infLELeft (aS ⁻¹ᵁ tfr.X j) Va) = 𝟙 Va :=
      Subsingleton.elim _ _
    rw [hmid]
    congr 1
    exact (ConcreteCategory.congr_hom ((Grp.X T ⊗ Wbl).left.presheaf.map_id (Opposite.op Va)) _).symm
  have huq_eq : Point.evaluate U
      (Scheme.Modules.trivializationCoordinate Nq eQ (TopologicalSpace.Opens.infLELeft Vq Va)
        source) zPt = uqVal := by
    have hsourceeq : source = Nq.presheaf.map (homOfLE inf_le_left).op
        (((Scheme.Modules.pullbackPushforwardAdjunction qS).unit.app Lobj).app (tfr.X i)
          (Scheme.Modules.trivializationGenerator Lobj (tfr.iso i))) := by
      show qS.pullbackSectionsLE Lobj (tfr.X i) U inf_le_left _ = _
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    have hmorph : (TopologicalSpace.Opens.infLELeft Vq Va) =
        (homOfLE inf_le_left) ≫ (𝟙 Vq) := Subsingleton.elim _ _
    rw [hsourceeq, hmorph, Scheme.Modules.trivializationCoordinate_map,
      ← Point.evaluate_res inf_le_left _ zPt hzU,
      show uqVal = Point.evaluate (qS ⁻¹ᵁ tfr.X i ⊓ Vq)
        (Scheme.Modules.trivializationCoordinate Nq eQ
          (TopologicalSpace.Opens.infLERight (qS ⁻¹ᵁ tfr.X i) Vq)
          (Nq.presheaf.map (TopologicalSpace.Opens.infLELeft (qS ⁻¹ᵁ tfr.X i) Vq).op
            (((Scheme.Modules.pullbackPushforwardAdjunction qS).unit.app Lobj).app (tfr.X i)
              (Scheme.Modules.trivializationGenerator Lobj (tfr.iso i))))) zPt from rfl,
      Point.evaluate_res (show Vq ≤ qS ⁻¹ᵁ tfr.X i ⊓ Vq from le_inf le_rfl le_rfl) _ zPt hzU.1]
    have hmorph2 : (TopologicalSpace.Opens.infLERight (qS ⁻¹ᵁ tfr.X i) Vq) =
        (TopologicalSpace.Opens.infLELeft (qS ⁻¹ᵁ tfr.X i) Vq) ≫ (𝟙 Vq) :=
      Subsingleton.elim _ _
    rw [hmorph2, Scheme.Modules.trivializationCoordinate_map]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    have hmid : (homOfLE (show Vq ≤ qS ⁻¹ᵁ tfr.X i ⊓ Vq from le_inf le_rfl le_rfl)) ≫
        (TopologicalSpace.Opens.infLELeft (qS ⁻¹ᵁ tfr.X i) Vq) = 𝟙 Vq :=
      Subsingleton.elim _ _
    rw [hmid]
    congr 1
    exact (ConcreteCategory.congr_hom ((Grp.X T ⊗ Wbl).left.presheaf.map_id (Opposite.op Vq)) _).symm
  have hEqC : sAy * uaVal * dVal = sY * uqVal := by
    have hexpA : sigAU =
        Scheme.Modules.trivializationCoordinate Na eA (TopologicalSpace.Opens.infLERight Vq Va)
            sigAU •
          Na.presheaf.map (TopologicalSpace.Opens.infLERight Vq Va).op genA :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator Na eA
        (TopologicalSpace.Opens.infLERight Vq Va) sigAU
    have h1 := congrArg (fun s => Point.evaluate U
      (Scheme.Modules.trivializationCoordinate Nq eQ (TopologicalSpace.Opens.infLELeft Vq Va)
        s) zPt) htransU
    rw [hexpA, Scheme.Modules.Hom.app_smul, LinearEquiv.map_smul, smul_eq_mul,
      ← Point.evaluationHom_apply U ⟨zPt, hzU⟩, map_mul, Point.evaluationHom_apply,
      Point.evaluationHom_apply, hcoordA, hcoordQ] at h1
    exact h1
  let Nz := (Scheme.Modules.pullback zPt.left).obj Nq
  let ptS : ComplexPoint (Over.mk (𝟙 S)) := 𝟙 _
  have hzTopU : (⊤ : (Over.mk (𝟙 S)).left.Opens) ≤ zPt.left ⁻¹ᵁ U := by
    intro x _
    letI : Subsingleton ↥(Over.mk (𝟙 S)).left :=
      inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of ℂ)))
    have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    have hxx : zPt.left x = zPt.underlying := by rw [hx]; rfl
    show zPt.left x ∈ U
    rw [hxx]
    exact hzU
  have hzTopVq : (⊤ : (Over.mk (𝟙 S)).left.Opens) ≤ zPt.left ⁻¹ᵁ Vq :=
    hzTopU.trans (Set.preimage_mono inf_le_left)
  let Wz : (Over.mk (𝟙 S)).left.Opens := zPt.left ⁻¹ᵁ Vq
  let eZ : SheafOfModules.free (R := (Over.mk (𝟙 S)).left.ringCatSheaf.over Wz) PUnit ≅
      Nz.over Wz :=
    (Scheme.Modules.overIsoFreeOfRestrictIsoFree _ _
      ((Scheme.Modules.unitIsoRestrictPullback zPt.left le_rfl
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict eQ)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm
  let φ : Γ(Nz, ⊤) → ℂ := fun s => Point.evaluate Wz
    (Scheme.Modules.trivializationCoordinate Nz eZ (𝟙 Wz)
      (Nz.presheaf.map (homOfLE le_top).op s)) ptS
  let lam : ℂ := φ (zPt.left.pullbackSectionsLE Nq U ⊤ hzTopU
    (Nq.presheaf.map (TopologicalSpace.Opens.infLELeft Vq Va).op genQ))
  obtain ⟨hφ_smul_pkg, hφ_pull_pkg, hgen_ne⟩ := pointFrameEvaluation zPt Nq eQ
    (TopologicalSpace.Opens.infLELeft Vq Va) hzU hzTopU eZ
  have hlam_ne : lam ≠ 0 := hgen_ne
  have hφ_smul : ∀ (r : Γ((Over.mk (𝟙 S)).left, ⊤)) (s : Γ(Nz, ⊤)),
      φ (r • s) = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom r * φ s :=
    fun r s => hφ_smul_pkg r s
  have hφ_pull : ∀ sU : Γ(Nq, U),
      φ (zPt.left.pullbackSectionsLE Nq U ⊤ hzTopU sU) =
        lam * Point.evaluate U
          (Scheme.Modules.trivializationCoordinate Nq eQ
            (TopologicalSpace.Opens.infLELeft Vq Va) sU) zPt :=
    fun sU => hφ_pull_pkg sU
  have hDz : φ (zPt.left.pullbackSectionsLE Nq U ⊤ hzTopU
      (h.divisorLinearization.pullbackIso.hom.app U target)) =
      lam * (uaVal * dVal) := by
    have h1 : Point.evaluate U
        (Scheme.Modules.trivializationCoordinate Nq eQ (TopologicalSpace.Opens.infLELeft Vq Va)
          (h.divisorLinearization.pullbackIso.hom.app U target)) zPt =
        Point.evaluate U
          (Scheme.Modules.trivializationCoordinate Na eA (TopologicalSpace.Opens.infLERight Vq Va)
            target) zPt * dVal := by
      have hcongr := (congrArg (fun s => Point.evaluate U
        (Scheme.Modules.trivializationCoordinate Nq eQ (TopologicalSpace.Opens.infLELeft Vq Va)
          s) zPt)
        (congrArg (h.divisorLinearization.pullbackIso.hom.app U) htargetexp)).symm
      rw [Scheme.Modules.Hom.app_smul, LinearEquiv.map_smul, smul_eq_mul,
        ← Point.evaluationHom_apply U ⟨zPt, hzU⟩, map_mul, Point.evaluationHom_apply,
        Point.evaluationHom_apply] at hcongr
      exact hcongr.symm
    rw [hφ_pull, h1, hua_eq]
  have hSz : φ (zPt.left.pullbackSectionsLE Nq U ⊤ hzTopU source) =
      lam * uqVal := by
    rw [hφ_pull, huq_eq]
  obtain ⟨hzS, hlift⟩ := h.analyticDivisor.lift_eq t y (sY : core.Fiber y)
  let clVal : ℂ := h.analyticDivisor.lift t y (sY : core.Fiber y)
  have hcl : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
          ((h.analyticDivisor.lift t y (sY : core.Fiber y) : ℂ))) = clVal :=
    Iso.hom_inv_id_apply _ _
  have hcy : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (((sY : core.Fiber y) : ℂ))) =
      sY :=
    Iso.hom_inv_id_apply _ _
  have h1 := congrArg φ hlift
  rw [hφ_smul, hφ_smul, hcl, hcy] at h1
  have hlift' : clVal *
        φ (zPt.left.pullbackSectionsLE Nq U ⊤ hzTopU
          (h.divisorLinearization.pullbackIso.hom.app U target)) =
      sY * φ (zPt.left.pullbackSectionsLE Nq U ⊤ hzTopU source) := h1
  rw [hDz, hSz] at hlift'
  have hgoal : clVal * (lam * (uaVal * dVal)) =
      sAy * (lam * (uaVal * dVal)) := by
    calc clVal * (lam * (uaVal * dVal)) = sY * (lam * uqVal) := hlift'
    _ = lam * (sY * uqVal) := by ring
    _ = lam * (sAy * uaVal * dVal) := by rw [hEqC]
    _ = sAy * (lam * (uaVal * dVal)) := by ring
  have hEq12 : clVal = sAy :=
    mul_right_cancel₀ (mul_ne_zero hlam_ne (mul_ne_zero hua_ne hd_ne)) hgoal
  exact hEq12

/-- The evaluated canonical section of `O(D̂)` on the blowup model `Wbl` is continuous and
equivariant for the analytic linearization. -/
theorem canonicalSectionEval_equivariant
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
    let Edata := (masterBlowupCentre X I).exceptionalDivisor
    let iota : g.deformationCartier.toInvertibleSheaf.obj ⟶ 𝟙_ Wbl.left.Modules :=
      eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ Edata.sheafι
    let sigmaMor : 𝟙_ Wbl.left.Modules ⟶ (g.deformationCartier.toInvertibleSheaf.dual).obj :=
      MonoidalClosed.curry ((rightUnitor _).hom ≫ iota) ≫
        eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj _).symm
    let sigma := Scheme.Modules.unitHomEquivTop _ sigmaMor
    let tfr := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      (g.deformationCartier.toInvertibleSheaf.dual).obj
    ∃ s : ∀ y : ComplexPoint Wbl, core.Fiber y,
      (∀ y, s y = (Point.evaluate (tfr.X (core.indexAt y))
        (Scheme.Modules.trivializationCoordinate _
          (tfr.iso (core.indexAt y)) (𝟙 _)
          ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
            (homOfLE le_top).op sigma)) y : ℂ)) ∧
      Continuous (fun y => (⟨y, s y⟩ : Bundle.TotalSpace ℂ core.Fiber)) ∧
      ∀ (t : ℂˣ) (y : ComplexPoint Wbl), h.analyticDivisor.lift t y (s y) = s (t • y) := by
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
  let Edata := (masterBlowupCentre X I).exceptionalDivisor
  let iota : g.deformationCartier.toInvertibleSheaf.obj ⟶ 𝟙_ Wbl.left.Modules :=
    eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ Edata.sheafι
  let sigmaMor : 𝟙_ Wbl.left.Modules ⟶ (g.deformationCartier.toInvertibleSheaf.dual).obj :=
    MonoidalClosed.curry ((rightUnitor _).hom ≫ iota) ≫
      eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj _).symm
  let sigma := Scheme.Modules.unitHomEquivTop _ sigmaMor
  let tfr := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
    (g.deformationCartier.toInvertibleSheaf.dual).obj
  let sWbl : ∀ y : ComplexPoint Wbl, core.Fiber y := fun y =>
    (Point.evaluate (tfr.X (core.indexAt y))
      (Scheme.Modules.trivializationCoordinate _
        (tfr.iso (core.indexAt y)) (𝟙 _)
        ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
          (homOfLE le_top).op sigma)) y : ℂ)
  have hsWbl_cont : Continuous (fun y => (⟨y, sWbl y⟩ : Bundle.TotalSpace ℂ core.Fiber)) := by
    have heval_cont : ∀ (U : Wbl.left.Opens) (c : Γ(Wbl.left, U)),
        ContinuousOn (fun z : ComplexPoint Wbl => Point.evaluate U c z) (Point.overOpen U) := by
      intro U c
      rw [continuousOn_iff']
      intro V hV
      refine ⟨Point.overOpen U ∩ (fun z => Point.evaluate U c z) ⁻¹' V,
        Point.isOpen_overOpen_inter_preimage U c V hV, ?_⟩
      ext z
      simp only [Point.overOpen, TopologicalSpace.Opens.mem_inf, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Set.mem_preimage]
      tauto
    apply continuous_of_continuousOn_iUnion_of_isOpen (s := fun a => core.baseSet a)
    · intro a
      refine ((core.localTriv a).continuousOn_section_iff (a := core.baseSet a) (le_refl _)).mpr ?_
      refine ContinuousOn.congr
        (heval_cont (tfr.X a)
          (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (𝟙 _)
            ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
              (homOfLE le_top).op sigma))) ?_
      intro y hy
      have hyU : y.underlying ∈ tfr.X a := hy
      have hyA : y ∈ Point.overOpen (tfr.X (core.indexAt y) ⊓ tfr.X a) :=
        ⟨core.mem_baseSet_at y, hyU⟩
      have hcc : ((core.localTriv a) ⟨y, sWbl y⟩).2 =
          ((Point.evaluate (tfr.X (core.indexAt y) ⊓ tfr.X a)
            (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (TopologicalSpace.Opens.infLERight _ _)
              ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
                (TopologicalSpace.Opens.infLELeft _ _).op
                (Scheme.Modules.trivializationGenerator _ (tfr.iso (core.indexAt y))))) y) •
            ContinuousLinearMap.id ℂ ℂ) (sWbl y) := by
        have h1 : ((core.localTriv a) ⟨y, sWbl y⟩).2 =
            core.coordChange (core.indexAt y) a y (sWbl y) := rfl
        rw [h1]
        have hcore : core =
            generalAnalyticLineBundle Wbl (g.deformationCartier.toInvertibleSheaf.dual) :=
          (generalAnalyticLineBundle_eq Wbl _).symm
        rw [hcore, generalAnalyticLineBundle_coordChange_eq]
      show ((core.localTriv a) ⟨y, sWbl y⟩).2 =
        Point.evaluate (tfr.X a)
          (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (𝟙 _)
            ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
              (homOfLE le_top).op sigma)) y
      rw [hcc]
      show (Point.evaluate (tfr.X (core.indexAt y) ⊓ tfr.X a)
          (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (TopologicalSpace.Opens.infLERight _ _)
            ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
              (TopologicalSpace.Opens.infLELeft _ _).op
              (Scheme.Modules.trivializationGenerator _ (tfr.iso (core.indexAt y))))) y) *
        (Point.evaluate (tfr.X (core.indexAt y))
          (Scheme.Modules.trivializationCoordinate _ (tfr.iso (core.indexAt y)) (𝟙 _)
            ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
              (homOfLE le_top).op sigma)) y) =
        Point.evaluate (tfr.X a)
          (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (𝟙 _)
            ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
              (homOfLE le_top).op sigma)) y
      have hfc := evaluate_frameCoordinate_change (X := Wbl)
        (g.deformationCartier.toInvertibleSheaf.dual).obj
        (tfr.iso (core.indexAt y)) (tfr.iso a)
        (TopologicalSpace.Opens.infLELeft _ _) (TopologicalSpace.Opens.infLERight _ _)
        ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
          (homOfLE le_top).op sigma) y hyA
      have hsecL : Wbl.left.presheaf.map (homOfLE (show tfr.X (core.indexAt y) ⊓ tfr.X a ≤
          tfr.X (core.indexAt y) from inf_le_left)).op
          (Scheme.Modules.trivializationCoordinate _ (tfr.iso (core.indexAt y)) (𝟙 _)
            ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
              (homOfLE le_top).op sigma)) =
        Scheme.Modules.trivializationCoordinate _ (tfr.iso (core.indexAt y))
          (TopologicalSpace.Opens.infLELeft _ _)
          ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
            (homOfLE le_top).op sigma) := by
        rw [← Scheme.Modules.trivializationCoordinate_map]
        congr 1
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        congr 2
      have hsecR : Wbl.left.presheaf.map (homOfLE (show tfr.X (core.indexAt y) ⊓ tfr.X a ≤
          tfr.X a from inf_le_right)).op
          (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (𝟙 _)
            ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
              (homOfLE le_top).op sigma)) =
        Scheme.Modules.trivializationCoordinate _ (tfr.iso a)
          (TopologicalSpace.Opens.infLERight _ _)
          ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
            (homOfLE le_top).op sigma) := by
        rw [← Scheme.Modules.trivializationCoordinate_map]
        congr 1
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        congr 2
      calc (Point.evaluate (tfr.X (core.indexAt y) ⊓ tfr.X a)
            (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (TopologicalSpace.Opens.infLERight _ _)
              ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
                (TopologicalSpace.Opens.infLELeft _ _).op
                (Scheme.Modules.trivializationGenerator _ (tfr.iso (core.indexAt y))))) y) *
          (Point.evaluate (tfr.X (core.indexAt y))
            (Scheme.Modules.trivializationCoordinate _ (tfr.iso (core.indexAt y)) (𝟙 _)
              ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
                (homOfLE le_top).op sigma)) y)
        = (Point.evaluate (tfr.X (core.indexAt y) ⊓ tfr.X a)
            (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (TopologicalSpace.Opens.infLERight _ _)
              ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
                (TopologicalSpace.Opens.infLELeft _ _).op
                (Scheme.Modules.trivializationGenerator _ (tfr.iso (core.indexAt y))))) y) *
          (Point.evaluate (tfr.X (core.indexAt y) ⊓ tfr.X a)
            (Wbl.left.presheaf.map (homOfLE (show tfr.X (core.indexAt y) ⊓ tfr.X a ≤ tfr.X (core.indexAt y) from inf_le_left)).op
              (Scheme.Modules.trivializationCoordinate _ (tfr.iso (core.indexAt y)) (𝟙 _)
                ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
                  (homOfLE le_top).op sigma))) y) := by
            rw [Point.evaluate_res inf_le_left _ y hyA]
        _ = (Point.evaluate (tfr.X (core.indexAt y) ⊓ tfr.X a)
            (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (TopologicalSpace.Opens.infLERight _ _)
              ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
                (TopologicalSpace.Opens.infLELeft _ _).op
                (Scheme.Modules.trivializationGenerator _ (tfr.iso (core.indexAt y))))) y) *
          (Point.evaluate (tfr.X (core.indexAt y) ⊓ tfr.X a)
            (Scheme.Modules.trivializationCoordinate _ (tfr.iso (core.indexAt y))
              (TopologicalSpace.Opens.infLELeft _ _)
              ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
                (homOfLE le_top).op sigma)) y) := by
            rw [hsecL]
        _ = Point.evaluate (tfr.X (core.indexAt y) ⊓ tfr.X a)
            (Scheme.Modules.trivializationCoordinate _ (tfr.iso a)
              (TopologicalSpace.Opens.infLERight _ _)
              ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
                (homOfLE le_top).op sigma)) y := by
            rw [← hfc]
        _ = Point.evaluate (tfr.X (core.indexAt y) ⊓ tfr.X a)
            (Wbl.left.presheaf.map (homOfLE (show tfr.X (core.indexAt y) ⊓ tfr.X a ≤ tfr.X a from inf_le_right)).op
              (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (𝟙 _)
                ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
                  (homOfLE le_top).op sigma))) y := by
            rw [← hsecR]
        _ = Point.evaluate (tfr.X a)
            (Scheme.Modules.trivializationCoordinate _ (tfr.iso a) (𝟙 _)
              ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
                (homOfLE le_top).op sigma)) y :=
            (Point.evaluate_res inf_le_right _ y hyA).symm
    · intro a
      exact core.isOpen_baseSet a
    · rw [Set.eq_univ_iff_forall]
      intro y
      exact Set.mem_iUnion.mpr ⟨core.indexAt y, core.mem_baseSet_at y⟩
  have hsWbl_equiv : ∀ (t : ℂˣ) (y : ComplexPoint Wbl),
      h.analyticDivisor.lift t y (sWbl y) = sWbl (t • y) := by
    intro t y
    exact canonicalSectionEquivariantOfInvariant X I g h
      (canonicalSectionCoherentInvariance X I g h) t y
  exact ⟨sWbl, fun y => rfl, hsWbl_cont, hsWbl_equiv⟩

/-- The evaluated canonical section of `O(D̂)` is nowhere zero at points of the infinity
component of `Wbl`. -/
theorem canonicalSectionEval_ne_zero_infinity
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
    let Edata := (masterBlowupCentre X I).exceptionalDivisor
    let iota : g.deformationCartier.toInvertibleSheaf.obj ⟶ 𝟙_ Wbl.left.Modules :=
      eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ Edata.sheafι
    let sigmaMor : 𝟙_ Wbl.left.Modules ⟶ (g.deformationCartier.toInvertibleSheaf.dual).obj :=
      MonoidalClosed.curry ((rightUnitor _).hom ≫ iota) ≫
        eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj _).symm
    let sigma := Scheme.Modules.unitHomEquivTop _ sigmaMor
    let tfr := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      (g.deformationCartier.toInvertibleSheaf.dual).obj
    ∀ s : ∀ y : ComplexPoint Wbl, core.Fiber y,
      (∀ y, s y = (Point.evaluate (tfr.X (core.indexAt y))
        (Scheme.Modules.trivializationCoordinate _
          (tfr.iso (core.indexAt y)) (𝟙 _)
          ((g.deformationCartier.toInvertibleSheaf.dual).obj.presheaf.map
            (homOfLE le_top).op sigma)) y : ℂ)) →
      ∀ x : ComplexPoint X,
        s (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x) ≠ 0 := by
  intro Wbl actBl core Edata iota sigmaMor sigma tfr s hs x
  rw [hs]
  set yP : ComplexPoint Wbl :=
    Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x with hyPdef
  have hdisj := exceptionalBasisDisjoint X I g
  have hnotsupp : yP.underlying ∉ Edata.support := by
    intro hmem
    letI : AlgebraicGeometry.IsReduced (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of ℂ)))
    letI : Subsingleton ↥(Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left :=
      inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of ℂ)))
    obtain ⟨hL, hhL⟩ := Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion
      Edata.subschemeι yP.left (by
        intro p hp
        obtain ⟨q, rfl⟩ := hp
        have hqeq : yP.left q = yP.underlying := by
          have hqq : q = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
          rw [hqq]
          rfl
        rw [hqeq, Edata.range_subschemeι]
        exact hmem)
    let EOver : Over S := Over.mk (Edata.subschemeι ≫
      (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
    let dP : ComplexPoint EOver := Over.homMk hL (by
      show hL ≫ (Edata.subschemeι ≫ (masterBlowupCentre X I).blowUpπ ≫
        (X ⊗ Pline).hom) = 𝟙 _
      rw [← Category.assoc hL Edata.subschemeι, hhL]
      exact Over.w yP)
    have hdmap : Point.map (masterBlowupExceptionalι X I) dP =
        Point.map g.infinityComponent x := by
      have h1 : Point.map (masterBlowupIso X I).hom
          (Point.map (masterBlowupExceptionalι X I) dP) = yP := by
        rw [← Point.map_comp_apply, masterBlowupExceptionalι_comp_iso]
        apply Over.OverMorphism.ext
        show (dP ≫ (Over.homMk Edata.subschemeι rfl :
          EOver ⟶ Wbl)).left = yP.left
        simp only [Over.comp_left, Over.homMk_left]
        exact hhL
      have h2 : Point.map (masterBlowupIso X I).hom
          (Point.map g.infinityComponent x) = yP := rfl
      have h3 := congrArg (Point.map (masterBlowupIso X I).inv) (h1.trans h2.symm)
      simp only [← Point.map_comp_apply] at h3
      have e1 : (masterBlowupExceptionalι X I ≫ (masterBlowupIso X I).hom) ≫
          (masterBlowupIso X I).inv = masterBlowupExceptionalι X I := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have e2 : (g.infinityComponent ≫ (masterBlowupIso X I).hom) ≫
          (masterBlowupIso X I).inv = g.infinityComponent := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [e1, e2] at h3
      exact h3
    have hmem1 : Point.map (masterBlowupExceptionalι X I) dP ∈
        Set.range (Point.continuousMap (masterBlowupExceptionalι X I)) :=
      ⟨dP, rfl⟩
    have hmem2 : Point.map (masterBlowupExceptionalι X I) dP ∈
        Set.range (Point.continuousMap g.infinityComponent) := by
      rw [hdmap]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp hdisj hmem1 hmem2
  obtain ⟨Uaff, a, haIdeal, haBasic⟩ : ∃ (U : Wbl.left.affineOpens)
      (a : Γ(Wbl.left, U.val)), a ∈ Edata.ideal U ∧
        yP.underlying ∈ Wbl.left.basicOpen a := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff] at hnotsupp
    obtain ⟨U, hU⟩ := not_forall.mp hnotsupp
    rw [(masterBlowupCentre X I).blowUp.mem_zeroLocus_iff] at hU
    obtain ⟨a, ha, hxa⟩ := by simpa using not_forall.mp hU
    exact ⟨U, a, ha, hxa⟩
  have haSec : a ∈ Edata.sections Uaff.val := by
    rw [Edata.sections_eq_ideal]
    exact haIdeal
  let aE : Γ(Edata.sheaf, Uaff.val) := Edata.sectionMk a haSec
  have haEι : Edata.sheafι.app Uaff.val aE = a :=
    Edata.sheafι_app_sectionMk a haSec
  let J := g.deformationCartier.toInvertibleSheaf
  let Jobj : Wbl.left.Modules := J.obj
  have hJobj : Jobj = Edata.sheaf := g.deformationCartier.toInvertibleSheaf_obj
  let aJ : Γ(Jobj, Uaff.val) := (eqToIso hJobj).inv.app Uaff.val aE
  have haJiota : iota.app Uaff.val aJ = a := by
    have hii : iota = (eqToIso hJobj).hom ≫ Edata.sheafι := rfl
    rw [hii, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hcancel : (eqToIso hJobj).hom.app Uaff.val
        ((eqToIso hJobj).inv.app Uaff.val aE) = aE := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        Iso.inv_hom_id, Scheme.Modules.Hom.id_app]
      rfl
    rw [hcancel]
    exact haEι
  let Ldual : Wbl.left.Modules := (g.deformationCartier.toInvertibleSheaf.dual).obj
  let sigmaMor' := MonoidalClosed.curry ((rightUnitor _).hom ≫ iota)
  let Dmod : Wbl.left.Modules := SheafOfModules.dual Jobj
  let sigma' : Γ(Dmod, ⊤) :=
    Scheme.Modules.unitHomEquivTop _ sigmaMor'
  have hsigmaTop : (eqToHom
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J)).app ⊤ sigma = sigma' := by
    have h1 : sigma = (eqToHom
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J).symm).app ⊤ sigma' := by
      show Scheme.Modules.unitHomEquivTop _ sigmaMor = _
      rw [show sigmaMor = sigmaMor' ≫ eqToHom
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J).symm from rfl]
      exact AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp _ sigmaMor' _
    rw [h1]
    have hcc : eqToHom
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J).symm ≫ eqToHom
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J) = 𝟙 _ :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    have happ := congrArg (fun ψ => ψ.app ⊤ sigma') hcc
    exact happ
  let sigmaU : Γ(Ldual, Uaff.val) :=
    Ldual.presheaf.map (homOfLE le_top).op sigma
  let sigma'U : Γ(Dmod, Uaff.val) :=
    Dmod.presheaf.map (homOfLE le_top).op sigma'
  have hsigmaU : (eqToHom
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J)).app Uaff.val sigmaU =
      sigma'U := by
    have hnat := (eqToHom
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J)).mapPresheaf.naturality_apply
      (homOfLE (show Uaff.val ≤ (⊤ : Wbl.left.Opens) from le_top)).op sigma
    have hnat2 : (eqToHom
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J)).app Uaff.val sigmaU =
        Dmod.presheaf.map
          (homOfLE (show Uaff.val ≤ (⊤ : Wbl.left.Opens) from le_top)).op
          ((eqToHom
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J)).app ⊤ sigma) := hnat
    rw [hsigmaTop] at hnat2
    exact hnat2
  let φ : Jobj ⊗ Ldual ⟶ 𝟙_ Wbl.left.Modules :=
    (Jobj ◁ eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J)) ≫
      (CategoryTheory.ihom.ev Jobj).app _
  let t : Γ(Jobj ⊗ Ldual, Uaff.val) := Scheme.Modules.tmulRight Jobj sigmaU aJ
  have htφ : φ.app Uaff.val t =
      (show Γ(𝟙_ Wbl.left.Modules, Uaff.val) from a) := by
    have hw : (Jobj ◁ eqToHom
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J)).app Uaff.val t =
        Scheme.Modules.tmulRight Jobj sigma'U aJ := by
      show (Jobj ◁ eqToHom
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J)).app Uaff.val
          (Scheme.Modules.tmulRight Jobj sigmaU aJ) = _
      exact (Scheme.Modules.whiskerLeft_app_tmulRight Jobj _ sigmaU aJ).trans
        (congrArg (fun e => Scheme.Modules.tmulRight Jobj e aJ) hsigmaU)
    have hev : ((CategoryTheory.ihom.ev Jobj).app
        (𝟙_ Wbl.left.Modules)).app Uaff.val
        (Scheme.Modules.tmulRight Jobj sigma'U aJ) = iota.app Uaff.val aJ := by
      have htw : Scheme.Modules.tmulRight Jobj sigma'U aJ =
          (Scheme.Modules.tensorWithSection Jobj sigma').app Uaff.val aJ :=
        (Scheme.Modules.tensorWithSection_app_apply Jobj sigma' Uaff.val aJ).symm
      have htwm : Scheme.Modules.tensorWithSection Jobj sigma' =
          (ρ_ Jobj).inv ≫ Jobj ◁ sigmaMor' := by
        rw [Scheme.Modules.tensorWithSection_def]
        have hsymm : (Scheme.Modules.unitHomEquivTop
            Dmod).symm sigma' = sigmaMor' :=
          Equiv.symm_apply_apply _ _
        rw [hsymm]
        rfl
      have hcomp : (ρ_ Jobj).inv ≫ Jobj ◁ sigmaMor' ≫
          (CategoryTheory.ihom.ev Jobj).app (𝟙_ Wbl.left.Modules) = iota := by
        show (ρ_ Jobj).inv ≫ Jobj ◁ MonoidalClosed.curry
          ((rightUnitor _).hom ≫ iota) ≫
          (CategoryTheory.ihom.ev Jobj).app (𝟙_ Wbl.left.Modules) = iota
        rw [MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [htw, htwm]
      show (((ρ_ Jobj).inv ≫ Jobj ◁ sigmaMor') ≫
        (CategoryTheory.ihom.ev Jobj).app (𝟙_ Wbl.left.Modules)).app Uaff.val aJ = _
      rw [Category.assoc, hcomp]
    exact (congrArg (fun s => ((CategoryTheory.ihom.ev Jobj).app
      (𝟙_ Wbl.left.Modules)).app Uaff.val s) hw).trans (hev.trans haJiota)
  have hφiso : CategoryTheory.IsIso φ := by
    letI : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf Wbl.left.sheaf) Jobj :=
      J.property
    haveI heviso : CategoryTheory.IsIso ((CategoryTheory.ihom.ev Jobj).app
        (SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf Wbl.left.sheaf))) :=
      SheafOfModules.isIso_evaluation_dual_of_isInvertible Jobj
    let eφ : (Jobj ⊗ Ldual) ≅ (𝟙_ Wbl.left.Modules) :=
      (tensorLeft Jobj).mapIso
          (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj J)) ≪≫
        @CategoryTheory.asIso _ _ _ _ _ heviso
    exact eφ.isIso_hom
  have hylocusσ : yP.underlying ∈ Ldual.nonvanishingLocus sigma := by
    have htloc : yP.underlying ∈ (Jobj ⊗ Ldual).nonvanishingLocus t := by
      have h1 : (Jobj ⊗ Ldual).nonvanishingLocus t =
          (𝟙_ Wbl.left.Modules).nonvanishingLocus
            (show Γ(𝟙_ Wbl.left.Modules, Uaff.val) from a) := by
        have hstep1 := (Scheme.Modules.nonvanishingLocus_hom_app (asIso φ) t).symm
        have htφ' : (asIso φ).hom.app Uaff.val t =
            (show Γ(𝟙_ Wbl.left.Modules, Uaff.val) from a) := htφ
        exact hstep1.trans (congrArg _ htφ')
      have h2 : yP.underlying ∈ (𝟙_ Wbl.left.Modules).nonvanishingLocus
          (show Γ(𝟙_ Wbl.left.Modules, Uaff.val) from a) := by
        exact (Scheme.Modules.nonvanishingLocus_unit a).symm ▸ haBasic
      rw [h1]
      exact h2
    have htloc' : yP.underlying ∈ (Jobj ⊗ Ldual).nonvanishingLocus
        (Scheme.Modules.tmulRight Jobj sigmaU aJ) := htloc
    rw [Scheme.Modules.nonvanishingLocus_tmulRight] at htloc'
    have hσU : yP.underlying ∈ Ldual.nonvanishingLocus sigmaU := htloc'.2
    have hmap : Ldual.nonvanishingLocus sigmaU =
        Uaff.val ⊓ Ldual.nonvanishingLocus sigma :=
      Scheme.Modules.nonvanishingLocus_map
        (homOfLE (show Uaff.val ≤ (⊤ : Wbl.left.Opens) from le_top)) sigma
    exact (hmap ▸ hσU).2
  have hyU0 : yP.underlying ∈ tfr.X (core.indexAt yP) := core.mem_baseSet_at yP
  have hylocusσU0 : yP.underlying ∈ Ldual.nonvanishingLocus
      (Ldual.presheaf.map
        (homOfLE (show tfr.X (core.indexAt yP) ≤ (⊤ : Wbl.left.Opens) from le_top)).op
        sigma) := by
    have hmap0 : Ldual.nonvanishingLocus
        (Ldual.presheaf.map
          (homOfLE (show tfr.X (core.indexAt yP) ≤ (⊤ : Wbl.left.Opens) from le_top)).op
          sigma) =
        tfr.X (core.indexAt yP) ⊓ Ldual.nonvanishingLocus sigma :=
      Scheme.Modules.nonvanishingLocus_map
        (homOfLE (show tfr.X (core.indexAt yP) ≤ (⊤ : Wbl.left.Opens) from le_top)) sigma
    rw [hmap0]
    exact ⟨hyU0, hylocusσ⟩
  have hspan : Submodule.span (Wbl.left.presheaf.stalk yP.underlying)
      {Ldual.presheaf.germ (tfr.X (core.indexAt yP)) yP.underlying hyU0
        (Ldual.presheaf.map
          (homOfLE (show tfr.X (core.indexAt yP) ≤ (⊤ : Wbl.left.Opens) from le_top)).op
          sigma)} = ⊤ :=
    (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hyU0).mp hylocusσU0
  have hunitgerm := (Scheme.Modules.span_germ_eq_top_iff_isUnit Ldual
    (tfr.iso (core.indexAt yP)) (𝟙 _) _ hyU0).mp hspan
  have hbasic : yP.underlying ∈ Wbl.left.basicOpen
      (Scheme.Modules.trivializationCoordinate Ldual (tfr.iso (core.indexAt yP)) (𝟙 _)
        (Ldual.presheaf.map
          (homOfLE (show tfr.X (core.indexAt yP) ≤ (⊤ : Wbl.left.Opens) from le_top)).op
          sigma)) :=
    (Wbl.left.mem_basicOpen _ _ hyU0).mpr hunitgerm
  have hunitEval := (Point.mem_overOpen_basicOpen_iff_isUnit_evaluate _ yP hyU0).mp hbasic
  exact isUnit_iff_ne_zero.mp hunitEval

/-- The exceptional divisor class `[D̂]` restricts to zero along the infinity fixed
component: the canonical section of `O(D̂)` for the analytic linearization is nowhere zero
on `X × {∞}`, since `D̂` is disjoint from the infinity component. -/
theorem divisorRestrictionClassD_infinity_eq_zero
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : G[X,I]) (h : DegenerationHyperplaneClasses g) :
    let W := W[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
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
    let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
      equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
        h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
        h.analyticDivisor.lift_continuous
    let heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W),
        Point.continuousMap (masterBlowupIso X I).hom (t • w) =
          t • Point.continuousMap (masterBlowupIso X I).hom w := by
      intro t w
      change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
          (masterBlowupIso X I).hom =
        lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X I).hom) ≫
          ((𝟙 (Grp.X T) ⊗ₘ (masterBlowupIso X I).inv) ≫ g.action.smul ≫
            (masterBlowupIso X I).hom)
      rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
      congr 1
      rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let hinfeq : ∀ (t : ℂˣ) (x : ComplexPoint X),
        Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) (t • x) =
          t • Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x := by
      intro t x
      have hinf_eq : ∀ (t : ℂˣ) (x : ComplexPoint X),
          Point.continuousMap g.infinityComponent (t • x) =
            t • Point.continuousMap g.infinityComponent x :=
        masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
          (iF := g.infinityComponent) (by simp)
      have e1 : Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) (t • x) =
          Point.continuousMap (masterBlowupIso X I).hom
            (Point.continuousMap g.infinityComponent (t • x)) :=
        AlgebraicGeometry.Point.map_comp_apply _ _ _
      have e2 : Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x =
          Point.continuousMap (masterBlowupIso X I).hom
            (Point.continuousMap g.infinityComponent x) :=
        AlgebraicGeometry.Point.map_comp_apply _ _ _
      rw [e1, e2, hinf_eq, heqIso]
    (borelRestriction (ModuleCat.of ℂ ℂ)
      (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom)) hinfeq 2).hom
        classDBl = 0 := by
  let W := W[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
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
  let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
    equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
      h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
      h.analyticDivisor.lift_continuous
  have heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W),
      Point.continuousMap (masterBlowupIso X I).hom (t • w) =
        t • Point.continuousMap (masterBlowupIso X I).hom w := by
    intro t w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        (masterBlowupIso X I).hom =
      lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X I).hom) ≫
        ((𝟙 (Grp.X T) ⊗ₘ (masterBlowupIso X I).inv) ≫ g.action.smul ≫
          (masterBlowupIso X I).hom)
    rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
    congr 1
    rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinfeq' : ∀ (t : ℂˣ) (x : ComplexPoint X),
      Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) (t • x) =
        t • Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x := by
    intro t x
    have hinf_eq : ∀ (t : ℂˣ) (x : ComplexPoint X),
        Point.continuousMap g.infinityComponent (t • x) =
          t • Point.continuousMap g.infinityComponent x :=
      masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
        (iF := g.infinityComponent) (by simp)
    have e1 : Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) (t • x) =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.infinityComponent (t • x)) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    have e2 : Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.infinityComponent x) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    rw [e1, e2, hinf_eq, heqIso]
  obtain ⟨sWbl, hsWbl_eq, hsWbl_cont, hsWbl_equiv⟩ :=
    canonicalSectionEval_equivariant X I g h
  have hsWbl_ne : ∀ x : ComplexPoint X,
      sWbl (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x) ≠ 0 :=
    canonicalSectionEval_ne_zero_infinity X I g h sWbl hsWbl_eq
  obtain ⟨ρP, hHEqP, hP1, hPm, hPcont⟩ :=
    equivariantPullbackAction
      (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom)) hinfeq'
      core.Fiber h.analyticDivisor.lift h.analyticDivisor.lift_one
      h.analyticDivisor.lift_mul h.analyticDivisor.lift_continuous
  have hPeq := borelAssociatedPullbackEuler
    (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom)) hinfeq'
    core.Fiber h.analyticDivisor.lift h.analyticDivisor.lift_one
    h.analyticDivisor.lift_mul h.analyticDivisor.lift_continuous
    ρP hHEqP hP1 hPm hPcont
  have hgoal : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom)) hinfeq' 2).hom
        classDBl = 0 := by
    rw [show (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom)) hinfeq' 2).hom
          classDBl =
        ConcreteCategory.hom (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom)) hinfeq' 2)
          (equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
            h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
            h.analyticDivisor.lift_continuous) from rfl, hPeq]
    have hcont : Continuous (fun x =>
        (⟨x, sWbl (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x)⟩ :
          Bundle.TotalSpace ℂ
            ((⇑(Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom))) *ᵖ
              core.Fiber))) := by
      rw [Bundle.Pullback.continuous_iff]
      constructor
      · exact continuous_id
      · exact hsWbl_cont.comp (Point.continuousMap _).continuous
    have hequiv : ∀ (t : ℂˣ) (x : ComplexPoint X),
        ρP t x (sWbl (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x)) =
          sWbl (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) (t • x)) := by
      intro t x
      have heqρ : ρP t x (sWbl (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x)) =
          h.analyticDivisor.lift t
            (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x)
            (sWbl (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x)) :=
        eq_of_heq (hHEqP t x _)
      rw [heqρ, hsWbl_equiv, hinfeq']
    exact @equivariantFirstChernClass_eq_zero_of_equivariant_section (ComplexPoint X)
      _ _ _
      ((⇑(Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom))) *ᵖ core.Fiber)
      (fun y => inferInstanceAs (AddCommGroup (core.Fiber
        (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) y))))
      (fun y => inferInstanceAs (Module ℂ (core.Fiber
        (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) y))))
      _ _ _
      (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := core.Fiber)
        (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom)))
      ρP hP1 hPm hPcont _ hcont hequiv hsWbl_ne
  exact hgoal

/-- The remaining restriction identities for `[D̂]`: `κ_Z` factors through restriction to
the centre, the restriction of `[D̂]` to the special component `X̃` is the ordinary
exceptional divisor class `[D]` (as a Borel class), and its restriction to the centre `Z`
is the equivariant parameter `λ_Z`. -/
theorem divisorRestrictionClassD_special_center
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (g : G[X,I]) (h : DegenerationHyperplaneClasses g)
    (ρ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Z[X,I])))) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    let hfix (t : ℂˣ) (z : ComplexPoint Z[X,I]) :
        t • Point.map g.centerComponent z = Point.map g.centerComponent z := by
      let incl : Z[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I] := coprod.inr
      let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
      have : IsClosedImmersion components.left := g.fixed_closed
      have : Mono components := Over.mono_of_mono_left components
      have hincl : incl ≫ components = g.centerComponent := by
        simp [incl, components]
      have hfixed := (g.fixed_universal Z[X,I] g.centerComponent).mpr
        ⟨incl, hincl, fun f hf =>
          (cancel_mono components).mp (hf.trans hincl.symm)⟩
      change (Grp.X T ◁ g.centerComponent) ≫
          ModObj.smul (M := Grp.X T) (X := W[X,I]) =
        snd (Grp.X T) Z[X,I] ≫ g.centerComponent at hfixed
      change lift (ClosedPointAction.pointsEquiv.symm t)
          (z ≫ g.centerComponent) ≫ ModObj.smul (M := Grp.X T) (X := W[X,I]) =
        z ≫ g.centerComponent
      simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
        congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) z ≫ f) hfixed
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
    let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
      equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
        h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
        h.analyticDivisor.lift_continuous
    let heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W),
        Point.continuousMap (masterBlowupIso X I).hom (t • w) =
          t • Point.continuousMap (masterBlowupIso X I).hom w := by
      intro t w
      change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
          (masterBlowupIso X I).hom =
        lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X I).hom) ≫
          ((𝟙 (Grp.X T) ⊗ₘ (masterBlowupIso X I).inv) ≫ g.action.smul ≫
            (masterBlowupIso X I).hom)
      rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
      congr 1
      rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let hspeeq : ∀ (t : ℂˣ) (x : ComplexPoint Xt),
        Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) (t • x) =
          t • Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x := by
      intro t x
      have hspe_eq : ∀ (t : ℂˣ) (x : ComplexPoint Xt),
          Point.continuousMap g.special (t • x) =
            t • Point.continuousMap g.special x :=
        masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
          (iF := g.special) (by simp)
      have e1 : Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) (t • x) =
          Point.continuousMap (masterBlowupIso X I).hom
            (Point.continuousMap g.special (t • x)) :=
        AlgebraicGeometry.Point.map_comp_apply _ _ _
      have e2 : Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x =
          Point.continuousMap (masterBlowupIso X I).hom
            (Point.continuousMap g.special x) :=
        AlgebraicGeometry.Point.map_comp_apply _ _ _
      rw [e1, e2, hspe_eq, heqIso]
    let hceneq : ∀ (t : ℂˣ) (z : ComplexPoint Z),
        Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) (t • z) =
          t • Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) z := by
      intro t z
      have hcen_eq : ∀ (t : ℂˣ) (z : ComplexPoint Z),
          Point.continuousMap g.centerComponent (t • z) =
            t • Point.continuousMap g.centerComponent z :=
        masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
      have e1 : Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) (t • z) =
          Point.continuousMap (masterBlowupIso X I).hom
            (Point.continuousMap g.centerComponent (t • z)) :=
        AlgebraicGeometry.Point.map_comp_apply _ _ _
      have e2 : Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) z =
          Point.continuousMap (masterBlowupIso X I).hom
            (Point.continuousMap g.centerComponent z) :=
        AlgebraicGeometry.Point.map_comp_apply _ _ _
      rw [e1, e2, hcen_eq, heqIso]
    (∀ w : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
        (fun t z => by
          rw [show t • z = z from rfl]
          exact (hfix t z).symm) 2).hom w = 0 →
      ConcreteCategory.hom (kappaZ Z W g.centerComponent hfix ρ r hr) w = 0) ∧
    (borelRestriction (ModuleCat.of ℂ ℂ)
      (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)) hspeeq 2).hom classDBl =
      DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Xt) k : Type)) 2
        (ordinaryToBorelCohomology (ComplexPoint Xt) (fun _ _ => rfl)
          (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Xt)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (HodgeAtoms.masterExceptionalDivisorClass X I g))) ∧
    (borelRestriction (ModuleCat.of ℂ ℂ)
      (Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom)) hceneq 2).hom
        classDBl =
      DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) k : Type)) 2
        (borelLambda (ComplexPoint Z) ℂ) := by
  let W := W[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  have hfixScheme : (Grp.X T ◁ g.centerComponent) ≫
        ModObj.smul (M := Grp.X T) (X := W[X,I]) =
      snd (Grp.X T) Z[X,I] ≫ g.centerComponent := by
    let incl : Z[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I] := coprod.inr
    let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
    have : IsClosedImmersion components.left := g.fixed_closed
    have : Mono components := Over.mono_of_mono_left components
    have hincl : incl ≫ components = g.centerComponent := by
      simp [incl, components]
    have hfixed := (g.fixed_universal Z[X,I] g.centerComponent).mpr
      ⟨incl, hincl, fun f hf =>
        (cancel_mono components).mp (hf.trans hincl.symm)⟩
    change (Grp.X T ◁ g.centerComponent) ≫
        ModObj.smul (M := Grp.X T) (X := W[X,I]) =
      snd (Grp.X T) Z[X,I] ≫ g.centerComponent at hfixed
    exact hfixed
  have hfix : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      t • Point.map g.centerComponent z = Point.map g.centerComponent z := by
    intro t z
    change lift (ClosedPointAction.pointsEquiv.symm t)
        (z ≫ g.centerComponent) ≫ ModObj.smul (M := Grp.X T) (X := W[X,I]) =
      z ≫ g.centerComponent
    simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
      congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) z ≫ f) hfixScheme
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
  let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
    equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
      h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
      h.analyticDivisor.lift_continuous
  have heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W),
      Point.continuousMap (masterBlowupIso X I).hom (t • w) =
        t • Point.continuousMap (masterBlowupIso X I).hom w := by
    intro t w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        (masterBlowupIso X I).hom =
      lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X I).hom) ≫
        ((𝟙 (Grp.X T) ⊗ₘ (masterBlowupIso X I).inv) ≫ g.action.smul ≫
          (masterBlowupIso X I).hom)
    rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
    congr 1
    rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hspeeq : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
      Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) (t • x) =
        t • Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x := by
    intro t x
    have hspe_eq : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • x) =
          t • Point.continuousMap g.special x :=
      masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
        (iF := g.special) (by simp)
    have e1 : Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) (t • x) =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.special (t • x)) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    have e2 : Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.special x) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    rw [e1, e2, hspe_eq, heqIso]
  have hceneq : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) (t • z) =
        t • Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) z := by
    intro t z
    have hcen_eq : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z :=
      masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
    have e1 : Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) (t • z) =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.centerComponent (t • z)) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    have e2 : Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) z =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.centerComponent z) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    rw [e1, e2, hcen_eq, heqIso]
  -- Clause 1: `κ_Z` is center restriction followed by specialization.
  have hcl1 : ∀ w : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
        (fun t z => by
          rw [show t • z = z from rfl]
          exact (hfix t z).symm) 2).hom w = 0 →
      ConcreteCategory.hom (kappaZ Z[X,I] W g.centerComponent hfix ρ r hr) w = 0 := by
    intro w hw
    exact kappaZ_hom_eq_zero_of_borelRestriction_eq_zero Z[X,I] W g.centerComponent
      hfix ρ r hr w hw
  -- Clause 2: pullback along the special component, then the trivial-action Chern equality.
  have hcl2 : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)) hspeeq 2).hom
        classDBl =
      DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
        (ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (HodgeAtoms.masterExceptionalDivisorClass X I g))) := by
    obtain ⟨ρP, hHEqP, hP1, hPm, hPcont⟩ :=
      equivariantPullbackAction
        (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)) hspeeq
        core.Fiber h.analyticDivisor.lift h.analyticDivisor.lift_one
        h.analyticDivisor.lift_mul h.analyticDivisor.lift_continuous
    have hPeq := borelAssociatedPullbackEuler
      (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)) hspeeq
      core.Fiber h.analyticDivisor.lift h.analyticDivisor.lift_one
      h.analyticDivisor.lift_mul h.analyticDivisor.lift_continuous
      ρP hHEqP hP1 hPm hPcont
    have hA : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I])
        (v : core.Fiber (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x)),
        HEq (h.analyticDivisor.lift t
          (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x) v) v :=
      divisorRestrictionSpecial_lift_trivial X I g h
    have hρPtriv : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I])
        (v : ((⇑(Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom))) *ᵖ
          core.Fiber) x), HEq (ρP t x v) v :=
      fun t x v => (hHEqP t x v).trans (hA t x v)
    have htrivXt : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]), t • x = x :=
      fun t x => rfl
    have htriv := @trivial_action_equivariant_chern_eq (ComplexPoint Bl[X,I]) _ _ _
      htrivXt
      ((⇑(Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom))) *ᵖ core.Fiber)
      (fun y => inferInstanceAs (AddCommGroup (core.Fiber
        (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) y))))
      (fun y => inferInstanceAs (Module ℂ (core.Fiber
        (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) y))))
      _ _ _
      (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := core.Fiber)
        (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)))
      ρP hρPtriv hP1 hPm hPcont
    have hB : (-(Complex.finrank_real_complex ▸
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
            (TauCeti.pointIndexedCore ℂ ℂ
              ((⇑(Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom))) *ᵖ
                core.Fiber))).Fiber
          (Module.finrank ℝ ℂ)).hom
          (Classical.choose
            (complexCoeffOrientationThomClass_exists_unique
              (TauCeti.pointIndexedCore ℂ ℂ
                ((⇑(Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom))) *ᵖ
                  core.Fiber))).exists) :
        (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) 2)) =
      HodgeAtoms.masterExceptionalDivisorClass X I g :=
      specialPullbackEuler_eq_masterExceptional X I g h
    rw [show (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)) hspeeq 2).hom
          classDBl =
        ConcreteCategory.hom (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)) hspeeq 2)
          (equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
            h.analyticDivisor.lift h.analyticDivisor.lift_one
            h.analyticDivisor.lift_mul h.analyticDivisor.lift_continuous) from rfl,
      hPeq]
    refine Eq.trans htriv ?_
    refine Eq.trans (congrArg
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt 2) 2).hom) hB) ?_
    rw [ordinaryToBorelCohomology_apply_of (ComplexPoint Bl[X,I]) (fun _ _ => rfl) 2
        (HodgeAtoms.masterExceptionalDivisorClass X I g)]
    exact (@DirectSum.component.lof_self ℂ _ ℕ
      (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type))
      _ _ _ 2 _).symm
  -- Clause 3: through the exceptional divisor, via the hyperplane class at the center.
  have hcl3 : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom)) hceneq 2).hom
        classDBl =
      DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
        (borelLambda (ComplexPoint Z[X,I]) ℂ) := by
    let Dhat : Over S := Over.mk
      ((masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
        (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Dhat) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Dhat) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Dhat) := complexPoint_continuousSMul Dhat
    let σOver : Z[X,I] ⟶ Dhat := Over.homMk g.zeroSection (by
      have hc1 : g.zeroSection ≫
            (masterBlowupCentre X I).exceptionalDivisor.subschemeι =
          g.centerComponent.left ≫ eqToHom (masterBlowup_left X I) :=
        g.center_eq.symm
      calc g.zeroSection ≫ ((masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
              (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
          = g.centerComponent.left ≫ (masterBlowupBlowdown X I).left ≫
              (X ⊗ Pline).hom := by
            rw [← Category.assoc, hc1, ← Category.assoc, masterBlowupBlowdown_left]
            simp only [Category.assoc]
        _ = (Z[X,I]).hom := by
            rw [← Category.assoc, g.center_over, Category.assoc]
            exact congrArg (I.subschemeι ≫ ·) (Over.w _))
    have hσ : σOver ≫ masterBlowupExceptionalι X I = g.centerComponent := by
      apply Over.OverMorphism.ext
      show g.zeroSection ≫ (masterBlowupExceptionalι X I).left =
        g.centerComponent.left
      rw [masterBlowupExceptionalι_left, ← Category.assoc, ← g.center_eq,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hmonoι : Mono (masterBlowupExceptionalι X I) := by
      have hleft : Mono (masterBlowupExceptionalι X I).left := by
        rw [masterBlowupExceptionalι_left]
        infer_instance
      exact Over.mono_of_mono_left _
    have hσscheme : (Grp.X T ◁ σOver) ≫
          ModObj.smul (M := Grp.X T) (X := Dhat) =
        snd (Grp.X T) Z[X,I] ≫ σOver := by
      haveI : Mono (masterBlowupExceptionalι X I) := hmonoι
      apply (cancel_mono (masterBlowupExceptionalι X I)).mp
      calc ((Grp.X T ◁ σOver) ≫ ModObj.smul (M := Grp.X T) (X := Dhat)) ≫
            masterBlowupExceptionalι X I
          = (Grp.X T ◁ σOver) ≫
              (MonoidalLeftActionStruct.actionHomRight (Grp.X T)
                (masterBlowupExceptionalι X I) ≫ g.action.smul) := by
            rw [Category.assoc, g.exceptional_equivariant.smul_hom]
        _ = snd (Grp.X T) Z[X,I] ≫ σOver ≫ masterBlowupExceptionalι X I := by
            show (Grp.X T ◁ σOver) ≫ ((Grp.X T ◁ masterBlowupExceptionalι X I) ≫
              g.action.smul) =
            snd (Grp.X T) Z[X,I] ≫ σOver ≫ masterBlowupExceptionalι X I
            rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hσ,
              hfixScheme, ← hσ]
    have hσT : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap σOver (t • z) = t • Point.continuousMap σOver z := by
      intro t z
      change z ≫ σOver =
        lift (ClosedPointAction.pointsEquiv.symm t) (z ≫ σOver) ≫
          ModObj.smul (M := Grp.X T) (X := Dhat)
      simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
        (congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) z ≫ f)
          hσscheme).symm
    let jOver : Dhat ⟶ Wbl := Over.homMk
      (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl
    have hj_eq : ∀ (t : ℂˣ) (y : ComplexPoint Dhat),
        Point.continuousMap jOver (t • y) = t • Point.continuousMap jOver y := by
      intro t y
      have h := h.analyticInclusion_equivariant t y
      have hj : jOver = masterBlowupExceptionalι X I ≫ (masterBlowupIso X I).hom :=
        (masterBlowupExceptionalι_comp_iso X I).symm
      change (t • y) ≫ jOver =
        lift (ClosedPointAction.pointsEquiv.symm t) (y ≫ jOver) ≫
          ((𝟙 (Grp.X T) ⊗ₘ (masterBlowupIso X I).inv) ≫ g.action.smul ≫
            (masterBlowupIso X I).hom)
      rw [hj, ← Category.assoc]
      have h' : (t • y) ≫ masterBlowupExceptionalι X I =
          lift (ClosedPointAction.pointsEquiv.symm t)
            (y ≫ masterBlowupExceptionalι X I) ≫ g.action.smul := h
      rw [h', Category.assoc,
        ← Category.assoc (lift _ (y ≫ masterBlowupExceptionalι X I ≫ _))]
      congr 1
      rw [lift_map, Category.comp_id, Category.assoc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have hcenterEq : g.centerComponent ≫ (masterBlowupIso X I).hom = σOver ≫ jOver := by
      rw [← hσ, Category.assoc, masterBlowupExceptionalι_comp_iso]
    have hmap : Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) =
        (Point.continuousMap jOver).comp (Point.continuousMap σOver) :=
      ContinuousMap.ext fun z => by
        rw [hcenterEq]
        exact AlgebraicGeometry.Point.map_comp_apply _ _ _
    have hstab : ∀ {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
        [ContinuousSMul ℂˣ Y] (x : borelCohomology (ModuleCat.of ℂ ℂ) Y 2),
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 2 le_rfl).symm x = x := by
      intro Y _ _ _ x
      have h1 : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 2 le_rfl) x = x := by
        have happ := borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) Y 2 2 le_rfl
          (x : (borelApproximation Y 2).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) 2)
        rw [finiteModelInclusion_self, TopCat.singularCohomologyMap_id] at happ
        exact happ
      have h2 := LinearEquiv.symm_apply_apply
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 2 le_rfl) x
      rw [h1] at h2
      exact h2
    have hw : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σOver) hσT 2).hom
          h.pHat =
        -((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection (ComplexPoint Z[X,I]) 2)) 2).hom
          (weightOneChernClass 2)) := by
      have hww := exceptionalHyperplaneFixedCenterWeight g h σOver hσ hσT 2 le_rfl
      have hstabZ := hstab (Y := ComplexPoint Z[X,I])
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σOver) hσT 2).hom
          h.pHat)
      refine Eq.trans (b := (borelStabilityEquiv (ModuleCat.of ℂ ℂ)
        (ComplexPoint Z[X,I]) 2 2 le_rfl).symm
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σOver) hσT 2).hom
          h.pHat)) hstabZ.symm ?_
      exact hww
    have hpHat : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap jOver)
          hj_eq 2).hom classDBl = -h.pHat := by
      have hh := congrArg Neg.neg h.pHat_restriction
      rw [neg_neg] at hh
      exact hh.symm
    have hstep : (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom))
          hceneq 2).hom classDBl =
        -((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σOver)
          hσT 2).hom h.pHat) := by
      calc (borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom))
            hceneq 2).hom classDBl
          = (borelRestriction (ModuleCat.of ℂ ℂ)
              ((Point.continuousMap jOver).comp (Point.continuousMap σOver))
              (fun t y => by simp [hσT, hj_eq]) 2).hom classDBl := by
            simp only [hmap]
        _ = (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σOver) hσT 2).hom
              ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap jOver)
                hj_eq 2).hom classDBl) := by
            rw [borelRestriction_comp]
            rfl
        _ = -((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σOver)
              hσT 2).hom h.pHat) := by
            rw [hpHat, map_neg]
    rw [hstep]
    exact (congrArg (fun x => -x) hw).trans
      ((neg_neg _).trans (borelLambda_component_two_eq (ComplexPoint Z[X,I])).symm)
  exact ⟨hcl1, hcl2, hcl3⟩

/-- The images of the divisor-direction classes under the Kirwan maps vanish, as used in
Iritani's Proposition `prop:xy` (arXiv:2307.13555v3, lines 3128-3134): for every smooth
connected projective complex variety `X` and smooth connected closed `Z ⊂ X` of codimension
`r ≥ 2`, with the degeneration `W`, equivariant parameter `λ` (the degree-two piece of
`borelLambda`) and exceptional divisor class `[D̂]` (the equivariant first Chern class of
`O(D̂)` from `DegenerationHyperplaneClasses`), there is a class `[X]`, the class of the
fibre `X × {∞}`, characterized by its pull-backs to the fixed components: `-λ` along the
infinity component (the weight of the normal bundle of the fibre, the action being
`a • [x:y] = [x:ay]`, whose tangent weight at `∞ = [0:1]` is `-1`) and `0` along the special
component `X̃` and the centre `Z` (disjointness from the fibre over `∞`). With these,
`κ_Y([X]) = 0` and `κ_Y(λ - [D̂]) = 0` for each `Y ∈ {X, X̃, Z}`, `κ_Z` in degree two. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2"]
theorem divisorDirections_child2
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) (h : DegenerationHyperplaneClasses g)
    (ρ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Z[X,I])))) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    let hfix (t : ℂˣ) (z : ComplexPoint Z[X,I]) :
        t • Point.map g.centerComponent z = Point.map g.centerComponent z := by
      let incl : Z[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I] := coprod.inr
      let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
      have : IsClosedImmersion components.left := g.fixed_closed
      have : Mono components := Over.mono_of_mono_left components
      have hincl : incl ≫ components = g.centerComponent := by
        simp [incl, components]
      have hfixed := (g.fixed_universal Z[X,I] g.centerComponent).mpr
        ⟨incl, hincl, fun f hf =>
          (cancel_mono components).mp (hf.trans hincl.symm)⟩
      change (Grp.X T ◁ g.centerComponent) ≫
          ModObj.smul (M := Grp.X T) (X := W[X,I]) =
        snd (Grp.X T) Z[X,I] ≫ g.centerComponent at hfixed
      change lift (ClosedPointAction.pointsEquiv.symm t)
          (z ≫ g.centerComponent) ≫ ModObj.smul (M := Grp.X T) (X := W[X,I]) =
        z ≫ g.centerComponent
      simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
        congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) z ≫ f) hfixed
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
    let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
      equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
        h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
        h.analyticDivisor.lift_continuous
    let heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W),
        Point.continuousMap (masterBlowupIso X I).hom (t • w) =
          t • Point.continuousMap (masterBlowupIso X I).hom w := by
      intro t w
      change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
          (masterBlowupIso X I).hom =
        lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X I).hom) ≫
          ((𝟙 (Grp.X T) ⊗ₘ (masterBlowupIso X I).inv) ≫ g.action.smul ≫ (masterBlowupIso X I).hom)
      rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
      congr 1
      rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let classD : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2 :=
      ConcreteCategory.hom
        (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap (masterBlowupIso X I).hom) heqIso 2)
        classDBl
    let lam : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2 :=
      (borelLambda (ComplexPoint W) ℂ) 2
    let ρrest := masterBorelRestriction (R := ℂ) X I g
    let rX := (AddMonoidHom.fst _ _).comp ρrest.toRingHom.toAddMonoidHom
    let rZ := (AddMonoidHom.fst _ _).comp
      ((AddMonoidHom.snd _ _).comp ρrest.toRingHom.toAddMonoidHom)
    let rXt := (AddMonoidHom.snd _ _).comp
      ((AddMonoidHom.snd _ _).comp ρrest.toRingHom.toAddMonoidHom)
    ∃ ξX : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      rX (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) =
        -borelLambda (ComplexPoint X) ℂ ∧
      rZ (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) = 0 ∧
      rXt (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) = 0 ∧
      ConcreteCategory.hom (kirwanMapX g 2) ξX = 0 ∧
      ConcreteCategory.hom (kirwanMapXTilde h 2) ξX = 0 ∧
      ConcreteCategory.hom (kappaZ Z W g.centerComponent hfix ρ r hr) ξX = 0 ∧
      ConcreteCategory.hom (kirwanMapX g 2) (lam - classD) = 0 ∧
      ConcreteCategory.hom (kirwanMapXTilde h 2) (lam - classD) = 0 ∧
      ConcreteCategory.hom (kappaZ Z W g.centerComponent hfix ρ r hr) (lam - classD) = 0 := by
  classical
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  have htrivBl : ∀ (t : ℂˣ) (y : ComplexPoint Bl[X,I]), t • y = y := fun t y => rfl
  -- The three fixed-component inclusions on complex points, with equivariance.
  have hinf_eq : ∀ (t : ℂˣ) (x : ComplexPoint X),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hcen_eq : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap g.centerComponent (t • z) =
        t • Point.continuousMap g.centerComponent z :=
    masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
  have hspe_eq : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • x) =
        t • Point.continuousMap g.special x :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  -- The blowup model `Wbl`, its bundle core, divisor class, and equivariance of the iso.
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
  let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
    equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
      h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
      h.analyticDivisor.lift_continuous
  let heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap (masterBlowupIso X I).hom (t • w) =
        t • Point.continuousMap (masterBlowupIso X I).hom w := by
    intro t w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        (masterBlowupIso X I).hom =
      lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X I).hom) ≫
        ((𝟙 (Grp.X T) ⊗ₘ (masterBlowupIso X I).inv) ≫ g.action.smul ≫
          (masterBlowupIso X I).hom)
    rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
    congr 1
    rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let classD : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2 :=
    ConcreteCategory.hom
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap (masterBlowupIso X I).hom)
        heqIso 2)
      classDBl
  let lam2 : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2 :=
    (borelLambda (ComplexPoint W[X,I]) ℂ) 2
  -- Component extraction commutes with Borel ring pullbacks.
  have hcomp_pull : ∀ {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (f : C(Y, ComplexPoint W[X,I])) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
      (k : ℕ) (v : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ),
      DirectSum.component ℂ ℕ
          (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) k
          (borelCohomologyRingPullback (R := ℂ) f hf v) =
        (borelRestriction (ModuleCat.of ℂ ℂ) f hf k).hom
          (DirectSum.component ℂ ℕ
            (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) j : Type)) k v) := by
    intro Y _ _ _ f hf k v
    induction v using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | of j b =>
      rw [← DirectSum.lof_eq_of ℂ, borelCohomologyRingPullback_apply_of]
      by_cases hjk : j = k
      · subst hjk
        rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
      · have h1 : DirectSum.component ℂ ℕ
            (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) k
            ((DirectSum.lof ℂ ℕ _ j) ((borelRestriction (ModuleCat.of ℂ ℂ) f hf j).hom b)) = 0 := by
          rw [DirectSum.component.of]
          simp [hjk]
        have h2 : DirectSum.component ℂ ℕ
            (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) j : Type)) k
            ((DirectSum.lof ℂ ℕ _ j) b) = 0 := by
          rw [DirectSum.component.of]
          simp [hjk]
        rw [h1, h2, map_zero]
  -- The class `[X]`: degree-two part of the `X`-support of the unit.
  let push := masterBorelSupportGysin (R := ℂ) X I r hr hcodim g
  let U : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ := push.2.1 1
  let ξX : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2 :=
    DirectSum.component ℂ ℕ
      (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) j : Type)) 2 U
  have hs := masterBorelSupportRestrictions X I r hr hcodim g
  have hρapply := masterBorelRestriction_apply (R := ℂ) X I g
  -- Pure-degree-two elements of the Borel rings of the fixed components.
  have hpure : ∀ {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y],
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
          (DirectSum.component ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
            (borelLambda Y ℂ)) =
        borelLambda Y ℂ := by
    intro Y _ _ _
    apply DirectSum.ext_component (R := ℂ)
    intro k
    by_cases hk : k = 2
    · subst hk
      rw [← DirectSum.lof_eq_of ℂ, DirectSum.component.lof_self, ← DirectSum.apply_eq_component]
    · rw [← DirectSum.lof_eq_of ℂ, DirectSum.component.of, dif_neg (Ne.symm hk),
        ← DirectSum.apply_eq_component]
      exact (DFinsupp.single_eq_of_ne (β := fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type))
        hk).symm
  have hpureX := hpure (Y := ComplexPoint X)
  have hpureZ := hpure (Y := ComplexPoint Z[X,I])
  have hpureXt := hpure (Y := ComplexPoint Bl[X,I])
  have hpureW : DirectSum.of
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2
        lam2 =
      borelLambda (ComplexPoint W[X,I]) ℂ := rfl
  -- Ring pullback of a pure degree-two class is the degree-wise Borel restriction.
  have hpull_of : ∀ {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (f : C(Y, ComplexPoint W[X,I])) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
      (w : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2),
      borelCohomologyRingPullback (R := ℂ) f hf (DirectSum.of _ 2 w) =
        DirectSum.of _ 2 ((borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom w) := by
    intro Y _ _ _ f hf w
    rw [← DirectSum.lof_eq_of ℂ, borelCohomologyRingPullback_apply_of, DirectSum.lof_eq_of ℂ]
  -- Restrictions of `ξX` to the three fixed components, at ring level.
  have hξX1 : (masterBorelRestriction (R := ℂ) X I g
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξX)).1 =
        -borelLambda (ComplexPoint X) ℂ := by
    have h2 := congrArg Prod.fst (hρapply U)
    dsimp only at h2
    have hcomp : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent)
          hinf_eq 2).hom ξX =
        DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
          (-borelLambda (ComplexPoint X) ℂ) := by
      have hc := hcomp_pull (Point.continuousMap g.infinityComponent) hinf_eq 2 U
      rw [← h2, show U = push.2.1 1 from rfl, hs.2.2.2.2.2.1 1, mul_one] at hc
      exact hc.symm
    calc (masterBorelRestriction (R := ℂ) X I g
          (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξX)).1
        = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hinf_eq
            (DirectSum.of _ 2 ξX) := congrArg Prod.fst (hρapply _)
      _ = DirectSum.of _ 2 ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.infinityComponent) hinf_eq 2).hom ξX) :=
          hpull_of _ hinf_eq ξX
      _ = DirectSum.of _ 2 (DirectSum.component ℂ ℕ
            (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
            (-borelLambda (ComplexPoint X) ℂ)) := by rw [hcomp]
      _ = -borelLambda (ComplexPoint X) ℂ := by
          have hneg := congrArg Neg.neg hpureX
          simpa using hneg
  have hξX2 : (masterBorelRestriction (R := ℂ) X I g
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξX)).2.1 =
        0 := by
    have h2 := congrArg (fun x => x.2.1) (hρapply U)
    dsimp only at h2
    have hcomp : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
          hcen_eq 2).hom ξX = 0 := by
      have hc := hcomp_pull (Point.continuousMap g.centerComponent) hcen_eq 2 U
      rw [← h2, show U = push.2.1 1 from rfl, hs.2.2.2.1 1, map_zero] at hc
      exact hc.symm
    calc (masterBorelRestriction (R := ℂ) X I g
          (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξX)).2.1
        = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hcen_eq
            (DirectSum.of _ 2 ξX) := congrArg (fun x => x.2.1) (hρapply _)
      _ = DirectSum.of _ 2 ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.centerComponent) hcen_eq 2).hom ξX) :=
          hpull_of _ hcen_eq ξX
      _ = DirectSum.of _ 2 0 := by rw [hcomp]
      _ = 0 := by rw [← DirectSum.lof_eq_of ℂ, map_zero]
  have hξX3 : (masterBorelRestriction (R := ℂ) X I g
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξX)).2.2 =
        0 := by
    have h2 := congrArg (fun x => x.2.2) (hρapply U)
    dsimp only at h2
    have hcomp : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special)
          hspe_eq 2).hom ξX = 0 := by
      have hc := hcomp_pull (Point.continuousMap g.special) hspe_eq 2 U
      rw [← h2, show U = push.2.1 1 from rfl, hs.2.1 1, map_zero] at hc
      exact hc.symm
    calc (masterBorelRestriction (R := ℂ) X I g
          (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξX)).2.2
        = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hspe_eq
            (DirectSum.of _ 2 ξX) := congrArg (fun x => x.2.2) (hρapply _)
      _ = DirectSum.of _ 2 ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.special) hspe_eq 2).hom ξX) :=
          hpull_of _ hspe_eq ξX
      _ = DirectSum.of _ 2 0 := by rw [hcomp]
      _ = 0 := by rw [← DirectSum.lof_eq_of ℂ, map_zero]
  -- Restriction of `λ` to fixed components pulls back to `λ` there.
  have hlam_pull : ∀ {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (f : C(Y, ComplexPoint W[X,I])) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y),
      (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom lam2 =
        DirectSum.component ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
          (borelLambda Y ℂ) := by
    intro Y _ _ _ f hf
    have hc := hcomp_pull f hf 2 (borelLambda (ComplexPoint W[X,I]) ℂ)
    rw [borelCohomologyRingPullback_lambda] at hc
    exact hc.symm
  -- The three hard restriction identities for `classD`.
  have hinfeq : ∀ (t : ℂˣ) (x : ComplexPoint X),
      Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) (t • x) =
        t • Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x := by
    intro t x
    have e1 : Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) (t • x) =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.infinityComponent (t • x)) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    have e2 : Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) x =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.infinityComponent x) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    rw [e1, e2, hinf_eq, heqIso]
  have hspeeq : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
      Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) (t • x) =
        t • Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x := by
    intro t x
    have e1 : Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) (t • x) =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.special (t • x)) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    have e2 : Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.special x) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    rw [e1, e2, hspe_eq, heqIso]
  have hceneq : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) (t • z) =
        t • Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) z := by
    intro t z
    have e1 : Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) (t • z) =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.centerComponent (t • z)) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    have e2 : Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) z =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.centerComponent z) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    rw [e1, e2, hcen_eq, heqIso]
  have hrestrX : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap g.infinityComponent) hinf_eq 2).hom classD = 0 := by
    have hcomp : (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom)) hinfeq 2).hom
          classDBl = 0 :=
      divisorRestrictionClassD_infinity_eq_zero X I g h
    have hcc := borelRestriction_comp (ModuleCat.of ℂ ℂ)
      (Point.continuousMap (masterBlowupIso X I).hom) heqIso
      (Point.continuousMap g.infinityComponent) hinf_eq 2
    have hmap : Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom) =
        (Point.continuousMap (masterBlowupIso X I).hom).comp
          (Point.continuousMap g.infinityComponent) :=
      ContinuousMap.ext fun y => AlgebraicGeometry.Point.map_comp_apply _ _ _
    calc (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent)
          hinf_eq 2).hom classD
        = (borelRestriction (ModuleCat.of ℂ ℂ)
            ((Point.continuousMap (masterBlowupIso X I).hom).comp
              (Point.continuousMap g.infinityComponent))
            (fun t y => by simp [hinf_eq, heqIso]) 2).hom classDBl := by
          rw [borelRestriction_comp]
          rfl
      _ = (borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap (g.infinityComponent ≫ (masterBlowupIso X I).hom))
            hinfeq 2).hom classDBl := by
          simp only [hmap]
      _ = 0 := hcomp
  obtain ⟨hκZ', hHXt, hHRZ⟩ := divisorRestrictionClassD_special_center X I r hr g h ρ
  have hrestrXt : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap g.special) hspe_eq 2).hom classD =
      DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
        (ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivBl
          (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (masterExceptionalDivisorClass X I g))) := by
    have hcomp : (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)) hspeeq 2).hom
          classDBl =
        DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
          (ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivBl
            (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
              (masterExceptionalDivisorClass X I g))) :=
      hHXt
    have hcc := borelRestriction_comp (ModuleCat.of ℂ ℂ)
      (Point.continuousMap (masterBlowupIso X I).hom) heqIso
      (Point.continuousMap g.special) hspe_eq 2
    have hmap : Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) =
        (Point.continuousMap (masterBlowupIso X I).hom).comp
          (Point.continuousMap g.special) :=
      ContinuousMap.ext fun y => AlgebraicGeometry.Point.map_comp_apply _ _ _
    calc (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hspe_eq 2).hom
          classD
        = (borelRestriction (ModuleCat.of ℂ ℂ)
            ((Point.continuousMap (masterBlowupIso X I).hom).comp
              (Point.continuousMap g.special))
            (fun t y => by simp [hspe_eq, heqIso]) 2).hom classDBl := by
          rw [borelRestriction_comp]
          rfl
      _ = (borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)) hspeeq 2).hom
            classDBl := by
          simp only [hmap]
      _ = DirectSum.component ℂ ℕ
            (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
            (ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivBl
              (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
                (masterExceptionalDivisorClass X I g))) := hcomp
  have hrestrZ : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap g.centerComponent) hcen_eq 2).hom classD =
      DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
        (borelLambda (ComplexPoint Z[X,I]) ℂ) := by
    have hcomp : (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom)) hceneq 2).hom
          classDBl =
        DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
          (borelLambda (ComplexPoint Z[X,I]) ℂ) :=
      hHRZ
    have hcc := borelRestriction_comp (ModuleCat.of ℂ ℂ)
      (Point.continuousMap (masterBlowupIso X I).hom) heqIso
      (Point.continuousMap g.centerComponent) hcen_eq 2
    have hmap : Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom) =
        (Point.continuousMap (masterBlowupIso X I).hom).comp
          (Point.continuousMap g.centerComponent) :=
      ContinuousMap.ext fun y => AlgebraicGeometry.Point.map_comp_apply _ _ _
    calc (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
          hcen_eq 2).hom classD
        = (borelRestriction (ModuleCat.of ℂ ℂ)
            ((Point.continuousMap (masterBlowupIso X I).hom).comp
              (Point.continuousMap g.centerComponent))
            (fun t y => by simp [hcen_eq, heqIso]) 2).hom classDBl := by
          rw [borelRestriction_comp]
          rfl
      _ = (borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap (g.centerComponent ≫ (masterBlowupIso X I).hom))
            hceneq 2).hom classDBl := by
          simp only [hmap]
      _ = DirectSum.component ℂ ℕ
            (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
            (borelLambda (ComplexPoint Z[X,I]) ℂ) := hcomp
  -- Assemble the nine conclusions.
  have hκX : ∀ (w : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)
      (a : BorelCohomologyRing (ComplexPoint X) ℂ),
      (masterBorelRestriction (R := ℂ) X I g
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 w)).1 =
        borelLambda (ComplexPoint X) ℂ * a →
      (kirwanMapX g 2).hom w = 0 := by
    intro w a hw
    have htot : (DirectSum.toModule ℂ ℕ _
          (fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom))
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 w) = 0 :=
      kirwanMapX_eq_zero_of_restriction_eq_lambda_mul X I g _ a hw
    rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof, LinearMap.comp_apply] at htot
    have hc := congrArg (DirectSum.component ℂ ℕ
      (fun k => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k).obj (Opposite.op (TopCat.of (ComplexPoint X))))) 2) htot
    rw [DirectSum.component.lof_self, map_zero] at hc
    exact hc
  have hκXξ : (kirwanMapX g 2).hom ξX = 0 := by
    apply hκX ξX (-1)
    rw [hξX1, mul_neg, mul_one]
  have hκXD : (kirwanMapX g 2).hom (lam2 - classD) = 0 := by
    apply hκX (lam2 - classD) 1
    calc (masterBorelRestriction (R := ℂ) X I g
          (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2
            (lam2 - classD))).1
        = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hinf_eq
            (DirectSum.of _ 2 (lam2 - classD)) := congrArg Prod.fst (hρapply _)
      _ = DirectSum.of _ 2 ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.infinityComponent) hinf_eq 2).hom (lam2 - classD)) :=
          hpull_of _ hinf_eq _
      _ = DirectSum.of _ 2 (DirectSum.component ℂ ℕ
            (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
            (borelLambda (ComplexPoint X) ℂ)) := by
          rw [map_sub, hlam_pull _ hinf_eq, hrestrX, sub_zero]
      _ = borelLambda (ComplexPoint X) ℂ * 1 := by
          rw [hpureX]
          exact (mul_one _).symm
  obtain ⟨hDcomm, e, hlambda, hC, heval⟩ :=
    masterBorelKirwanEvaluation X I r hr hcodim g h
  have hκXt : ∀ (w : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2),
      (masterBorelRestriction (R := ℂ) X I g
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 w)).2.2 =
        0 ∨
      (masterBorelRestriction (R := ℂ) X I g
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 w)).2.2 =
        borelLambda (ComplexPoint Bl[X,I]) ℂ -
          ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivBl
            (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
              (masterExceptionalDivisorClass X I g)) →
      (kirwanMapXTilde h 2).hom w = 0 := by
    intro w hw
    have htot : masterKirwanMapTotal X I g h
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 w) = 0 := by
      rw [heval]
      rcases hw with hw0 | hwD
      · rw [hw0, map_zero, map_zero]
      · rw [hwD]
        have hsub : e.symm (borelLambda (ComplexPoint Bl[X,I]) ℂ -
              ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivBl
                (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
                  (masterExceptionalDivisorClass X I g))) =
            (Polynomial.X : Polynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ)) -
              (Polynomial.C
                (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
                  (masterExceptionalDivisorClass X I g)) :
                Polynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ)) := by
          apply e.injective
          rw [e.apply_symm_apply, map_sub, hlambda, hC]
        rw [hsub]
        simp
    rw [masterKirwanMapTotal_apply_of] at htot
    have hc := congrArg (DirectSum.component ℂ ℕ
      (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2) htot
    rw [← DirectSum.lof_eq_of ℂ, DirectSum.component.lof_self, map_zero] at hc
    exact hc
  have hκXtξ : (kirwanMapXTilde h 2).hom ξX = 0 :=
    hκXt ξX (Or.inl hξX3)
  have hpureOD : DirectSum.of
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
        (DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
          (ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivBl
            (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
              (masterExceptionalDivisorClass X I g)))) =
      ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivBl
        (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
          (masterExceptionalDivisorClass X I g)) := by
    apply DirectSum.ext_component (R := ℂ)
    intro k
    by_cases hk : k = 2
    · subst hk
      rw [← DirectSum.lof_eq_of ℂ, DirectSum.component.lof_self]
    · rw [← DirectSum.lof_eq_of ℂ, DirectSum.component.of, dif_neg (Ne.symm hk)]
      have hOD := ordinaryToBorelCohomology_apply_of (ComplexPoint Bl[X,I]) htrivBl 2
        (masterExceptionalDivisorClass X I g)
      rw [hOD, ← DirectSum.apply_eq_component]
      exact (DFinsupp.single_eq_of_ne
        (β := fun j => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) j : Type)) hk).symm
  have hκXtD : (kirwanMapXTilde h 2).hom (lam2 - classD) = 0 := by
    apply hκXt (lam2 - classD)
    right
    calc (masterBorelRestriction (R := ℂ) X I g
          (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2
            (lam2 - classD))).2.2
        = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hspe_eq
            (DirectSum.of _ 2 (lam2 - classD)) := congrArg (fun x => x.2.2) (hρapply _)
      _ = DirectSum.of _ 2 ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.special) hspe_eq 2).hom (lam2 - classD)) :=
          hpull_of _ hspe_eq _
      _ = DirectSum.of _ 2 (DirectSum.component ℂ ℕ
              (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
              (borelLambda (ComplexPoint Bl[X,I]) ℂ)) -
            DirectSum.of _ 2 (DirectSum.component ℂ ℕ
              (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
              (ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivBl
                (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
                  (masterExceptionalDivisorClass X I g)))) := by
          rw [map_sub, hlam_pull _ hspe_eq, hrestrXt]
          simp only [← DirectSum.lof_eq_of ℂ]
          rw [map_sub]
      _ = borelLambda (ComplexPoint Bl[X,I]) ℂ -
            ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivBl
              (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
                (masterExceptionalDivisorClass X I g)) := by
          rw [hpureXt, hpureOD]
  refine ⟨ξX, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (masterBorelRestriction (R := ℂ) X I g
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξX)).1 =
      -borelLambda (ComplexPoint X) ℂ
    exact hξX1
  · show (masterBorelRestriction (R := ℂ) X I g
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξX)).2.1 =
      0
    exact hξX2
  · show (masterBorelRestriction (R := ℂ) X I g
        (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξX)).2.2 =
      0
    exact hξX3
  · exact hκXξ
  · exact hκXtξ
  · apply hκZ'
    exact (show (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
      hcen_eq 2).hom ξX = 0 from by
      have hc := hcomp_pull (Point.continuousMap g.centerComponent) hcen_eq 2 U
      have h2 := congrArg (fun x => x.2.1) (hρapply U)
      dsimp only at h2
      rw [← h2, show U = push.2.1 1 from rfl, hs.2.2.2.1 1, map_zero] at hc
      exact hc.symm)
  · exact hκXD
  · exact hκXtD
  · apply hκZ'
    exact (show (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
      hcen_eq 2).hom (lam2 - classD) = 0 from by
      rw [map_sub, hlam_pull _ hcen_eq, hrestrZ, sub_self])

end HodgeAtoms
