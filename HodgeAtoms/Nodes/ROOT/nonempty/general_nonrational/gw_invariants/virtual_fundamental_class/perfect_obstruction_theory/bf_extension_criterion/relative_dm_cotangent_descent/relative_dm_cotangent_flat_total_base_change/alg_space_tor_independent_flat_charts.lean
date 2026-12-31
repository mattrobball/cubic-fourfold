module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Etale
import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeStalk
import StacksFrontier.AlgebraicGeometry.Perfect.TorIndependence
import StacksFrontier.AlgebraicGeometry.Spaces.Category
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionQC
import StacksFrontier.AlgebraicGeometry.Spaces.FibreProduct
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceSchemeComparison
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsBigFppfRepresentable
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.Homology.Tor.Independence
import StacksFrontier.Homology.Tor.IndependenceDescent
import StacksFrontier.Homology.Tor.IndependenceTransitivity
import StacksFrontier.RingTheory.Koszul.TorIndependence
import StacksFrontier.RingTheory.Tor.Balancing.Naturality
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.alg_space_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.atlas_dim_le
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-! ### Part A: Pure algebra and scheme-level Tor independence -/

/-- The local algebra behind the chart argument. The first Tor vanishing is change of rings
along the flat map `R → B`; the second follows from flatness over the tensor chart. -/
private theorem torIndependent_of_flat_tensorProduct_lift
    {R B A C E : Type u}
    [CommRing R] [CommRing B] [CommRing A] [CommRing C] [CommRing E]
    [Algebra R B] [Algebra R A] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
    [Algebra R E] [Algebra B E] [IsScalarTower R B E]
    (fA : A →ₐ[R] E)
    (hRB : RingHom.Flat (algebraMap R B))
    (hRC : Module.Flat R C)
    (hflat : RingHom.Flat (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom B B E) fA (fun _ _ => Commute.all _ _)).toRingHom) :
    Stacks.RingTheory.TorIndependence.TorIndependent B E C := by
  let D := B ⊗[R] A
  let : Algebra B D := Algebra.TensorProduct.leftAlgebra
  let : IsScalarTower R B D := inferInstance
  let : Module.Flat R C := hRC
  let eD := ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := B) (ModuleCat.of R A)
  have hflip : Stacks.RingTheory.TorIndependence.TorIndependent B C D := by
    rw [Stacks.RingTheory.TorIndependence.torIndependent_iff_isZero_tor]
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    let eC : ModuleCat.of R C ≅
        (ModuleCat.restrictScalars (algebraMap R B)).obj (ModuleCat.of B C) :=
      (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := B) C).symm
    have hzC : IsZero (((Tor (ModuleCat R) (k + 1)).obj (ModuleCat.of R C)).obj
        (ModuleCat.of R A)) :=
      ModuleCat.isZero_Tor_succ_of_flat (ModuleCat.of R C) (ModuleCat.of R A) k
    have hzR : IsZero (((Tor (ModuleCat R) (k + 1)).obj
        ((ModuleCat.restrictScalars (algebraMap R B)).obj (ModuleCat.of B C))).obj
          (ModuleCat.of R A)) :=
      hzC.of_iso (((Tor (ModuleCat R) (k + 1)).mapIso eC.symm).app (ModuleCat.of R A))
    have hzExt := (ModuleCat.isZero_Tor_restrictScalars_iff (algebraMap R B) hRB
      (ModuleCat.of B C) (ModuleCat.of R A) (k + 1)).mp hzR
    exact hzExt.of_iso
      (((Tor (ModuleCat B) (k + 1)).obj (ModuleCat.of B C)).mapIso eD.symm)
  have h₁ : Stacks.RingTheory.TorIndependence.TorIndependent B D C := by
    rw [Stacks.RingTheory.TorIndependence.torIndependent_iff_isZero_tor]
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e⟩ := Stacks.tor_symm_canonically_iso B (k + 1)
    have hzCD := (Stacks.RingTheory.TorIndependence.torIndependent_iff_isZero_tor B C D).mp hflip
      (k + 1) (by omega)
    exact hzCD.of_iso ((e.app (ModuleCat.of B C)).app (ModuleCat.of B D)).symm
  let e : D →ₐ[B] E :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom B B E) fA
      (fun _ _ => Commute.all _ _)
  let : Algebra D E := e.toRingHom.toAlgebra
  have hflatD : Module.Flat D E := by
    apply (RingHom.flat_algebraMap_iff).mp
    change RingHom.Flat e.toRingHom
    exact hflat
  have h₂ : Stacks.RingTheory.TorIndependence.TorIndependent D E (D ⊗[B] C) := by
    rw [Stacks.RingTheory.TorIndependence.torIndependent_iff_isZero_tor]
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    let : Module.Flat D E := hflatD
    exact ModuleCat.isZero_Tor_succ_of_flat (ModuleCat.of D E)
      (ModuleCat.of D (D ⊗[B] C)) k
  exact Stacks.RingTheory.TorIndependence.torIndependent_of_torIndependent_tensorProduct
    h₁ h₂

/-- Upstairs scheme Tor independence: if `TV → PS` and `TV' → TV → PS` are flat and
`TU → AX ×_{PS} TV` is flat, then `TV'` and `TU` are Tor independent over `TV`. -/
private theorem scheme_torIndependent_of_flat_over_base_flat_pullback
    {PS AX TV TV' TU : Scheme.{u}}
    (pV : TV ⟶ PS) (pX : AX ⟶ PS) (qV : TV' ⟶ TV)
    (rU : TU ⟶ pullback pX pV)
    [Flat pV] [Flat (qV ≫ pV)] [Flat rU] :
    Stacks.AlgebraicGeometry.TorIndependent qV (rU ≫ pullback.snd pX pV) := by
  rw [Stacks.AlgebraicGeometry.torIndependent_iff]
  intro v' u hvu
  let p : (pullback pX pV).carrier := rU.base u
  let v : TV.carrier := (pullback.snd pX pV).base p
  let x : AX.carrier := (pullback.fst pX pV).base p
  let s : PS.carrier := (pullback.fst pX pV ≫ pX).base p
  have hpb : (pullback.fst pX pV ≫ pX).base p = (pullback.snd pX pV ≫ pV).base p :=
    congrArg (fun k : pullback pX pV ⟶ PS => k.base p) pullback.condition
  have hv_eq : qV.base v' = v := hvu
  have hs_v' : s = (qV ≫ pV).base v' := by
    change (pullback.fst pX pV ≫ pX).base p = pV.base (qV.base v')
    rw [hpb, hv_eq]
    rfl
  let R := PS.presheaf.stalk s
  let A := AX.presheaf.stalk x
  let B := TV.presheaf.stalk v
  let C := TV'.presheaf.stalk v'
  let D := (pullback pX pV).presheaf.stalk p
  let E := TU.presheaf.stalk u
  let : Algebra R A := (pX.stalkMap x).hom.toAlgebra
  let : Algebra R B := ((eqToHom (congrArg PS.presheaf.stalk hpb)) ≫ pV.stalkMap v).hom.toAlgebra
  let : Algebra R C := ((eqToHom (congrArg PS.presheaf.stalk hs_v')) ≫ (qV ≫ pV).stalkMap v').hom.toAlgebra
  let : Algebra B C := ((eqToHom (congrArg TV.presheaf.stalk hv_eq.symm)) ≫ qV.stalkMap v').hom.toAlgebra
  let : Algebra B E := ((rU ≫ pullback.snd pX pV).stalkMap u).hom.toAlgebra
  let : Algebra R E := ((algebraMap B E).comp (algebraMap R B)).toAlgebra
  let : IsScalarTower R B E := IsScalarTower.of_algebraMap_eq' rfl
  have hRBC : (algebraMap B C).comp (algebraMap R B) = algebraMap R C := by
    have h1 := Scheme.Hom.stalkMap_congr_point pV v (qV.base v') hv_eq.symm
    rw [Stacks.AlgebraicGeometry.stalkCongr_of_eq TV.presheaf hv_eq.symm,
      Stacks.AlgebraicGeometry.stalkCongr_of_eq PS.presheaf (congrArg pV.base hv_eq.symm)] at h1
    have h2 := Scheme.Hom.stalkMap_comp qV pV v'
    change ((eqToHom (congrArg TV.presheaf.stalk hv_eq.symm) ≫ qV.stalkMap v').hom).comp
        ((eqToHom (congrArg PS.presheaf.stalk hpb) ≫ pV.stalkMap v).hom) =
      (eqToHom (congrArg PS.presheaf.stalk hs_v') ≫ (qV ≫ pV).stalkMap v').hom
    apply CommRingCat.hom_ext_iff.mp
    show (eqToHom (congrArg PS.presheaf.stalk hpb) ≫ pV.stalkMap v) ≫
        (eqToHom (congrArg TV.presheaf.stalk hv_eq.symm) ≫ qV.stalkMap v') =
      eqToHom (congrArg PS.presheaf.stalk hs_v') ≫ (qV ≫ pV).stalkMap v'
    have hpb' : s = pV.base v := hpb
    have h1' : (eqToHom (congrArg PS.presheaf.stalk hpb') ≫ pV.stalkMap v) ≫
        eqToHom (congrArg TV.presheaf.stalk hv_eq.symm) =
        eqToHom (congrArg PS.presheaf.stalk (hpb'.trans (congrArg pV.base hv_eq.symm))) ≫
          pV.stalkMap (qV.base v') := by
      rw [Category.assoc, h1, ← Category.assoc, eqToHom_trans]
    calc (eqToHom (congrArg PS.presheaf.stalk hpb) ≫ pV.stalkMap v) ≫
          (eqToHom (congrArg TV.presheaf.stalk hv_eq.symm) ≫ qV.stalkMap v')
        = ((eqToHom (congrArg PS.presheaf.stalk hpb') ≫ pV.stalkMap v) ≫
            eqToHom (congrArg TV.presheaf.stalk hv_eq.symm)) ≫ qV.stalkMap v' :=
          (Category.assoc _ _ _).symm
      _ = (eqToHom (congrArg PS.presheaf.stalk (hpb'.trans (congrArg pV.base hv_eq.symm))) ≫
            pV.stalkMap (qV.base v')) ≫ qV.stalkMap v' := by rw [h1']
      _ = eqToHom (congrArg PS.presheaf.stalk hs_v') ≫ (qV ≫ pV).stalkMap v' := by
          rw [Category.assoc, ← h2]; rfl
  let : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' hRBC.symm
  obtain ⟨φ, hφA, hφB, M, hM⟩ :=
    Stacks.AlgebraicGeometry.BaseChangeStalk.pullback_stalk_isLocalization pX pV p
  let : Algebra (A ⊗[R] B) D := φ.toAlgebra
  let : IsLocalization M D := hM
  have hφ_flat : RingHom.Flat φ :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat D M)
  have hrU_flat : RingHom.Flat (rU.stalkMap u).hom := Flat.stalkMap rU u
  have hcomp_flat : RingHom.Flat ((rU.stalkMap u).hom.comp φ) := hφ_flat.comp hrU_flat
  have hRE_eq : (algebraMap R E) =
      ((rU.stalkMap u).hom.comp ((pullback.fst pX pV).stalkMap p).hom).comp (algebraMap R A) := by
    have hc1 := Scheme.Hom.stalkMap_comp rU (pullback.snd pX pV) u
    have hc2 := Scheme.Hom.stalkMap_comp (pullback.fst pX pV) pX p
    have hc3 := Scheme.Hom.stalkMap_comp (pullback.snd pX pV) pV p
    have hc4 := Scheme.Hom.stalkMap_congr_hom (pullback.fst pX pV ≫ pX)
      (pullback.snd pX pV ≫ pV) pullback.condition p
    rw [Stacks.AlgebraicGeometry.stalkCongr_of_eq PS.presheaf hpb] at hc4
    apply CommRingCat.hom_ext_iff.mp
    show (eqToHom (congrArg PS.presheaf.stalk hpb) ≫ pV.stalkMap v) ≫
        (rU ≫ pullback.snd pX pV).stalkMap u =
      pX.stalkMap x ≫ (pullback.fst pX pV).stalkMap p ≫ rU.stalkMap u
    have hleft : (eqToHom (congrArg PS.presheaf.stalk hpb) ≫ pV.stalkMap v) ≫
        (pullback.snd pX pV).stalkMap p = (pullback.fst pX pV ≫ pX).stalkMap p := by
      have h3' : eqToHom (congrArg PS.presheaf.stalk hpb) ≫
            (pV.stalkMap v ≫ (pullback.snd pX pV).stalkMap p) =
          eqToHom (congrArg PS.presheaf.stalk hpb) ≫ (pullback.snd pX pV ≫ pV).stalkMap p :=
        congrArg (eqToHom (congrArg PS.presheaf.stalk hpb) ≫ ·) hc3.symm
      exact (Category.assoc _ _ _).trans (h3'.trans hc4.symm)
    have hstep1 : (eqToHom (congrArg PS.presheaf.stalk hpb) ≫ pV.stalkMap v) ≫
        (rU ≫ pullback.snd pX pV).stalkMap u =
        (pullback.fst pX pV ≫ pX).stalkMap p ≫ rU.stalkMap u := by
      have ha : (eqToHom (congrArg PS.presheaf.stalk hpb) ≫ pV.stalkMap v) ≫
          ((pullback.snd pX pV).stalkMap p ≫ rU.stalkMap u) =
          ((eqToHom (congrArg PS.presheaf.stalk hpb) ≫ pV.stalkMap v) ≫
            (pullback.snd pX pV).stalkMap p) ≫ rU.stalkMap u :=
        (Category.assoc _ _ _).symm
      exact (congrArg ((eqToHom (congrArg PS.presheaf.stalk hpb) ≫ pV.stalkMap v) ≫ ·) hc1).trans
        (ha.trans (congrArg (· ≫ rU.stalkMap u) hleft))
    have hstep2 : (pullback.fst pX pV ≫ pX).stalkMap p ≫ rU.stalkMap u =
        pX.stalkMap x ≫ (pullback.fst pX pV).stalkMap p ≫ rU.stalkMap u :=
      (congrArg (· ≫ rU.stalkMap u) hc2).trans (Category.assoc _ _ _)
    exact hstep1.trans hstep2
  let fA : A →ₐ[R] E :=
    AlgHom.mk' ((rU.stalkMap u).hom.comp ((pullback.fst pX pV).stalkMap p).hom) fun r a => by
      change ((rU.stalkMap u).hom (((pullback.fst pX pV).stalkMap p).hom (algebraMap R A r * a))) =
        algebraMap R E r * ((rU.stalkMap u).hom (((pullback.fst pX pV).stalkMap p).hom a))
      rw [map_mul, map_mul, hRE_eq]
      rfl
  have hlift_eq : (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom B B E) fA
      (fun _ _ => Commute.all _ _)).toRingHom =
      ((rU.stalkMap u).hom.comp φ).comp (Algebra.TensorProduct.comm R B A).toRingHom := by
    refine RingHom.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul b a =>
      have hcomm : φ ((Algebra.TensorProduct.comm R B A).toRingHom (b ⊗ₜ[R] a)) =
          φ (a ⊗ₜ[R] b) := rfl
      have h1 : φ (a ⊗ₜ[R] b) = φ (a ⊗ₜ[R] 1) * φ (1 ⊗ₜ[R] b) := by
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hL : φ (a ⊗ₜ[R] 1) = ((pullback.fst pX pV).stalkMap p).hom a :=
        DFunLike.congr_fun hφA a
      have hR : φ (1 ⊗ₜ[R] b) = ((pullback.snd pX pV).stalkMap p).hom b :=
        DFunLike.congr_fun hφB b
      have hphi_ab : φ (a ⊗ₜ[R] b) =
          ((pullback.fst pX pV).stalkMap p).hom a * ((pullback.snd pX pV).stalkMap p).hom b :=
        h1.trans (by rw [hL, hR])
      change (IsScalarTower.toAlgHom B B E) b * fA a =
        (rU.stalkMap u).hom (φ ((Algebra.TensorProduct.comm R B A).toRingHom (b ⊗ₜ[R] a)))
      rw [hcomm, hphi_ab, map_mul, mul_comm]
      congr 1
      change ((rU ≫ pullback.snd pX pV).stalkMap u).hom b =
        (rU.stalkMap u).hom (((pullback.snd pX pV).stalkMap p).hom b)
      rw [Scheme.Hom.stalkMap_comp]
      rfl
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
  have hflatLift : RingHom.Flat (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom B B E) fA
      (fun _ _ => Commute.all _ _)).toRingHom := by
    rw [hlift_eq]
    exact (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R B A).bijective).comp hcomp_flat
  have hRB_flat : RingHom.Flat (algebraMap R B) := by
    change RingHom.Flat ((pV.stalkMap v).hom.comp (eqToHom (congrArg PS.presheaf.stalk hpb)).hom)
    exact (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)).comp
      (Flat.stalkMap pV v)
  have hRC_flat : Module.Flat R C := by
    rw [← RingHom.flat_algebraMap_iff]
    change RingHom.Flat (((qV ≫ pV).stalkMap v').hom.comp
      (eqToHom (congrArg PS.presheaf.stalk hs_v')).hom)
    exact (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)).comp
      (Flat.stalkMap (qV ≫ pV) v')
  have hBEC : Stacks.RingTheory.TorIndependence.TorIndependent B E C :=
    torIndependent_of_flat_tensorProduct_lift fA hRB_flat hRC_flat hflatLift
  have hBCE : Stacks.RingTheory.TorIndependence.TorIndependent B C E :=
    Stacks.RingTheory.TorIndependence.TorIndependent.symm hBEC
  let R' := TV.presheaf.stalk (qV.base v')
  let eRHom : B ⟶ R' := eqToHom (congrArg TV.presheaf.stalk hv_eq.symm)
  let eR : B ≃+* R' := RingEquiv.ofBijective eRHom.hom (ConcreteCategory.bijective_of_isIso eRHom)
  let : Algebra R' C := (qV.stalkMap v').hom.toAlgebra
  let : Algebra R' E :=
    ((eqToHom (congrArg TV.presheaf.stalk hvu) ≫ (rU ≫ pullback.snd pX pV).stalkMap u).hom).toAlgebra
  have hres := (Stacks.AlgebraicGeometry.torIndependent_congr B C E R' C E
    eR (RingEquiv.refl C) (RingEquiv.refl E)
    (fun _ => rfl)
    (fun b => by
      have heq_id : eRHom ≫ eqToHom (congrArg TV.presheaf.stalk hvu) = 𝟙 B :=
        (eqToHom_trans _ _).trans (eqToHom_refl B rfl)
      have hcomp_hom : eRHom ≫ eqToHom (congrArg TV.presheaf.stalk hvu) ≫
          (rU ≫ pullback.snd pX pV).stalkMap u = (rU ≫ pullback.snd pX pV).stalkMap u :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) heq_id).trans (Category.id_comp _))
      exact (congrArg (fun f : B ⟶ E => f.hom b) hcomp_hom).symm)).mp hBCE
  exact (Stacks.RingTheory.TorIndependence.torIndependent_iff_isZero_tor R' C E).mp hres

/-- Localization step helper: if `R''` localizes `R'` at `r'` and `A'` localizes `A₀ ⊗[R₀] R'`
at a prime `pA` lying over `r'`, then the canonical map `A₀ ⊗[R₀] R'' → A'` is flat. -/
private theorem flat_of_tensor_localization_step
    {R₀ R' R'' A₀ A' : Type u}
    [CommRing R₀] [CommRing R'] [CommRing R''] [CommRing A₀] [CommRing A']
    [Algebra R₀ R'] [Algebra R' R''] [Algebra R₀ R''] [IsScalarTower R₀ R' R'']
    [Algebra R₀ A₀]
    (r' : PrimeSpectrum R') [IsLocalization r'.asIdeal.primeCompl R'']
    (pA : PrimeSpectrum (A₀ ⊗[R₀] R'))
    (hpA_r' : PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight.toRingHom : R' →+* (A₀ ⊗[R₀] R')) pA = r')
    [Algebra (A₀ ⊗[R₀] R') A'] [IsLocalization pA.asIdeal.primeCompl A']
    [Algebra R'' A'] [Algebra R₀ A'] [IsScalarTower R₀ R'' A']
    [Algebra R' A'] [IsScalarTower R' R'' A']
    (hloc_R : ∀ r : R', algebraMap R'' A' (algebraMap R' R'' r) =
      algebraMap (A₀ ⊗[R₀] R') A' ((1 : A₀) ⊗ₜ[R₀] r))
    (fA'_alg : A₀ →ₐ[R₀] A')
    (hfA'_eq : ∀ a₀ : A₀, fA'_alg a₀ = algebraMap (A₀ ⊗[R₀] R') A' (a₀ ⊗ₜ[R₀] (1 : R'))) :
    RingHom.Flat (Algebra.TensorProduct.lift fA'_alg (IsScalarTower.toAlgHom R₀ R'' A')
      (fun _ _ => Commute.all _ _)).toRingHom := by
  let T_A := A₀ ⊗[R₀] R'
  let φA : (A₀ ⊗[R₀] R'') →+* A' :=
    (Algebra.TensorProduct.lift fA'_alg (IsScalarTower.toAlgHom R₀ R'' A')
      (fun _ _ => Commute.all _ _)).toRingHom
  let ψA : T_A →+* (A₀ ⊗[R₀] R'') :=
    (Algebra.TensorProduct.map (AlgHom.id R₀ A₀) (IsScalarTower.toAlgHom R₀ R' R'')).toRingHom
  have hψA_comp : φA.comp ψA = algebraMap T_A A' := by
    refine RingHom.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a₀ r =>
      have h1 : ψA (a₀ ⊗ₜ[R₀] r) = a₀ ⊗ₜ[R₀] (algebraMap R' R'' r) := by
        change Algebra.TensorProduct.map (AlgHom.id R₀ A₀) (IsScalarTower.toAlgHom R₀ R' R'')
            (a₀ ⊗ₜ[R₀] r) = _
        rw [Algebra.TensorProduct.map_tmul]; rfl
      have h2 : φA (a₀ ⊗ₜ[R₀] (algebraMap R' R'' r)) =
          fA'_alg a₀ * algebraMap R'' A' (algebraMap R' R'' r) := by
        change Algebra.TensorProduct.lift fA'_alg (IsScalarTower.toAlgHom R₀ R'' A') _
            (a₀ ⊗ₜ[R₀] (algebraMap R' R'' r)) = _
        rw [Algebra.TensorProduct.lift_tmul]; rfl
      change φA (ψA (a₀ ⊗ₜ[R₀] r)) = algebraMap T_A A' (a₀ ⊗ₜ[R₀] r)
      rw [h1, h2, hfA'_eq a₀, hloc_R r, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
  let : Algebra T_A (A₀ ⊗[R₀] R'') := ψA.toAlgebra
  let : Algebra (A₀ ⊗[R₀] R'') A' := φA.toAlgebra
  let : IsScalarTower T_A (A₀ ⊗[R₀] R'') A' := IsScalarTower.of_algebraMap_eq' hψA_comp.symm
  let : Algebra A₀ T_A := Algebra.TensorProduct.leftAlgebra
  let : Algebra A₀ (A₀ ⊗[R₀] R'') := Algebra.TensorProduct.leftAlgebra
  have hloc_step : IsLocalization
      (r'.asIdeal.primeCompl.map (Algebra.TensorProduct.includeRight (R := R₀) (A := A₀)))
      (A₀ ⊗[R₀] R'') := by
    let : IsScalarTower A₀ T_A (A₀ ⊗[R₀] R'') := IsScalarTower.of_algebraMap_eq' (by
      refine RingHom.ext fun a₀ => ?_
      change a₀ ⊗ₜ[R₀] (1 : R'') = ψA (a₀ ⊗ₜ[R₀] (1 : R'))
      have : ψA (a₀ ⊗ₜ[R₀] (1 : R')) = a₀ ⊗ₜ[R₀] (algebraMap R' R'' 1) := by
        change Algebra.TensorProduct.map _ _ (a₀ ⊗ₜ[R₀] (1 : R')) = _
        rw [Algebra.TensorProduct.map_tmul]; rfl
      rw [this, map_one])
    exact IsLocalization.tensorProduct_tensorProduct_right R₀ A₀ r'.asIdeal.primeCompl R'' (by
      refine RingHom.ext fun r => ?_
      change ψA ((1 : A₀) ⊗ₜ[R₀] r) = (1 : A₀) ⊗ₜ[R₀] (algebraMap R' R'' r)
      change Algebra.TensorProduct.map _ _ ((1 : A₀) ⊗ₜ[R₀] r) = _
      rw [Algebra.TensorProduct.map_tmul]; rfl)
  have hle : r'.asIdeal.primeCompl.map (Algebra.TensorProduct.includeRight (R := R₀) (A := A₀)) ≤
      pA.asIdeal.primeCompl := by
    rintro _ ⟨r, hr, rfl⟩ hmem
    exact hr (by simpa [← hpA_r'] using hmem)
  have : IsLocalization (pA.asIdeal.primeCompl.map ψA) A' :=
    IsLocalization.isLocalization_of_submonoid_le (A₀ ⊗[R₀] R'') A' _ _ hle
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat A' (pA.asIdeal.primeCompl.map ψA))

/-- Base change of a faithfully flat algebra map `A → B` along `A → A ⊗[R] C` is faithfully flat. -/
private theorem faithfullyFlat_tensorProduct_map_left
    {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] :
    letI : Algebra (A ⊗[R] C) (B ⊗[R] C) :=
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R C)).toRingHom.toAlgebra
    Module.FaithfullyFlat (A ⊗[R] C) (B ⊗[R] C) := by
  let μ : (A ⊗[R] C) →+* (B ⊗[R] C) :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R C)).toRingHom
  let : Algebra (A ⊗[R] C) (B ⊗[R] C) := μ.toAlgebra
  let : Algebra A (A ⊗[R] C) := Algebra.TensorProduct.leftAlgebra
  let : Algebra (A ⊗[R] C) ((A ⊗[R] C) ⊗[A] B) := Algebra.TensorProduct.leftAlgebra
  have : Module.FaithfullyFlat (A ⊗[R] C) ((A ⊗[R] C) ⊗[A] B) := inferInstance
  let e0 : (B ⊗[R] C) ≃ₗ[A] ((A ⊗[R] C) ⊗[A] B) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A B C).symm.trans
      (TensorProduct.comm A B (A ⊗[R] C))
  have he0 : ∀ (b : B) (c' : C), e0 (b ⊗ₜ[R] c') = ((1 : A) ⊗ₜ[R] c') ⊗ₜ[A] b := fun b c' => by
    change TensorProduct.comm A B (A ⊗[R] C)
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A A B C).symm (b ⊗ₜ[R] c')) = _
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, TensorProduct.comm_tmul]
  let e : (B ⊗[R] C) ≃ₗ[A ⊗[R] C] ((A ⊗[R] C) ⊗[A] B) :=
    { e0.toAddEquiv with
      map_smul' := fun w z => by
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ hw₁ hw₂ =>
          change e0 ((w₁ + w₂) • z) = (w₁ + w₂) • e0 z
          rw [add_smul, map_add, add_smul]
          exact congrArg₂ (· + ·) hw₁ hw₂
        | tmul a c =>
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ hz₁ hz₂ =>
            change e0 ((a ⊗ₜ[R] c) • (z₁ + z₂)) = (a ⊗ₜ[R] c) • e0 (z₁ + z₂)
            rw [smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) hz₁ hz₂
          | tmul b c' =>
            change e0 (μ (a ⊗ₜ[R] c) * (b ⊗ₜ[R] c')) = (a ⊗ₜ[R] c) • e0 (b ⊗ₜ[R] c')
            have hμ : μ (a ⊗ₜ[R] c) = algebraMap A B a ⊗ₜ[R] c := by
              change Algebra.TensorProduct.map _ _ _ = _; rw [Algebra.TensorProduct.map_tmul]; rfl
            rw [hμ, Algebra.TensorProduct.tmul_mul_tmul, he0, he0]
            change ((1 : A) ⊗ₜ[R] (c * c')) ⊗ₜ[A] (algebraMap A B a * b) =
              ((a ⊗ₜ[R] c) * ((1 : A) ⊗ₜ[R] c')) ⊗ₜ[A] b
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Algebra.smul_def,
              ← TensorProduct.smul_tmul]
            congr 1
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] }
  exact Module.FaithfullyFlat.of_linearEquiv (A ⊗[R] C) ((A ⊗[R] C) ⊗[A] B) e

/-- Base change of a faithfully flat algebra map `C → D` along `C → A ⊗[R] C` is faithfully flat. -/
private theorem faithfullyFlat_tensorProduct_map_right
    {R A C D : Type u} [CommRing R] [CommRing A] [CommRing C] [CommRing D]
    [Algebra R A] [Algebra R C] [Algebra R D] [Algebra C D] [IsScalarTower R C D]
    [Module.FaithfullyFlat C D] :
    letI : Algebra (A ⊗[R] C) (A ⊗[R] D) :=
      (Algebra.TensorProduct.map (AlgHom.id R A) (IsScalarTower.toAlgHom R C D)).toRingHom.toAlgebra
    Module.FaithfullyFlat (A ⊗[R] C) (A ⊗[R] D) := by
  let μ : (A ⊗[R] C) →+* (A ⊗[R] D) :=
    (Algebra.TensorProduct.map (AlgHom.id R A) (IsScalarTower.toAlgHom R C D)).toRingHom
  let : Algebra (A ⊗[R] C) (A ⊗[R] D) := μ.toAlgebra
  let : Algebra C (A ⊗[R] C) := Algebra.TensorProduct.rightAlgebra
  let : Algebra (A ⊗[R] C) ((A ⊗[R] C) ⊗[C] D) := Algebra.TensorProduct.leftAlgebra
  have : Module.FaithfullyFlat (A ⊗[R] C) ((A ⊗[R] C) ⊗[C] D) := inferInstance
  let eC : (C ⊗[R] A) ≃ₗ[C] (A ⊗[R] C) :=
    { (TensorProduct.comm R C A).toAddEquiv with
      map_smul' := fun c z => by
        induction z using TensorProduct.inductionOn with
        | add x y hx hy =>
          change (TensorProduct.comm R C A) (c • (x + y)) = c • (TensorProduct.comm R C A) (x + y)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) hx hy
        | tmul c' a =>
          change a ⊗ₜ[R] (c * c') = c • (a ⊗ₜ[R] c')
          change a ⊗ₜ[R] (c * c') = ((1 : A) ⊗ₜ[R] c) * (a ⊗ₜ[R] c')
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul] }
  let e0 : (A ⊗[R] D) ≃+ ((A ⊗[R] C) ⊗[C] D) :=
    (TensorProduct.comm R A D).toAddEquiv.trans
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R C C D A).symm.toAddEquiv.trans
        ((TensorProduct.comm C D (C ⊗[R] A)).toAddEquiv.trans
          (TensorProduct.congr eC (LinearEquiv.refl C D)).toAddEquiv))
  have he0 : ∀ (a : A) (d : D), e0 (a ⊗ₜ[R] d) = (a ⊗ₜ[R] (1 : C)) ⊗ₜ[C] d := fun a d => by
    change TensorProduct.congr eC (LinearEquiv.refl C D)
      (TensorProduct.comm C D (C ⊗[R] A)
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange R C C D A).symm
          (TensorProduct.comm R A D (a ⊗ₜ[R] d)))) = _
    rw [TensorProduct.comm_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      TensorProduct.comm_tmul, TensorProduct.congr_tmul]
    rfl
  let e : (A ⊗[R] D) ≃ₗ[A ⊗[R] C] ((A ⊗[R] C) ⊗[C] D) :=
    { e0 with
      map_smul' := fun w z => by
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ hw₁ hw₂ =>
          change e0 ((w₁ + w₂) • z) = (w₁ + w₂) • e0 z
          rw [add_smul, map_add, add_smul]
          exact congrArg₂ (· + ·) hw₁ hw₂
        | tmul a c =>
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ hz₁ hz₂ =>
            change e0 ((a ⊗ₜ[R] c) • (z₁ + z₂)) = (a ⊗ₜ[R] c) • e0 (z₁ + z₂)
            rw [smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) hz₁ hz₂
          | tmul a' d =>
            change e0 (μ (a ⊗ₜ[R] c) * (a' ⊗ₜ[R] d)) = (a ⊗ₜ[R] c) • e0 (a' ⊗ₜ[R] d)
            have hμ : μ (a ⊗ₜ[R] c) = a ⊗ₜ[R] algebraMap C D c := by
              change Algebra.TensorProduct.map _ _ _ = _; rw [Algebra.TensorProduct.map_tmul]; rfl
            rw [hμ, Algebra.TensorProduct.tmul_mul_tmul, he0, he0]
            change ((a * a') ⊗ₜ[R] (1 : C)) ⊗ₜ[C] (algebraMap C D c * d) =
              ((a ⊗ₜ[R] c) * (a' ⊗ₜ[R] (1 : C))) ⊗ₜ[C] d
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Algebra.smul_def,
              ← TensorProduct.smul_tmul]
            congr 1
            change ((1 : A) ⊗ₜ[R] c) * ((a * a') ⊗ₜ[R] (1 : C)) = (a * a') ⊗ₜ[R] c
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] }
  exact Module.FaithfullyFlat.of_linearEquiv (A ⊗[R] C) ((A ⊗[R] C) ⊗[C] D) e

/-- Pure algebra prime-lifting + Tor descent step for `scheme_torIndependent_of_flat_surjective_cover`. -/
private theorem torIndependent_descent_prime_lift
    {R₀ R' R'' A₀ C₀ A' C' A'' C'' : Type u}
    [CommRing R₀] [CommRing R'] [CommRing R''] [CommRing A₀] [CommRing C₀]
    [CommRing A'] [CommRing C'] [CommRing A''] [CommRing C'']
    [Algebra R₀ A₀] [Algebra R₀ C₀]
    [Algebra R₀ R'] [Algebra R' R''] [Algebra R₀ R''] [IsScalarTower R₀ R' R'']
    (s : PrimeSpectrum (A₀ ⊗[R₀] C₀))
    (q' : PrimeSpectrum (letI : Algebra R' (A₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
      letI : Algebra R' (C₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
      (A₀ ⊗[R₀] R') ⊗[R'] (C₀ ⊗[R₀] R')))
    (hq'_comap : letI : Algebra R' (A₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
      letI : Algebra R' (C₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
      letI : IsScalarTower R₀ R' (A₀ ⊗[R₀] R') := IsScalarTower.of_algebraMap_eq fun r => by
        change (algebraMap R₀ A₀ r) ⊗ₜ[R₀] (1 : R') = (1 : A₀) ⊗ₜ[R₀] (algebraMap R₀ R' r)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      letI : IsScalarTower R₀ R' (C₀ ⊗[R₀] R') := IsScalarTower.of_algebraMap_eq fun r => by
        change (algebraMap R₀ C₀ r) ⊗ₜ[R₀] (1 : R') = (1 : C₀) ⊗ₜ[R₀] (algebraMap R₀ R' r)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      let T_all := (A₀ ⊗[R₀] R') ⊗[R'] (C₀ ⊗[R₀] R')
      let fwd₁ : (A₀ ⊗[R₀] C₀) →ₐ[R₀] T_all :=
        Algebra.TensorProduct.lift
          ((Algebra.TensorProduct.includeLeft : (A₀ ⊗[R₀] R') →ₐ[R'] T_all).restrictScalars R₀ |>.comp
            Algebra.TensorProduct.includeLeft)
          ((Algebra.TensorProduct.includeRight : (C₀ ⊗[R₀] R') →ₐ[R'] T_all).restrictScalars R₀ |>.comp
            Algebra.TensorProduct.includeLeft)
          (fun _ _ => Commute.all _ _)
      PrimeSpectrum.comap fwd₁.toRingHom q' = s)
    (r' : PrimeSpectrum R')
    (pA : PrimeSpectrum (A₀ ⊗[R₀] R'))
    (pC : PrimeSpectrum (C₀ ⊗[R₀] R'))
    (hpA_def : letI : Algebra R' (A₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
      letI : Algebra R' (C₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
      pA = PrimeSpectrum.comap Algebra.TensorProduct.includeLeftRingHom q')
    (hpC_def : letI : Algebra R' (A₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
      letI : Algebra R' (C₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
      pC = PrimeSpectrum.comap Algebra.TensorProduct.includeRight.toRingHom q')
    [IsLocalization r'.asIdeal.primeCompl R'']
    [Algebra (A₀ ⊗[R₀] R') A'] [IsLocalization pA.asIdeal.primeCompl A']
    [Algebra (C₀ ⊗[R₀] R') C'] [IsLocalization pC.asIdeal.primeCompl C']
    [Algebra R'' A'] [Algebra R'' C']
    [Algebra R' A'] [Algebra R' C']
    [IsScalarTower R' R'' A'] [IsScalarTower R' R'' C']
    (hRA'_tower : letI : Algebra R' (A₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
      IsScalarTower R' (A₀ ⊗[R₀] R') A')
    (hRC'_tower : letI : Algebra R' (C₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
      IsScalarTower R' (C₀ ⊗[R₀] R') C')
    [Algebra A' A''] [Algebra C' C'']
    [Algebra R'' A''] [Algebra R'' C'']
    [IsScalarTower R'' A' A''] [IsScalarTower R'' C' C'']
    [Algebra R₀ A''] [Algebra R₀ C'']
    [IsScalarTower R₀ R'' A''] [IsScalarTower R₀ R'' C'']
    [Module.FaithfullyFlat A' A''] [Module.FaithfullyFlat C' C'']
    (fA : A₀ →ₐ[R₀] A'') (fC : C₀ →ₐ[R₀] C'')
    (hfA_def : ∀ a₀ : A₀, fA a₀ = algebraMap A' A'' (algebraMap (A₀ ⊗[R₀] R') A' (a₀ ⊗ₜ[R₀] (1 : R'))))
    (hfC_def : ∀ c₀ : C₀, fC c₀ = algebraMap C' C'' (algebraMap (C₀ ⊗[R₀] R') C' (c₀ ⊗ₜ[R₀] (1 : R'))))
    (hR''_flat : RingHom.Flat (algebraMap R₀ R''))
    (hA''_flat : RingHom.Flat (Algebra.TensorProduct.lift fA
      (IsScalarTower.toAlgHom R₀ R'' A'') (fun _ _ => Commute.all _ _)).toRingHom)
    (hC''_flat : RingHom.Flat (Algebra.TensorProduct.lift fC
      (IsScalarTower.toAlgHom R₀ R'' C'') (fun _ _ => Commute.all _ _)).toRingHom)
    (hTor'' : Stacks.RingTheory.TorIndependence.TorIndependent R'' A'' C'')
    (i : ℕ) (hi : 0 < i) :
    letI := Stacks.TorChangeOfRings.moduleStructure Stacks.TorChangeOfRings.canonicalSystem_nonempty
      R₀ A₀ C₀ i
    Subsingleton (LocalizedModule s.asIdeal.primeCompl
      (Stacks.TorChangeOfRings.torObj R₀ i A₀ C₀)) := by
  let T_A := A₀ ⊗[R₀] R'
  let T_C := C₀ ⊗[R₀] R'
  let : Algebra R' T_A := Algebra.TensorProduct.rightAlgebra
  let : Algebra R' T_C := Algebra.TensorProduct.rightAlgebra
  let : IsScalarTower R₀ R' T_A := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R₀ A₀ r) ⊗ₜ[R₀] (1 : R') = (1 : A₀) ⊗ₜ[R₀] (algebraMap R₀ R' r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let : IsScalarTower R₀ R' T_C := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R₀ C₀ r) ⊗ₜ[R₀] (1 : R') = (1 : C₀) ⊗ₜ[R₀] (algebraMap R₀ R' r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let : IsScalarTower R' T_A A' := hRA'_tower
  let : IsScalarTower R' T_C C' := hRC'_tower
  let T_all := T_A ⊗[R'] T_C
  let fwd₁ : (A₀ ⊗[R₀] C₀) →ₐ[R₀] T_all :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft : T_A →ₐ[R'] T_all).restrictScalars R₀ |>.comp
        Algebra.TensorProduct.includeLeft)
      ((Algebra.TensorProduct.includeRight : T_C →ₐ[R'] T_all).restrictScalars R₀ |>.comp
        Algebra.TensorProduct.includeLeft)
      (fun _ _ => Commute.all _ _)
  let μ₁ : T_all →+* (A' ⊗[R'] T_C) :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R' T_A A') (AlgHom.id R' T_C)).toRingHom
  let : Algebra T_all (A' ⊗[R'] T_C) := μ₁.toAlgebra
  have : IsScalarTower T_A T_all (A' ⊗[R'] T_C) := ⟨fun a x y => by
    change μ₁ (a • x) * y = a • (μ₁ x * y)
    have ha : μ₁ (a • x) = ((algebraMap T_A A' a) ⊗ₜ[R'] (1 : T_C)) * μ₁ x := by
      have hx : a • x = (a ⊗ₜ[R'] (1 : T_C)) * x := Algebra.smul_def a x
      rw [hx, map_mul]
      congr 1
    rw [ha, mul_assoc]
    generalize μ₁ x * y = z
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      change ((algebraMap T_A A' a) ⊗ₜ[R'] (1 : T_C)) * (b ⊗ₜ[R'] c) = (a • b) ⊗ₜ[R'] c
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def]
    | add u v hu hv =>
      rw [mul_add, smul_add, hu, hv]⟩
  have : IsLocalization (pA.asIdeal.primeCompl.map Algebra.TensorProduct.includeLeftRingHom) (A' ⊗[R'] T_C) :=
    IsLocalization.tensorProduct_tensorProduct R' T_C pA.asIdeal.primeCompl A' (by
      refine RingHom.ext fun x => ?_
      change μ₁ ((1 : T_A) ⊗ₜ[R'] x) = (1 : A') ⊗ₜ[R'] x
      change Algebra.TensorProduct.map _ _ ((1 : T_A) ⊗ₜ[R'] x) = _
      rw [Algebra.TensorProduct.map_tmul]; simp)
  have hdisj₁ : Disjoint ((pA.asIdeal.primeCompl.map Algebra.TensorProduct.includeLeftRingHom :
      Submonoid T_all) : Set T_all) (q'.asIdeal : Set T_all) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hmem
    exact hx (by rw [hpA_def]; exact hmem)
  let q₁ : PrimeSpectrum (A' ⊗[R'] T_C) :=
    ⟨Ideal.map μ₁ q'.asIdeal,
      IsLocalization.isPrime_of_isPrime_disjoint (pA.asIdeal.primeCompl.map Algebra.TensorProduct.includeLeftRingHom)
        (A' ⊗[R'] T_C) q'.asIdeal q'.isPrime hdisj₁⟩
  have hq₁_comap : PrimeSpectrum.comap μ₁ q₁ = q' :=
    PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint
      (pA.asIdeal.primeCompl.map Algebra.TensorProduct.includeLeftRingHom) (A' ⊗[R'] T_C) q'.isPrime hdisj₁)
  let μ₂ : (A' ⊗[R'] T_C) →+* (A' ⊗[R'] C') :=
    (Algebra.TensorProduct.map (AlgHom.id R' A') (IsScalarTower.toAlgHom R' T_C C')).toRingHom
  let : Algebra (A' ⊗[R'] T_C) (A' ⊗[R'] C') := μ₂.toAlgebra
  have : IsScalarTower A' (A' ⊗[R'] T_C) (A' ⊗[R'] C') := ⟨fun a x y => by
    change μ₂ (a • x) * y = a • (μ₂ x * y)
    have ha : μ₂ (a • x) = (a ⊗ₜ[R'] (1 : C')) * μ₂ x := by
      have hx : a • x = (a ⊗ₜ[R'] (1 : T_C)) * x := Algebra.smul_def a x
      rw [hx, map_mul]
      congr 1
      change Algebra.TensorProduct.map _ _ (a ⊗ₜ[R'] (1 : T_C)) = _
      rw [Algebra.TensorProduct.map_tmul]
      simp
    rw [ha, mul_assoc]
    generalize μ₂ x * y = z
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      change (a ⊗ₜ[R'] (1 : C')) * (b ⊗ₜ[R'] c) = (a • b) ⊗ₜ[R'] c
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul]
    | add u v hu hv =>
      rw [mul_add, smul_add, hu, hv]⟩
  have : IsLocalization (pC.asIdeal.primeCompl.map Algebra.TensorProduct.includeRight.toRingHom) (A' ⊗[R'] C') :=
    IsLocalization.tensorProduct_tensorProduct_right R' A' pC.asIdeal.primeCompl C' (by
      refine RingHom.ext fun x => ?_
      change μ₂ ((1 : A') ⊗ₜ[R'] x) = (1 : A') ⊗ₜ[R'] (algebraMap T_C C' x)
      change Algebra.TensorProduct.map _ _ ((1 : A') ⊗ₜ[R'] x) = _
      rw [Algebra.TensorProduct.map_tmul]; rfl)
  have hdisj₂ : Disjoint ((pC.asIdeal.primeCompl.map Algebra.TensorProduct.includeRight.toRingHom :
      Submonoid (A' ⊗[R'] T_C)) : Set (A' ⊗[R'] T_C)) (q₁.asIdeal : Set (A' ⊗[R'] T_C)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hmem
    have hmem' : (1 : T_A) ⊗ₜ[R'] y ∈ q'.asIdeal := by
      have : μ₁ ((1 : T_A) ⊗ₜ[R'] y) = (1 : A') ⊗ₜ[R'] y := by
        change Algebra.TensorProduct.map _ _ ((1 : T_A) ⊗ₜ[R'] y) = _
        rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
      have h1 : (1 : T_A) ⊗ₜ[R'] y ∈ (PrimeSpectrum.comap μ₁ q₁).asIdeal := by
        change μ₁ ((1 : T_A) ⊗ₜ[R'] y) ∈ q₁.asIdeal; rw [this]; exact hmem
      rwa [hq₁_comap] at h1
    exact hy (by rw [hpC_def]; exact hmem')
  let q₂ : PrimeSpectrum (A' ⊗[R'] C') :=
    ⟨Ideal.map μ₂ q₁.asIdeal,
      IsLocalization.isPrime_of_isPrime_disjoint
        (pC.asIdeal.primeCompl.map Algebra.TensorProduct.includeRight.toRingHom)
        (A' ⊗[R'] C') q₁.asIdeal q₁.isPrime hdisj₂⟩
  have hq₂_comap : PrimeSpectrum.comap μ₂ q₂ = q₁ :=
    PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint
      (pC.asIdeal.primeCompl.map Algebra.TensorProduct.includeRight.toRingHom) (A' ⊗[R'] C') q₁.isPrime hdisj₂)
  let toBase : (A' ⊗[R'] C') →ₐ[R'] (A' ⊗[R''] C') :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft : A' →ₐ[R''] (A' ⊗[R''] C')).restrictScalars R')
      ((Algebra.TensorProduct.includeRight : C' →ₐ[R''] (A' ⊗[R''] C')).restrictScalars R')
      (fun _ _ => Commute.all _ _)
  have htoBase_bij : Function.Bijective toBase := by
    constructor
    · let : Algebra R'' (A' ⊗[R'] C') :=
        ((Algebra.TensorProduct.includeLeftRingHom : A' →+* (A' ⊗[R'] C')).comp
          (algebraMap R'' A')).toAlgebra
      let bil : A' →ₗ[R''] C' →ₗ[R''] (A' ⊗[R'] C') :=
        { toFun := fun a' =>
            { toFun := fun c' => a' ⊗ₜ[R'] c'
              map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
              map_smul' := fun r'' c' => by
                obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj r'.asIdeal.primeCompl r''
                have hu : IsUnit (algebraMap R' A' s.1) := by
                  rw [IsScalarTower.algebraMap_apply R' R'' A']
                  exact (IsLocalization.map_units R'' s).map (algebraMap R'' A')
                have hmul : (algebraMap R' A' s.1) • (a' ⊗ₜ[R'] (r'' • c')) =
                    (algebraMap R' A' s.1) • ((algebraMap R'' A' r'' * a') ⊗ₜ[R'] c') := by
                  have hL : (algebraMap R' A' s.1) • (a' ⊗ₜ[R'] (r'' • c')) =
                      a' ⊗ₜ[R'] ((algebraMap R' R'' s.1 * r'') • c') := by
                    change (algebraMap R' A' s.1 * a') ⊗ₜ[R'] (r'' • c') = _
                    rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def,
                      IsScalarTower.algebraMap_apply R' R'' C', ← Algebra.smul_def, smul_smul]
                  have hR : (algebraMap R' A' s.1) • ((algebraMap R'' A' r'' * a') ⊗ₜ[R'] c') =
                      a' ⊗ₜ[R'] ((algebraMap R' R'' s.1 * r'') • c') := by
                    change (algebraMap R' A' s.1 * (algebraMap R'' A' r'' * a')) ⊗ₜ[R'] c' = _
                    rw [← mul_assoc, IsScalarTower.algebraMap_apply R' R'' A', ← map_mul,
                      mul_comm (algebraMap R' R'' s.1) r'', hs, ← IsScalarTower.algebraMap_apply R' R'' A',
                      ← Algebra.smul_def, TensorProduct.smul_tmul, algebraMap_smul]
                  exact hL.trans hR.symm
                obtain ⟨u, hu'⟩ := hu
                have hinv := congrArg (fun z : A' ⊗[R'] C' => u.inv • z) hmul
                rw [← hu', ← mul_smul, ← mul_smul, u.inv_val, one_smul, one_smul] at hinv
                refine hinv.trans ?_
                rw [RingHom.id_apply, TensorProduct.smul_tmul', Algebra.smul_def] }
          map_add' := fun _ _ => by ext; simp [TensorProduct.add_tmul]
          map_smul' := fun r'' a' => by
            ext c'
            change (r'' • a') ⊗ₜ[R'] c' = r'' • (a' ⊗ₜ[R'] c')
            rw [TensorProduct.smul_tmul'] }
      let invMap : (A' ⊗[R''] C') →ₗ[R''] (A' ⊗[R'] C') := TensorProduct.lift bil
      have hleft : ∀ z : A' ⊗[R'] C', invMap (toBase z) = z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | tmul a' c' =>
          have htb : toBase (a' ⊗ₜ[R'] c') = a' ⊗ₜ[R''] c' := by
            simp [toBase, Algebra.TensorProduct.lift_tmul]
          rw [htb]
          exact TensorProduct.lift.tmul a' c'
      exact Function.LeftInverse.injective hleft
    · intro z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        obtain ⟨x', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hy; exact ⟨x' + y', map_add _ _ _⟩
      | tmul a' c' => exact ⟨a' ⊗ₜ[R'] c', by simp [toBase, Algebra.TensorProduct.lift_tmul]⟩
  let eBase : (A' ⊗[R'] C') ≃+* (A' ⊗[R''] C') :=
    RingEquiv.ofBijective toBase.toRingHom htoBase_bij
  let q₃ : PrimeSpectrum (A' ⊗[R''] C') := PrimeSpectrum.comap eBase.symm.toRingHom q₂
  let μ₃ : (A' ⊗[R''] C') →+* (A'' ⊗[R''] C') :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R'' A' A'') (AlgHom.id R'' C')).toRingHom
  let μ₄ : (A'' ⊗[R''] C') →+* (A'' ⊗[R''] C'') :=
    (Algebra.TensorProduct.map (AlgHom.id R'' A'') (IsScalarTower.toAlgHom R'' C' C'')).toRingHom
  let : Algebra (A' ⊗[R''] C') (A'' ⊗[R''] C') := μ₃.toAlgebra
  have hff₃ : Module.FaithfullyFlat (A' ⊗[R''] C') (A'' ⊗[R''] C') :=
    faithfullyFlat_tensorProduct_map_left (R := R'') (A := A') (B := A'') (C := C')
  let : Algebra (A'' ⊗[R''] C') (A'' ⊗[R''] C'') := μ₄.toAlgebra
  have hff₄ : Module.FaithfullyFlat (A'' ⊗[R''] C') (A'' ⊗[R''] C'') :=
    faithfullyFlat_tensorProduct_map_right (R := R'') (A := A'') (C := C') (D := C'')
  obtain ⟨q₄, hq₄⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A' ⊗[R''] C')
    (B := A'' ⊗[R''] C') q₃
  obtain ⟨p, hp⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A'' ⊗[R''] C')
    (B := A'' ⊗[R''] C'') q₄
  have hcomp_all : Stacks.TorChangeOfRings.tensorProductMap R₀ R'' A₀ C₀ A'' C'' fA fC =
      (μ₄.comp μ₃).comp (eBase.toRingHom.comp (μ₂.comp (μ₁.comp fwd₁.toRingHom))) := by
    refine RingHom.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a₀ c₀ =>
      have hfwd1 : fwd₁ (a₀ ⊗ₜ[R₀] c₀) = (a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] (1 : R')) := by
        change Algebra.TensorProduct.lift _ _ _ (a₀ ⊗ₜ[R₀] c₀) = _
        rw [Algebra.TensorProduct.lift_tmul]
        change ((a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R'] (1 : T_C)) * ((1 : T_A) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] (1 : R'))) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have h1 : μ₁ ((a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] (1 : R'))) =
          algebraMap T_A A' (a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] (1 : R')) := by
        change Algebra.TensorProduct.map _ _ _ = _; rw [Algebra.TensorProduct.map_tmul]; rfl
      have h2 : μ₂ (algebraMap T_A A' (a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] (1 : R'))) =
          algebraMap T_A A' (a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R'] algebraMap T_C C' (c₀ ⊗ₜ[R₀] (1 : R')) := by
        change Algebra.TensorProduct.map _ _ _ = _; rw [Algebra.TensorProduct.map_tmul]; rfl
      have hb : eBase.toRingHom (algebraMap T_A A' (a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R']
          algebraMap T_C C' (c₀ ⊗ₜ[R₀] (1 : R'))) =
          algebraMap T_A A' (a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R''] algebraMap T_C C' (c₀ ⊗ₜ[R₀] (1 : R')) := by
        change toBase _ = _; simp [toBase, Algebra.TensorProduct.lift_tmul]
      have h3 : μ₃ (algebraMap T_A A' (a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R'']
          algebraMap T_C C' (c₀ ⊗ₜ[R₀] (1 : R'))) =
          fA a₀ ⊗ₜ[R''] algebraMap T_C C' (c₀ ⊗ₜ[R₀] (1 : R')) := by
        change Algebra.TensorProduct.map _ _ _ = _
        rw [Algebra.TensorProduct.map_tmul, hfA_def a₀]; rfl
      have h4 : μ₄ (fA a₀ ⊗ₜ[R''] algebraMap T_C C' (c₀ ⊗ₜ[R₀] (1 : R'))) = fA a₀ ⊗ₜ[R''] fC c₀ := by
        change Algebra.TensorProduct.map _ _ _ = _
        rw [Algebra.TensorProduct.map_tmul, hfC_def c₀]; rfl
      have hL : Stacks.TorChangeOfRings.tensorProductMap R₀ R'' A₀ C₀ A'' C'' fA fC (a₀ ⊗ₜ[R₀] c₀) =
          fA a₀ ⊗ₜ[R''] fC c₀ := by
        change Algebra.TensorProduct.lift _ _ _ (a₀ ⊗ₜ[R₀] c₀) = _
        rw [Algebra.TensorProduct.lift_tmul]
        change (fA a₀ ⊗ₜ[R''] (1 : C'')) * ((1 : A'') ⊗ₜ[R''] fC c₀) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hL]
      change fA a₀ ⊗ₜ[R''] fC c₀ = μ₄ (μ₃ (eBase.toRingHom (μ₂ (μ₁ (fwd₁ (a₀ ⊗ₜ[R₀] c₀))))))
      rw [hfwd1, h1, h2, hb, h3, h4]
  have hsp : s.asIdeal =
      p.asIdeal.comap (Stacks.TorChangeOfRings.tensorProductMap R₀ R'' A₀ C₀ A'' C'' fA fC) := by
    have hpt : PrimeSpectrum.comap
        (Stacks.TorChangeOfRings.tensorProductMap R₀ R'' A₀ C₀ A'' C'' fA fC) p = s := by
      rw [hcomp_all]
      simp only [PrimeSpectrum.comap_comp_apply]
      have h1 : PrimeSpectrum.comap μ₄ p = q₄ := hp
      have h2 : PrimeSpectrum.comap μ₃ q₄ = q₃ := hq₄
      have h3 : PrimeSpectrum.comap eBase.toRingHom q₃ = q₂ := by
        change PrimeSpectrum.comap eBase.toRingHom (PrimeSpectrum.comap eBase.symm.toRingHom q₂) = q₂
        rw [← PrimeSpectrum.comap_comp_apply]
        have : eBase.symm.toRingHom.comp eBase.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eBase.symm_apply_apply x
        rw [this]; rfl
      rw [h1, h2, h3, hq₂_comap, hq₁_comap, hq'_comap]
    exact congrArg PrimeSpectrum.asIdeal hpt.symm
  exact Stacks.RingTheory.TorIndependence.subsingleton_localizedModule_torObj_of_flat_lifts
    R₀ A₀ C₀ R'' A'' C'' fA fC hR''_flat hA''_flat hC''_flat hTor''
    s.asIdeal p.asIdeal hsp i hi

/-- Pure algebra prime-lifting for faithfully flat base change of a tensor product. -/
private theorem exists_prime_lift_tensorProduct
    {R₀ R' A₀ C₀ : Type u} [CommRing R₀] [CommRing R'] [CommRing A₀] [CommRing C₀]
    [Algebra R₀ A₀] [Algebra R₀ C₀] [Algebra R₀ R'] [Module.FaithfullyFlat R₀ R']
    (s : PrimeSpectrum (A₀ ⊗[R₀] C₀)) :
    letI : Algebra R' (A₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
    letI : Algebra R' (C₀ ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
    letI : IsScalarTower R₀ R' (A₀ ⊗[R₀] R') := IsScalarTower.of_algebraMap_eq fun r => by
      change (algebraMap R₀ A₀ r) ⊗ₜ[R₀] (1 : R') = (1 : A₀) ⊗ₜ[R₀] (algebraMap R₀ R' r)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    letI : IsScalarTower R₀ R' (C₀ ⊗[R₀] R') := IsScalarTower.of_algebraMap_eq fun r => by
      change (algebraMap R₀ C₀ r) ⊗ₜ[R₀] (1 : R') = (1 : C₀) ⊗ₜ[R₀] (algebraMap R₀ R' r)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    let T_all := (A₀ ⊗[R₀] R') ⊗[R'] (C₀ ⊗[R₀] R')
    let fwd₁ : (A₀ ⊗[R₀] C₀) →ₐ[R₀] T_all :=
      Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeLeft : (A₀ ⊗[R₀] R') →ₐ[R'] T_all).restrictScalars R₀ |>.comp
          Algebra.TensorProduct.includeLeft)
        ((Algebra.TensorProduct.includeRight : (C₀ ⊗[R₀] R') →ₐ[R'] T_all).restrictScalars R₀ |>.comp
          Algebra.TensorProduct.includeLeft)
        (fun _ _ => Commute.all _ _)
    ∃ q' : PrimeSpectrum T_all, PrimeSpectrum.comap fwd₁.toRingHom q' = s := by
  let T_A := A₀ ⊗[R₀] R'
  let T_C := C₀ ⊗[R₀] R'
  let : Algebra R' T_A := Algebra.TensorProduct.rightAlgebra
  let : Algebra R' T_C := Algebra.TensorProduct.rightAlgebra
  let : IsScalarTower R₀ R' T_A := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R₀ A₀ r) ⊗ₜ[R₀] (1 : R') = (1 : A₀) ⊗ₜ[R₀] (algebraMap R₀ R' r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let : IsScalarTower R₀ R' T_C := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R₀ C₀ r) ⊗ₜ[R₀] (1 : R') = (1 : C₀) ⊗ₜ[R₀] (algebraMap R₀ R' r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let T_AC := A₀ ⊗[R₀] C₀
  let T_all := T_A ⊗[R'] T_C
  let fwd₁ : T_AC →ₐ[R₀] T_all :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft : T_A →ₐ[R'] T_all).restrictScalars R₀ |>.comp
        Algebra.TensorProduct.includeLeft)
      ((Algebra.TensorProduct.includeRight : T_C →ₐ[R'] T_all).restrictScalars R₀ |>.comp
        Algebra.TensorProduct.includeLeft)
      (fun _ _ => Commute.all _ _)
  let fwd : (T_AC ⊗[R₀] R') →ₐ[R₀] T_all :=
    Algebra.TensorProduct.lift fwd₁ (IsScalarTower.toAlgHom R₀ R' T_all)
      (fun _ _ => Commute.all _ _)
  let : Algebra R' (T_AC ⊗[R₀] R') := Algebra.TensorProduct.rightAlgebra
  let : IsScalarTower R₀ R' (T_AC ⊗[R₀] R') := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R₀ T_AC r) ⊗ₜ[R₀] (1 : R') = (1 : T_AC) ⊗ₜ[R₀] (algebraMap R₀ R' r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let bwdA : T_A →ₐ[R'] (T_AC ⊗[R₀] R') :=
    { (Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeLeft : T_AC →ₐ[R₀] (T_AC ⊗[R₀] R')).comp
          Algebra.TensorProduct.includeLeft)
        Algebra.TensorProduct.includeRight
        (fun _ _ => Commute.all _ _)).toRingHom with
      commutes' := fun r => by
        change Algebra.TensorProduct.lift _ _ _ (1 ⊗ₜ[R₀] r) = 1 ⊗ₜ[R₀] r
        simp }
  let bwdC : T_C →ₐ[R'] (T_AC ⊗[R₀] R') :=
    { (Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeLeft : T_AC →ₐ[R₀] (T_AC ⊗[R₀] R')).comp
          Algebra.TensorProduct.includeRight)
        Algebra.TensorProduct.includeRight
        (fun _ _ => Commute.all _ _)).toRingHom with
      commutes' := fun r => by
        change Algebra.TensorProduct.lift _ _ _ (1 ⊗ₜ[R₀] r) = 1 ⊗ₜ[R₀] r
        simp }
  let bwd : T_all →ₐ[R₀] (T_AC ⊗[R₀] R') :=
    (Algebra.TensorProduct.lift bwdA bwdC (fun _ _ => Commute.all _ _)).restrictScalars R₀
  have hfwd_tmul : ∀ (a₀ : A₀) (c₀ : C₀) (r : R'),
      fwd ((a₀ ⊗ₜ[R₀] c₀) ⊗ₜ[R₀] r) =
        ((a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] (1 : R'))) *
          ((1 : T_A) ⊗ₜ[R'] ((1 : C₀) ⊗ₜ[R₀] r)) := fun a₀ c₀ r => by
    change Algebra.TensorProduct.lift fwd₁ (IsScalarTower.toAlgHom R₀ R' T_all) _
        ((a₀ ⊗ₜ[R₀] c₀) ⊗ₜ[R₀] r) = _
    rw [Algebra.TensorProduct.lift_tmul]
    congr 1
    · change Algebra.TensorProduct.lift _ _ _ (a₀ ⊗ₜ[R₀] c₀) = _
      rw [Algebra.TensorProduct.lift_tmul]
      change ((a₀ ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R'] (1 : T_C)) * ((1 : T_A) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] (1 : R'))) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    · change algebraMap R' T_all r = _
      change ((1 : A₀) ⊗ₜ[R₀] r) ⊗ₜ[R'] (1 : T_C) = (1 : T_A) ⊗ₜ[R'] ((1 : C₀) ⊗ₜ[R₀] r)
      have hrA : ((1 : A₀) ⊗ₜ[R₀] r : T_A) = r • (1 : T_A) := by
        rw [Algebra.smul_def, mul_one]; rfl
      have hrC : ((1 : C₀) ⊗ₜ[R₀] r : T_C) = r • (1 : T_C) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [hrA, hrC, TensorProduct.smul_tmul]
  have hbwd_tmul : ∀ (a₀ : A₀) (r₁ : R') (c₀ : C₀) (r₂ : R'),
      bwd ((a₀ ⊗ₜ[R₀] r₁) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] r₂)) = (a₀ ⊗ₜ[R₀] c₀) ⊗ₜ[R₀] (r₁ * r₂) := by
    intro a₀ r₁ c₀ r₂
    have hlift : bwd ((a₀ ⊗ₜ[R₀] r₁) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] r₂)) =
        bwdA (a₀ ⊗ₜ[R₀] r₁) * bwdC (c₀ ⊗ₜ[R₀] r₂) :=
      Algebra.TensorProduct.lift_tmul bwdA bwdC (fun _ _ => Commute.all _ _)
        (a₀ ⊗ₜ[R₀] r₁) (c₀ ⊗ₜ[R₀] r₂)
    have hA : bwdA (a₀ ⊗ₜ[R₀] r₁) = (a₀ ⊗ₜ[R₀] (1 : C₀)) ⊗ₜ[R₀] r₁ := by
      have h1 : bwdA (a₀ ⊗ₜ[R₀] r₁) =
          ((a₀ ⊗ₜ[R₀] (1 : C₀)) ⊗ₜ[R₀] (1 : R')) * ((1 : T_AC) ⊗ₜ[R₀] r₁) :=
        Algebra.TensorProduct.lift_tmul
          ((Algebra.TensorProduct.includeLeft : T_AC →ₐ[R₀] (T_AC ⊗[R₀] R')).comp
            Algebra.TensorProduct.includeLeft)
          Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _) a₀ r₁
      rw [h1, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hC : bwdC (c₀ ⊗ₜ[R₀] r₂) = ((1 : A₀) ⊗ₜ[R₀] c₀) ⊗ₜ[R₀] r₂ := by
      have h1 : bwdC (c₀ ⊗ₜ[R₀] r₂) =
          (((1 : A₀) ⊗ₜ[R₀] c₀) ⊗ₜ[R₀] (1 : R')) * ((1 : T_AC) ⊗ₜ[R₀] r₂) :=
        Algebra.TensorProduct.lift_tmul
          ((Algebra.TensorProduct.includeLeft : T_AC →ₐ[R₀] (T_AC ⊗[R₀] R')).comp
            Algebra.TensorProduct.includeRight)
          Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _) c₀ r₂
      rw [h1, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hlift, hA, hC, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  let eAll : (T_AC ⊗[R₀] R') ≃ₐ[R₀] T_all :=
    AlgEquiv.ofAlgHom fwd bwd
      (by
        apply AlgHom.ext; intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx hy ⊢
          rw [map_add, map_add, hx, hy]
        | tmul x y =>
          induction x using TensorProduct.inductionOn with
          | add x₁ x₂ hx₁ hx₂ =>
            simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx₁ hx₂ ⊢
            rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂]
          | tmul a₀ r₁ =>
            induction y using TensorProduct.inductionOn with
            | add y₁ y₂ hy₁ hy₂ =>
              simp only [AlgHom.comp_apply, AlgHom.id_apply] at hy₁ hy₂ ⊢
              rw [TensorProduct.tmul_add, map_add, map_add, hy₁, hy₂]
            | tmul c₀ r₂ =>
              change fwd (bwd ((a₀ ⊗ₜ[R₀] r₁) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] r₂))) =
                (a₀ ⊗ₜ[R₀] r₁) ⊗ₜ[R'] (c₀ ⊗ₜ[R₀] r₂)
              rw [hbwd_tmul, hfwd_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
                Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
              have hsm : ((a₀ ⊗ₜ[R₀] (1 : R')) : T_A) ⊗ₜ[R'] ((c₀ ⊗ₜ[R₀] (r₁ * r₂)) : T_C) =
                  (r₁ • ((a₀ ⊗ₜ[R₀] (1 : R')) : T_A)) ⊗ₜ[R'] ((c₀ ⊗ₜ[R₀] r₂) : T_C) := by
                rw [TensorProduct.smul_tmul]
                congr 1
                change (c₀ ⊗ₜ[R₀] (r₁ * r₂) : T_C) = ((1 : C₀) ⊗ₜ[R₀] r₁) * (c₀ ⊗ₜ[R₀] r₂)
                rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
              rw [hsm]
              congr 1
              change ((1 : A₀) ⊗ₜ[R₀] r₁) * (a₀ ⊗ₜ[R₀] (1 : R')) = a₀ ⊗ₜ[R₀] r₁
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one])
      (by
        apply AlgHom.ext; intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx hy ⊢
          rw [map_add, map_add, hx, hy]
        | tmul x r =>
          induction x using TensorProduct.inductionOn with
          | add x₁ x₂ hx₁ hx₂ =>
            simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx₁ hx₂ ⊢
            rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂]
          | tmul a₀ c₀ =>
            change bwd (fwd ((a₀ ⊗ₜ[R₀] c₀) ⊗ₜ[R₀] r)) = (a₀ ⊗ₜ[R₀] c₀) ⊗ₜ[R₀] r
            rw [hfwd_tmul, map_mul, hbwd_tmul,
              show ((1 : T_A) ⊗ₜ[R'] ((1 : C₀) ⊗ₜ[R₀] r)) =
                (((1 : A₀) ⊗ₜ[R₀] (1 : R')) ⊗ₜ[R'] ((1 : C₀) ⊗ₜ[R₀] r)) from rfl,
              hbwd_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul, one_mul])
  let : Algebra T_AC (T_AC ⊗[R₀] R') := Algebra.TensorProduct.leftAlgebra
  have : Module.FaithfullyFlat T_AC (T_AC ⊗[R₀] R') := inferInstance
  obtain ⟨q₀, hq₀⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := T_AC)
    (B := T_AC ⊗[R₀] R') s
  refine ⟨PrimeSpectrum.comap eAll.symm.toRingHom q₀, ?_⟩
  have hcomp : eAll.symm.toRingHom.comp fwd₁.toRingHom =
      Algebra.TensorProduct.includeLeftRingHom := by
    refine RingHom.ext fun x => ?_
    have hf : fwd (x ⊗ₜ[R₀] (1 : R')) = fwd₁ x := by
      simp [fwd, Algebra.TensorProduct.lift_tmul]
    change eAll.symm (fwd₁ x) = x ⊗ₜ[R₀] (1 : R')
    rw [← hf]
    exact eAll.symm_apply_apply (x ⊗ₜ[R₀] (1 : R'))
  rw [← hq₀]
  change PrimeSpectrum.comap fwd₁.toRingHom (PrimeSpectrum.comap eAll.symm.toRingHom q₀) = _
  rw [← PrimeSpectrum.comap_comp_apply, hcomp]
  rfl

/-- Compatibility of stalk localization maps along a morphism `wU : Spec T ⟶ P` lying over
`wSt : Spec R' ⟶ W₂`. -/
private theorem spec_stalkMap_loc_comm
    {W₂ P : Scheme.{u}} (π : P ⟶ W₂)
    {R' T : Type u} [CommRing R'] [CommRing T] [Algebra R' T]
    (wSt : Spec (.of R') ⟶ W₂) (wU : Spec (.of T) ⟶ P)
    (hw_comm : wU ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R' T)) ≫ wSt)
    (p : PrimeSpectrum T) (r' : PrimeSpectrum R')
    (hp_r' : PrimeSpectrum.comap (algebraMap R' T) p = r')
    (hwSt_iso : IsIso (wSt.stalkMap r'))
    (hwU_iso : IsIso (wU.stalkMap p))
    (hx_eq : π.base (wU.base p) = wSt.base r') :
    let eStIso := @asIso _ _ _ _ (wSt.stalkMap r') hwSt_iso
    let eUIso := @asIso _ _ _ _ (wU.stalkMap p) hwU_iso
    let locR : R' →+* W₂.presheaf.stalk (wSt.base r') :=
      (StructureSheaf.toStalk R' r' ≫ eStIso.inv).hom
    let locA : T →+* P.presheaf.stalk (wU.base p) :=
      (StructureSheaf.toStalk T p ≫ eUIso.inv).hom
    let mapR''A' : W₂.presheaf.stalk (wSt.base r') →+* P.presheaf.stalk (wU.base p) :=
      (eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫ π.stalkMap (wU.base p)).hom
    mapR''A'.comp locR = locA.comp (algebraMap R' T) := by
  intro eStIso eUIso locR locA mapR''A'
  change ((StructureSheaf.toStalk R' r' ≫ eStIso.inv) ≫
      (eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫ π.stalkMap (wU.base p))).hom =
    (CommRingCat.ofHom (algebraMap R' T) ≫ StructureSheaf.toStalk T p ≫ eUIso.inv).hom
  apply CommRingCat.hom_ext_iff.mp
  let r'_pt : (Spec (.of R')).carrier := r'
  let p_pt : (Spec (.of T)).carrier := p
  let φ_spec : Spec (.of T) ⟶ Spec (.of R') :=
    Spec.map (CommRingCat.ofHom (algebraMap R' T))
  have hpt : φ_spec.base p_pt = r'_pt := hp_r'
  have hspec_aux : ∀ (r₁ : PrimeSpectrum R') (hr₁ : PrimeSpectrum.comap (algebraMap R' T) p = r₁),
      CommRingCat.ofHom (algebraMap R' T) ≫ StructureSheaf.toStalk T p =
        StructureSheaf.toStalk R' r₁ ≫
          eqToHom (congrArg (Spec (.of R')).presheaf.stalk hr₁.symm) ≫
            φ_spec.stalkMap p := by
    rintro r₁ rfl
    exact ((AlgebraicGeometry.stalkMap_toStalk (CommRingCat.ofHom (algebraMap R' T)) p).symm).trans
      (congrArg (StructureSheaf.toStalk R' _ ≫ ·) (Category.id_comp _).symm)
  have hspec : CommRingCat.ofHom (algebraMap R' T) ≫ StructureSheaf.toStalk T p =
      StructureSheaf.toStalk R' r' ≫
        eqToHom (congrArg (Spec (.of R')).presheaf.stalk hpt.symm) ≫
          φ_spec.stalkMap p_pt := hspec_aux r' hp_r'
  have hcomp1 : (wU ≫ π).stalkMap p_pt =
      π.stalkMap (wU.base p_pt) ≫ wU.stalkMap p_pt :=
    Scheme.Hom.stalkMap_comp wU π p_pt
  have hcomp2 : (φ_spec ≫ wSt).stalkMap p_pt =
      wSt.stalkMap (φ_spec.base p_pt) ≫ φ_spec.stalkMap p_pt :=
    Scheme.Hom.stalkMap_comp φ_spec wSt p_pt
  have hcongr : (wU ≫ π).stalkMap p_pt =
      eqToHom (congrArg W₂.presheaf.stalk
        (congrArg (fun k : Spec (.of T) ⟶ W₂ => k.base p_pt) hw_comm)) ≫
        (φ_spec ≫ wSt).stalkMap p_pt := by
    have h := Scheme.Hom.stalkMap_congr_hom (wU ≫ π) (φ_spec ≫ wSt) hw_comm p_pt
    rw [Stacks.AlgebraicGeometry.stalkCongr_of_eq W₂.presheaf
      (congrArg (fun k : Spec (.of T) ⟶ W₂ => k.base p_pt) hw_comm)] at h
    exact h
  have hpoint : wSt.stalkMap r'_pt ≫
      eqToHom (congrArg (Spec (.of R')).presheaf.stalk hpt.symm) =
      eqToHom (congrArg W₂.presheaf.stalk (congrArg wSt.base hpt.symm)) ≫
        wSt.stalkMap (φ_spec.base p_pt) := by
    have h := Scheme.Hom.stalkMap_congr_point wSt r'_pt (φ_spec.base p_pt) hpt.symm
    rw [Stacks.AlgebraicGeometry.stalkCongr_of_eq (Spec (.of R')).presheaf hpt.symm,
      Stacks.AlgebraicGeometry.stalkCongr_of_eq W₂.presheaf (congrArg wSt.base hpt.symm)] at h
    exact h
  have h1 : eStIso.inv ≫ eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫
      eqToHom (congrArg W₂.presheaf.stalk
        (congrArg (fun k : Spec (.of T) ⟶ W₂ => k.base p_pt) hw_comm)) ≫
      wSt.stalkMap (φ_spec.base p_pt) =
      eqToHom (congrArg (Spec (.of R')).presheaf.stalk hpt.symm) := by
    refine (Iso.inv_comp_eq eStIso).mpr ?_
    have htrans : eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫
        eqToHom (congrArg W₂.presheaf.stalk
          (congrArg (fun k : Spec (.of T) ⟶ W₂ => k.base p_pt) hw_comm)) =
        eqToHom (congrArg W₂.presheaf.stalk (congrArg wSt.base hpt.symm)) :=
      eqToHom_trans _ _
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ wSt.stalkMap (φ_spec.base p_pt)) htrans)).trans hpoint.symm
  have hmid1 : eStIso.inv ≫ eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫
      (π.stalkMap (wU.base p_pt) ≫ wU.stalkMap p_pt) =
      eStIso.inv ≫ eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫
        eqToHom (congrArg W₂.presheaf.stalk
          (congrArg (fun k : Spec (.of T) ⟶ W₂ => k.base p_pt) hw_comm)) ≫
        (wSt.stalkMap (φ_spec.base p_pt) ≫ φ_spec.stalkMap p_pt) :=
    congrArg (fun m => eStIso.inv ≫ eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫ m)
      (hcomp1.symm.trans (hcongr.trans (congrArg _ hcomp2)))
  have hmid2 : eStIso.inv ≫ eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫
      eqToHom (congrArg W₂.presheaf.stalk
        (congrArg (fun k : Spec (.of T) ⟶ W₂ => k.base p_pt) hw_comm)) ≫
      (wSt.stalkMap (φ_spec.base p_pt) ≫ φ_spec.stalkMap p_pt) =
      (eStIso.inv ≫ eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫
        eqToHom (congrArg W₂.presheaf.stalk
          (congrArg (fun k : Spec (.of T) ⟶ W₂ => k.base p_pt) hw_comm)) ≫
        wSt.stalkMap (φ_spec.base p_pt)) ≫ φ_spec.stalkMap p_pt :=
    (congrArg (eStIso.inv ≫ ·)
      (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _).symm)).trans
      ((congrArg (eStIso.inv ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm)
  have hmid := hmid1.trans (hmid2.trans (congrArg (· ≫ φ_spec.stalkMap p_pt) h1))
  show (StructureSheaf.toStalk R' r' ≫ eStIso.inv) ≫
      (eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫ π.stalkMap (wU.base p)) =
    CommRingCat.ofHom (algebraMap R' T) ≫ StructureSheaf.toStalk T p ≫ eUIso.inv
  have hL : ((StructureSheaf.toStalk R' r' ≫ eStIso.inv) ≫
      (eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫ π.stalkMap (wU.base p))) ≫
      eUIso.hom =
      StructureSheaf.toStalk R' r' ≫ eStIso.inv ≫
        eqToHom (congrArg W₂.presheaf.stalk hx_eq.symm) ≫
        (π.stalkMap (wU.base p_pt) ≫ wU.stalkMap p_pt) :=
    (Category.assoc _ _ _).trans
      ((Category.assoc _ _ _).trans
        (congrArg (StructureSheaf.toStalk R' r' ≫ ·)
          (congrArg (eStIso.inv ≫ ·) (Category.assoc _ _ _))))
  have hcomp_eq := hL.trans ((congrArg (StructureSheaf.toStalk R' r' ≫ ·) hmid).trans hspec.symm)
  exact ((Iso.eq_comp_inv eUIso).mpr hcomp_eq).trans (Category.assoc _ _ _)

/-- Flat-surjective descent of scheme Tor independence (Stacks 08HX + 08HW). -/
private theorem scheme_torIndependent_of_flat_surjective_cover
    {U₁ V₁ W₁ U₂ V₂ W₂ : Scheme.{u}}
    (f : U₁ ⟶ W₁) (g : V₁ ⟶ W₁)
    (c : W₂ ⟶ W₁) [Flat c] [Surjective c]
    (a : U₂ ⟶ pullback f c) [Flat a] [Surjective a]
    (b : V₂ ⟶ pullback g c) [Flat b] [Surjective b]
    (hTor : Stacks.AlgebraicGeometry.TorIndependent
      (a ≫ pullback.snd f c) (b ≫ pullback.snd g c)) :
    Stacks.AlgebraicGeometry.TorIndependent f g := by
  rw [Stacks.AlgebraicGeometry.torIndependent_iff]
  intro u₁ v₁ huv
  let w₁ : W₁.carrier := f.base u₁
  let R₀ := W₁.presheaf.stalk w₁
  let A₀ := U₁.presheaf.stalk u₁
  let C₀ := V₁.presheaf.stalk v₁
  let : Algebra R₀ A₀ := (f.stalkMap u₁).hom.toAlgebra
  let : Algebra R₀ C₀ :=
    ((eqToHom (congrArg W₁.presheaf.stalk huv) ≫ g.stalkMap v₁).hom).toAlgebra
  suffices hRing : Stacks.RingTheory.TorIndependence.TorIndependent R₀ A₀ C₀ from
    (Stacks.RingTheory.TorIndependence.torIndependent_iff_isZero_tor R₀ A₀ C₀).mp hRing
  refine ((Stacks.RingTheory.TorIndependence.torIndependent_localizations_tfae R₀ A₀ C₀).out 3 1).mp ?_
  intro i hi s
  obtain ⟨w₂, hw₂⟩ := (AlgebraicGeometry.Surjective.surj (f := c)) w₁
  let R' := W₂.presheaf.stalk w₂
  let φR : R₀ →+* R' := (eqToHom (congrArg W₁.presheaf.stalk hw₂.symm) ≫ c.stalkMap w₂).hom
  let : Algebra R₀ R' := φR.toAlgebra
  have hφR_flat : φR.Flat :=
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)).comp (Flat.stalkMap c w₂)
  have : Module.Flat R₀ R' := RingHom.flat_algebraMap_iff.mp hφR_flat
  have : IsLocalHom (algebraMap R₀ R') := by
    change IsLocalHom ((eqToHom (congrArg W₁.presheaf.stalk hw₂.symm) ≫ c.stalkMap w₂).hom)
    infer_instance
  have : Module.FaithfullyFlat R₀ R' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let T_A := A₀ ⊗[R₀] R'
  let T_C := C₀ ⊗[R₀] R'
  let : Algebra R' T_A := Algebra.TensorProduct.rightAlgebra
  let : Algebra R' T_C := Algebra.TensorProduct.rightAlgebra
  let : IsScalarTower R₀ R' T_A := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R₀ A₀ r) ⊗ₜ[R₀] (1 : R') = (1 : A₀) ⊗ₜ[R₀] (algebraMap R₀ R' r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let : IsScalarTower R₀ R' T_C := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R₀ C₀ r) ⊗ₜ[R₀] (1 : R') = (1 : C₀) ⊗ₜ[R₀] (algebraMap R₀ R' r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let T_all := T_A ⊗[R'] T_C
  obtain ⟨q', hq'_comap⟩ := exists_prime_lift_tensorProduct (R' := R') s
  let pA : PrimeSpectrum T_A := PrimeSpectrum.comap Algebra.TensorProduct.includeLeftRingHom q'
  let pC : PrimeSpectrum T_C := PrimeSpectrum.comap Algebra.TensorProduct.includeRight.toRingHom q'
  let r' : PrimeSpectrum R' := PrimeSpectrum.comap (algebraMap R' T_all) q'
  have hpA_r' : PrimeSpectrum.comap (algebraMap R' T_A) pA = r' := by
    rw [← PrimeSpectrum.comap_comp_apply]; rfl
  have hpC_r' : PrimeSpectrum.comap (algebraMap R' T_C) pC = r' := by
    rw [← PrimeSpectrum.comap_comp_apply]
    have h : Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap R' T_C) =
        algebraMap R' T_all := Algebra.TensorProduct.includeRight.comp_algebraMap
    rw [h]
  let αU : Spec (.of A₀) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom (algebraMap R₀ A₀))
  let αV : Spec (.of C₀) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom (algebraMap R₀ C₀))
  let βW : Spec (.of R') ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom (algebraMap R₀ R'))
  let iW : Spec (.of R₀) ⟶ W₁ := W₁.fromSpecStalk w₁
  let uSt : Spec (.of A₀) ⟶ U₁ := U₁.fromSpecStalk u₁
  let vSt : Spec (.of C₀) ⟶ V₁ := V₁.fromSpecStalk v₁
  let wSt : Spec (.of R') ⟶ W₂ := W₂.fromSpecStalk w₂
  have eU : αU ≫ iW = uSt ≫ f := Scheme.SpecMap_stalkMap_fromSpecStalk f
  have eV : αV ≫ iW = vSt ≫ g :=
    Stacks.AlgebraicGeometry.BaseChangeStalk.specMap_eqToHom_stalkMap_fromSpecStalk g v₁ huv
  have eW : βW ≫ iW = wSt ≫ c :=
    Stacks.AlgebraicGeometry.BaseChangeStalk.specMap_eqToHom_stalkMap_fromSpecStalk c w₂ hw₂.symm
  have : Flat uSt := Stacks.AlgebraicGeometry.flat_fromSpecStalk U₁ u₁
  have : Flat vSt := Stacks.AlgebraicGeometry.flat_fromSpecStalk V₁ v₁
  have : Flat wSt := Stacks.AlgebraicGeometry.flat_fromSpecStalk W₂ w₂
  let wU : Spec (.of T_A) ⟶ pullback f c :=
    (pullbackSpecIso R₀ A₀ R').inv ≫ pullback.map αU βW f c uSt wSt iW eU eW
  let wV : Spec (.of T_C) ⟶ pullback g c :=
    (pullbackSpecIso R₀ C₀ R').inv ≫ pullback.map αV βW g c vSt wSt iW eV eW
  have hwU_prop := Stacks.AlgebraicGeometry.BaseChangeStalk.flat_isPreimmersion_pullbackMap_of_comp_mono
    αU βW iW uSt wSt f c eU eW
  have hwV_prop := Stacks.AlgebraicGeometry.BaseChangeStalk.flat_isPreimmersion_pullbackMap_of_comp_mono
    αV βW iW vSt wSt g c eV eW
  have : Flat (pullback.map αU βW f c uSt wSt iW eU eW) := hwU_prop.1
  have : IsPreimmersion (pullback.map αU βW f c uSt wSt iW eU eW) := hwU_prop.2
  have : Flat (pullback.map αV βW g c vSt wSt iW eV eW) := hwV_prop.1
  have : IsPreimmersion (pullback.map αV βW g c vSt wSt iW eV eW) := hwV_prop.2
  have : Flat wU := inferInstance
  have : IsPreimmersion wU := inferInstance
  have : Flat wV := inferInstance
  have : IsPreimmersion wV := inferInstance
  have hwU_snd : wU ≫ pullback.snd f c =
      Spec.map (CommRingCat.ofHom (algebraMap R' T_A)) ≫ wSt := by
    simp only [wU, Category.assoc, pullback.lift_snd, pullback.map]
    rw [pullbackSpecIso_inv_snd_assoc]; rfl
  have hwV_snd : wV ≫ pullback.snd g c =
      Spec.map (CommRingCat.ofHom (algebraMap R' T_C)) ≫ wSt := by
    simp only [wV, Category.assoc, pullback.lift_snd, pullback.map]
    rw [pullbackSpecIso_inv_snd_assoc]; rfl
  let xU : (pullback f c).carrier := wU.base pA
  let xV : (pullback g c).carrier := wV.base pC
  let w₂' : W₂.carrier := wSt.base r'
  have hxU_snd : (pullback.snd f c).base xU = w₂' := by
    change (wU ≫ pullback.snd f c).base pA = wSt.base r'
    rw [hwU_snd]; exact congrArg wSt.base hpA_r'
  have hxV_snd : (pullback.snd g c).base xV = w₂' := by
    change (wV ≫ pullback.snd g c).base pC = wSt.base r'
    rw [hwV_snd]; exact congrArg wSt.base hpC_r'
  obtain ⟨u₂, hu₂⟩ := (AlgebraicGeometry.Surjective.surj (f := a)) xU
  obtain ⟨v₂, hv₂⟩ := (AlgebraicGeometry.Surjective.surj (f := b)) xV
  have hu₂_w : (a ≫ pullback.snd f c).base u₂ = w₂' := by
    change (pullback.snd f c).base (a.base u₂) = w₂'
    rw [hu₂, hxU_snd]
  have hv₂_w : (b ≫ pullback.snd g c).base v₂ = w₂' := by
    change (pullback.snd g c).base (b.base v₂) = w₂'
    rw [hv₂, hxV_snd]
  have huv₂ : (a ≫ pullback.snd f c).base u₂ = (b ≫ pullback.snd g c).base v₂ :=
    hu₂_w.trans hv₂_w.symm
  let R'' := W₂.presheaf.stalk w₂'
  let A' := (pullback f c).presheaf.stalk xU
  let C' := (pullback g c).presheaf.stalk xV
  let A'' := U₂.presheaf.stalk u₂
  let C'' := V₂.presheaf.stalk v₂
  have hwSt_iso : IsIso (wSt.stalkMap r') :=
    Stacks.AlgebraicGeometry.isIso_stalkMap_of_flat_isPreimmersion wSt r'
  have hwU_iso : IsIso (wU.stalkMap pA) :=
    Stacks.AlgebraicGeometry.isIso_stalkMap_of_flat_isPreimmersion wU pA
  have hwV_iso : IsIso (wV.stalkMap pC) :=
    Stacks.AlgebraicGeometry.isIso_stalkMap_of_flat_isPreimmersion wV pC
  let eStIso := @asIso _ _ _ _ (wSt.stalkMap r') hwSt_iso
  let eUIso := @asIso _ _ _ _ (wU.stalkMap pA) hwU_iso
  let eVIso := @asIso _ _ _ _ (wV.stalkMap pC) hwV_iso
  let locR : R' →+* R'' :=
    ((StructureSheaf.toStalk R' r') ≫ eStIso.inv).hom
  let locA : T_A →+* A' :=
    ((StructureSheaf.toStalk T_A pA) ≫ eUIso.inv).hom
  let locC : T_C →+* C' :=
    ((StructureSheaf.toStalk T_C pC) ≫ eVIso.inv).hom
  let : Algebra R' R'' := locR.toAlgebra
  let : Algebra T_A A' := locA.toAlgebra
  let : Algebra T_C C' := locC.toAlgebra
  let : Algebra R₀ R'' := (locR.comp φR).toAlgebra
  let : IsScalarTower R₀ R' R'' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization r'.asIdeal.primeCompl R'' := by
    let : Algebra R' ((Spec (.of R')).presheaf.stalk r') := StructureSheaf.stalkAlgebra R' r'
    have : IsLocalization.AtPrime ((Spec (.of R')).presheaf.stalk r') r'.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk (CommRingCat.of R') r'
    let eR'' : ((Spec (.of R')).presheaf.stalk r' : Type u) ≃+* R'' :=
      eStIso.symm.commRingCatIsoToRingEquiv
    let aeR'' : ((Spec (.of R')).presheaf.stalk r' : Type u) ≃ₐ[R'] R'' :=
      AlgEquiv.ofCommutes eR'' (fun _ => rfl)
    exact IsLocalization.isLocalization_of_algEquiv r'.asIdeal.primeCompl aeR''
  have : IsLocalization pA.asIdeal.primeCompl A' := by
    let : Algebra T_A ((Spec (.of T_A)).presheaf.stalk pA) := StructureSheaf.stalkAlgebra T_A pA
    have : IsLocalization.AtPrime ((Spec (.of T_A)).presheaf.stalk pA) pA.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk (CommRingCat.of T_A) pA
    let eA' : ((Spec (.of T_A)).presheaf.stalk pA : Type u) ≃+* A' :=
      eUIso.symm.commRingCatIsoToRingEquiv
    let aeA' : ((Spec (.of T_A)).presheaf.stalk pA : Type u) ≃ₐ[T_A] A' :=
      AlgEquiv.ofCommutes eA' (fun _ => rfl)
    exact IsLocalization.isLocalization_of_algEquiv pA.asIdeal.primeCompl aeA'
  have : IsLocalization pC.asIdeal.primeCompl C' := by
    let : Algebra T_C ((Spec (.of T_C)).presheaf.stalk pC) := StructureSheaf.stalkAlgebra T_C pC
    have : IsLocalization.AtPrime ((Spec (.of T_C)).presheaf.stalk pC) pC.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk (CommRingCat.of T_C) pC
    let eC' : ((Spec (.of T_C)).presheaf.stalk pC : Type u) ≃+* C' :=
      eVIso.symm.commRingCatIsoToRingEquiv
    let aeC' : ((Spec (.of T_C)).presheaf.stalk pC : Type u) ≃ₐ[T_C] C' :=
      AlgEquiv.ofCommutes eC' (fun _ => rfl)
    exact IsLocalization.isLocalization_of_algEquiv pC.asIdeal.primeCompl aeC'
  let mapR''A' : R'' →+* A' :=
    (eqToHom (congrArg W₂.presheaf.stalk hxU_snd.symm) ≫ (pullback.snd f c).stalkMap xU).hom
  let mapR''C' : R'' →+* C' :=
    (eqToHom (congrArg W₂.presheaf.stalk hxV_snd.symm) ≫ (pullback.snd g c).stalkMap xV).hom
  let mapA'A'' : A' →+* A'' :=
    (eqToHom (congrArg (pullback f c).presheaf.stalk hu₂.symm) ≫ a.stalkMap u₂).hom
  let mapC'C'' : C' →+* C'' :=
    (eqToHom (congrArg (pullback g c).presheaf.stalk hv₂.symm) ≫ b.stalkMap v₂).hom
  let : Algebra R'' A' := mapR''A'.toAlgebra
  let : Algebra R'' C' := mapR''C'.toAlgebra
  let : Algebra A' A'' := mapA'A''.toAlgebra
  let : Algebra C' C'' := mapC'C''.toAlgebra
  let : Algebra R'' A'' := (mapA'A''.comp mapR''A').toAlgebra
  let : Algebra R'' C'' := (mapC'C''.comp mapR''C').toAlgebra
  let : IsScalarTower R'' A' A'' := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R'' C' C'' := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra R₀ A'' := ((algebraMap R'' A'').comp (algebraMap R₀ R'')).toAlgebra
  let : Algebra R₀ C'' := ((algebraMap R'' C'').comp (algebraMap R₀ R'')).toAlgebra
  let : IsScalarTower R₀ R'' A'' := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R₀ R'' C'' := IsScalarTower.of_algebraMap_eq' rfl
  have hlocA_R : mapR''A'.comp locR = locA.comp (algebraMap R' T_A) :=
    spec_stalkMap_loc_comm (pullback.snd f c) wSt wU hwU_snd pA r' hpA_r' hwSt_iso hwU_iso hxU_snd
  have hlocC_R : mapR''C'.comp locR = locC.comp (algebraMap R' T_C) :=
    spec_stalkMap_loc_comm (pullback.snd g c) wSt wV hwV_snd pC r' hpC_r' hwSt_iso hwV_iso hxV_snd
  let : Algebra R' A' := (locA.comp (algebraMap R' T_A)).toAlgebra
  let : Algebra R' C' := (locC.comp (algebraMap R' T_C)).toAlgebra
  let : IsScalarTower R' T_A A' := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R' T_C C' := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R' R'' A' := IsScalarTower.of_algebraMap_eq' hlocA_R.symm
  let : IsScalarTower R' R'' C' := IsScalarTower.of_algebraMap_eq' hlocC_R.symm
  let fA' : A₀ →+* A' := locA.comp Algebra.TensorProduct.includeLeftRingHom
  let fC' : C₀ →+* C' := locC.comp Algebra.TensorProduct.includeLeftRingHom
  have hfA'_comm : fA'.comp (algebraMap R₀ A₀) = (algebraMap R'' A').comp (algebraMap R₀ R'') := by
    change (locA.comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap R₀ A₀) =
      mapR''A'.comp (locR.comp φR)
    rw [← RingHom.comp_assoc, hlocA_R, RingHom.comp_assoc, RingHom.comp_assoc]
    congr 1
    refine RingHom.ext fun r => ?_
    change (algebraMap R₀ A₀ r) ⊗ₜ[R₀] (1 : R') = 1 ⊗ₜ[R₀] (algebraMap R₀ R' r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hfC'_comm : fC'.comp (algebraMap R₀ C₀) = (algebraMap R'' C').comp (algebraMap R₀ R'') := by
    change (locC.comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap R₀ C₀) =
      mapR''C'.comp (locR.comp φR)
    rw [← RingHom.comp_assoc, hlocC_R, RingHom.comp_assoc, RingHom.comp_assoc]
    congr 1
    refine RingHom.ext fun r => ?_
    change (algebraMap R₀ C₀ r) ⊗ₜ[R₀] (1 : R') = 1 ⊗ₜ[R₀] (algebraMap R₀ R' r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let fA : A₀ →ₐ[R₀] A'' :=
    AlgHom.mk' (mapA'A''.comp fA') fun r a => by
      change mapA'A'' (fA' (algebraMap R₀ A₀ r * a)) =
        mapA'A'' (mapR''A' (locR (φR r))) * mapA'A'' (fA' a)
      rw [map_mul, map_mul]
      congr 1
      exact congrArg mapA'A'' (DFunLike.congr_fun hfA'_comm r)
  let fC : C₀ →ₐ[R₀] C'' :=
    AlgHom.mk' (mapC'C''.comp fC') fun r c => by
      change mapC'C'' (fC' (algebraMap R₀ C₀ r * c)) =
        mapC'C'' (mapR''C' (locR (φR r))) * mapC'C'' (fC' c)
      rw [map_mul, map_mul]
      congr 1
      exact congrArg mapC'C'' (DFunLike.congr_fun hfC'_comm r)
  have hR''_flat : RingHom.Flat (algebraMap R₀ R'') :=
    hφR_flat.comp (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat R'' r'.asIdeal.primeCompl))
  have hA'A''_flat : mapA'A''.Flat :=
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)).comp (Flat.stalkMap a u₂)
  have hC'C''_flat : mapC'C''.Flat :=
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)).comp (Flat.stalkMap b v₂)
  have : Module.Flat A' A'' := RingHom.flat_algebraMap_iff.mp hA'A''_flat
  have : Module.Flat C' C'' := RingHom.flat_algebraMap_iff.mp hC'C''_flat
  have : IsLocalHom (algebraMap A' A'') := by
    change IsLocalHom ((eqToHom (congrArg (pullback f c).presheaf.stalk hu₂.symm) ≫ a.stalkMap u₂).hom)
    infer_instance
  have : IsLocalHom (algebraMap C' C'') := by
    change IsLocalHom ((eqToHom (congrArg (pullback g c).presheaf.stalk hv₂.symm) ≫ b.stalkMap v₂).hom)
    infer_instance
  have : Module.FaithfullyFlat A' A'' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Module.FaithfullyFlat C' C'' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : Algebra R₀ A' := ((algebraMap R'' A').comp (algebraMap R₀ R'')).toAlgebra
  let : IsScalarTower R₀ R'' A' := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra R₀ C' := ((algebraMap R'' C').comp (algebraMap R₀ R'')).toAlgebra
  let : IsScalarTower R₀ R'' C' := IsScalarTower.of_algebraMap_eq' rfl
  let fA'_alg : A₀ →ₐ[R₀] A' :=
    AlgHom.mk' fA' fun r a => by
      change fA' (algebraMap R₀ A₀ r * a) = mapR''A' (locR (φR r)) * fA' a
      rw [map_mul]; exact congrArg (· * fA' a) (DFunLike.congr_fun hfA'_comm r)
  let fC'_alg : C₀ →ₐ[R₀] C' :=
    AlgHom.mk' fC' fun r c => by
      change fC' (algebraMap R₀ C₀ r * c) = mapR''C' (locR (φR r)) * fC' c
      rw [map_mul]; exact congrArg (· * fC' c) (DFunLike.congr_fun hfC'_comm r)
  let φA : (A₀ ⊗[R₀] R'') →+* A' :=
    (Algebra.TensorProduct.lift fA'_alg (IsScalarTower.toAlgHom R₀ R'' A')
      (fun _ _ => Commute.all _ _)).toRingHom
  let φC : (C₀ ⊗[R₀] R'') →+* C' :=
    (Algebra.TensorProduct.lift fC'_alg (IsScalarTower.toAlgHom R₀ R'' C')
      (fun _ _ => Commute.all _ _)).toRingHom
  have hLiftA'_flat : RingHom.Flat φA :=
    flat_of_tensor_localization_step r' pA hpA_r' (fun r => DFunLike.congr_fun hlocA_R r)
      fA'_alg (fun _ => rfl)
  have hLiftC'_flat : RingHom.Flat φC :=
    flat_of_tensor_localization_step r' pC hpC_r' (fun r => DFunLike.congr_fun hlocC_R r)
      fC'_alg (fun _ => rfl)
  have hA''_flat : RingHom.Flat (Algebra.TensorProduct.lift fA
      (IsScalarTower.toAlgHom R₀ R'' A'') (fun _ _ => Commute.all _ _)).toRingHom := by
    have heq : (Algebra.TensorProduct.lift fA
        (IsScalarTower.toAlgHom R₀ R'' A'') (fun _ _ => Commute.all _ _)).toRingHom =
        mapA'A''.comp φA := by
      refine RingHom.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul a₀ r =>
        change fA a₀ * algebraMap R'' A'' r = mapA'A'' (φA (a₀ ⊗ₜ[R₀] r))
        have hφ : φA (a₀ ⊗ₜ[R₀] r) = fA' a₀ * mapR''A' r := by
          change Algebra.TensorProduct.lift fA'_alg (IsScalarTower.toAlgHom R₀ R'' A') _
              (a₀ ⊗ₜ[R₀] r) = _
          rw [Algebra.TensorProduct.lift_tmul]; rfl
        rw [hφ, map_mul]; rfl
    rw [heq]; exact hLiftA'_flat.comp hA'A''_flat
  have hC''_flat : RingHom.Flat (Algebra.TensorProduct.lift fC
      (IsScalarTower.toAlgHom R₀ R'' C'') (fun _ _ => Commute.all _ _)).toRingHom := by
    have heq : (Algebra.TensorProduct.lift fC
        (IsScalarTower.toAlgHom R₀ R'' C'') (fun _ _ => Commute.all _ _)).toRingHom =
        mapC'C''.comp φC := by
      refine RingHom.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul c₀ r =>
        change fC c₀ * algebraMap R'' C'' r = mapC'C'' (φC (c₀ ⊗ₜ[R₀] r))
        have hφ : φC (c₀ ⊗ₜ[R₀] r) = fC' c₀ * mapR''C' r := by
          change Algebra.TensorProduct.lift fC'_alg (IsScalarTower.toAlgHom R₀ R'' C') _
              (c₀ ⊗ₜ[R₀] r) = _
          rw [Algebra.TensorProduct.lift_tmul]; rfl
        rw [hφ, map_mul]; rfl
    rw [heq]; exact hLiftC'_flat.comp hC'C''_flat
  have hTor'' : Stacks.RingTheory.TorIndependence.TorIndependent R'' A'' C'' := by
    have hst := (Stacks.AlgebraicGeometry.torIndependent_iff _ _).mp hTor u₂ v₂ huv₂
    let R_u₂ := W₂.presheaf.stalk ((a ≫ pullback.snd f c).base u₂)
    let : Algebra R_u₂ A'' := ((a ≫ pullback.snd f c).stalkMap u₂).hom.toAlgebra
    let : Algebra R_u₂ C'' :=
      ((eqToHom (congrArg W₂.presheaf.stalk huv₂) ≫ (b ≫ pullback.snd g c).stalkMap v₂).hom).toAlgebra
    have hRu : Stacks.RingTheory.TorIndependence.TorIndependent R_u₂ A'' C'' :=
      (Stacks.RingTheory.TorIndependence.torIndependent_iff_isZero_tor R_u₂ A'' C'').mpr hst
    let eR'' : R_u₂ ≃+* R'' :=
      RingEquiv.ofBijective (eqToHom (congrArg W₂.presheaf.stalk hu₂_w)).hom
        (ConcreteCategory.bijective_of_isIso _)
    refine (Stacks.AlgebraicGeometry.torIndependent_congr R_u₂ A'' C'' R'' A'' C''
      eR'' (RingEquiv.refl A'') (RingEquiv.refl C'') ?_ ?_).mp hRu
    · intro r
      have hc := Scheme.Hom.stalkMap_comp a (pullback.snd f c) u₂
      have hp := Scheme.Hom.stalkMap_congr_point (pullback.snd f c) (a.base u₂) xU hu₂
      rw [Stacks.AlgebraicGeometry.stalkCongr_of_eq (pullback f c).presheaf hu₂,
        Stacks.AlgebraicGeometry.stalkCongr_of_eq W₂.presheaf (congrArg (pullback.snd f c).base hu₂)] at hp
      have heq : (a ≫ pullback.snd f c).stalkMap u₂ =
          eqToHom (congrArg W₂.presheaf.stalk hu₂_w) ≫
            (eqToHom (congrArg W₂.presheaf.stalk hxU_snd.symm) ≫ (pullback.snd f c).stalkMap xU) ≫
              (eqToHom (congrArg (pullback f c).presheaf.stalk hu₂.symm) ≫ a.stalkMap u₂) := by
        rw [hc]
        have h1' : eqToHom (congrArg W₂.presheaf.stalk (congrArg (pullback.snd f c).base hu₂)) ≫
            (pullback.snd f c).stalkMap xU ≫ eqToHom (congrArg (pullback f c).presheaf.stalk hu₂.symm) =
            (pullback.snd f c).stalkMap (a.base u₂) := by
          rw [← Category.assoc, ← hp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        have h1 : eqToHom (congrArg W₂.presheaf.stalk hu₂_w) ≫
            eqToHom (congrArg W₂.presheaf.stalk hxU_snd.symm) ≫
            (pullback.snd f c).stalkMap xU ≫ eqToHom (congrArg (pullback f c).presheaf.stalk hu₂.symm) =
            (pullback.snd f c).stalkMap (a.base u₂) :=
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (eqToHom_trans _ _))).trans h1'
        have h2 := congrArg (· ≫ a.stalkMap u₂) h1.symm
        simp only [Category.assoc] at h2 ⊢
        exact h2
      exact congrArg (fun m : R_u₂ ⟶ A'' => m.hom r) heq
    · intro r
      have hc := Scheme.Hom.stalkMap_comp b (pullback.snd g c) v₂
      have hp := Scheme.Hom.stalkMap_congr_point (pullback.snd g c) (b.base v₂) xV hv₂
      rw [Stacks.AlgebraicGeometry.stalkCongr_of_eq (pullback g c).presheaf hv₂,
        Stacks.AlgebraicGeometry.stalkCongr_of_eq W₂.presheaf (congrArg (pullback.snd g c).base hv₂)] at hp
      have heq : eqToHom (congrArg W₂.presheaf.stalk huv₂) ≫ (b ≫ pullback.snd g c).stalkMap v₂ =
          eqToHom (congrArg W₂.presheaf.stalk hu₂_w) ≫
            (eqToHom (congrArg W₂.presheaf.stalk hxV_snd.symm) ≫ (pullback.snd g c).stalkMap xV) ≫
              (eqToHom (congrArg (pullback g c).presheaf.stalk hv₂.symm) ≫ b.stalkMap v₂) := by
        rw [hc]
        have htr : eqToHom (congrArg W₂.presheaf.stalk hu₂_w) ≫
            eqToHom (congrArg W₂.presheaf.stalk hxV_snd.symm) =
            eqToHom (congrArg W₂.presheaf.stalk huv₂) ≫
              eqToHom (congrArg W₂.presheaf.stalk (congrArg (pullback.snd g c).base hv₂)) := by
          rw [eqToHom_trans, eqToHom_trans]
        have h1' : eqToHom (congrArg W₂.presheaf.stalk (congrArg (pullback.snd g c).base hv₂)) ≫
            (pullback.snd g c).stalkMap xV ≫ eqToHom (congrArg (pullback g c).presheaf.stalk hv₂.symm) =
            (pullback.snd g c).stalkMap (b.base v₂) := by
          rw [← Category.assoc, ← hp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        have h1 : eqToHom (congrArg W₂.presheaf.stalk hu₂_w) ≫
            eqToHom (congrArg W₂.presheaf.stalk hxV_snd.symm) ≫
            (pullback.snd g c).stalkMap xV ≫ eqToHom (congrArg (pullback g c).presheaf.stalk hv₂.symm) =
            eqToHom (congrArg W₂.presheaf.stalk huv₂) ≫ (pullback.snd g c).stalkMap (b.base v₂) :=
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) htr).trans (Category.assoc _ _ _))).trans
              (congrArg (eqToHom _ ≫ ·) h1')
        have h2 := congrArg (· ≫ b.stalkMap v₂) h1.symm
        simp only [Category.assoc] at h2 ⊢
        exact h2
      exact congrArg (fun m : R_u₂ ⟶ C'' => m.hom r) heq
  exact torIndependent_descent_prime_lift (A' := A') (C' := C') s q' hq'_comap r' pA pC rfl rfl
    inferInstance inferInstance fA fC
    (fun _ => rfl) (fun _ => rfl) hR''_flat hA''_flat hC''_flat hTor'' i hi

/-- Crossing a scheme diagram with `S₀` preserves Tor independence from a flat/étale cover. -/
private theorem scheme_torIndependent_prod_map_of_flat_cover
    {AV PU PV' S₀ PS AX TV TV' TU : Scheme.{u}}
    (fPV' : PV' ⟶ AV) (fPU : PU ⟶ AV)
    (pV : TV ⟶ PS) (pX : AX ⟶ PS) (cV : TV ⟶ AV) (qV : TV' ⟶ TV)
    (aV' : TV' ⟶ pullback fPV' cV) (aU : TU ⟶ pullback fPU cV)
    (rU : TU ⟶ pullback pX pV)
    [Flat pV] [Flat (qV ≫ pV)] [Flat rU]
    [Flat cV] [Surjective cV]
    [Flat aV'] [Surjective aV']
    [Flat aU] [Surjective aU]
    (hqV : aV' ≫ pullback.snd fPV' cV = qV)
    (hrU : aU ≫ pullback.snd fPU cV = rU ≫ pullback.snd pX pV) :
    Stacks.AlgebraicGeometry.TorIndependent
      (prod.map fPV' (𝟙 S₀)) (prod.map fPU (𝟙 S₀)) := by
  have prodMap_pb : ∀ {A B : Scheme.{u}} (h : A ⟶ B),
      IsPullback (prod.fst : A ⨯ S₀ ⟶ A) (prod.map h (𝟙 S₀)) h (prod.fst : B ⨯ S₀ ⟶ B) := by
    intro A B h
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => prod.lift s.fst (s.snd ≫ prod.snd))
      (fun s => by simp)
      (fun s => by apply prod.hom_ext <;> simp [s.condition])
      (fun s m hm₁ hm₂ => by
        apply prod.hom_ext
        · simpa using hm₁
        · simpa using congrArg (· ≫ prod.snd) hm₂)⟩⟩
  have flat_prodMap : ∀ {A B : Scheme.{u}} (h : A ⟶ B) [Flat h], Flat (prod.map h (𝟙 S₀)) :=
    fun h _ => MorphismProperty.of_isPullback (prodMap_pb h) ‹Flat h›
  have surj_prodMap : ∀ {A B : Scheme.{u}} (h : A ⟶ B) [Surjective h],
      Surjective (prod.map h (𝟙 S₀)) :=
    fun h _ => MorphismProperty.of_isPullback (prodMap_pb h) ‹Surjective h›
  let pbProdIso : ∀ {A B C : Scheme.{u}} (h₁ : A ⟶ C) (h₂ : B ⟶ C),
      (pullback h₁ h₂) ⨯ S₀ ≅ pullback (prod.map h₁ (𝟙 S₀)) (prod.map h₂ (𝟙 S₀)) := fun h₁ h₂ =>
    { hom := pullback.lift
        (prod.map (pullback.fst h₁ h₂) (𝟙 S₀))
        (prod.map (pullback.snd h₁ h₂) (𝟙 S₀))
        (by
          simp only [prod.map_map, Category.id_comp, pullback.condition])
      inv := prod.lift
        (pullback.lift
          (pullback.fst _ _ ≫ prod.fst)
          (pullback.snd _ _ ≫ prod.fst)
          (by
            have h := congrArg (· ≫ prod.fst)
              (pullback.condition (f := prod.map h₁ (𝟙 S₀)) (g := prod.map h₂ (𝟙 S₀)))
            simpa only [Category.assoc, prod.map_fst] using h))
        (pullback.fst _ _ ≫ prod.snd)
      hom_inv_id := by
        apply prod.hom_ext
        · apply pullback.hom_ext <;> simp
        · simp
      inv_hom_id := by
        apply pullback.hom_ext
        · apply prod.hom_ext <;> simp
        · apply prod.hom_ext
          · simp
          · have h := congrArg (· ≫ prod.snd)
              (pullback.condition (f := prod.map h₁ (𝟙 S₀)) (g := prod.map h₂ (𝟙 S₀)))
            simp only [Category.assoc, prod.map_snd, Category.comp_id] at h
            simp [h] }
  let pV₀ := prod.map pV (𝟙 S₀)
  let pX₀ := prod.map pX (𝟙 S₀)
  let qV₀ := prod.map qV (𝟙 S₀)
  let cV₀ := prod.map cV (𝟙 S₀)
  let rU₀ : TU ⨯ S₀ ⟶ pullback pX₀ pV₀ := prod.map rU (𝟙 S₀) ≫ (pbProdIso pX pV).hom
  let aV'₀ : TV' ⨯ S₀ ⟶ pullback (prod.map fPV' (𝟙 S₀)) cV₀ :=
    prod.map aV' (𝟙 S₀) ≫ (pbProdIso fPV' cV).hom
  let aU₀ : TU ⨯ S₀ ⟶ pullback (prod.map fPU (𝟙 S₀)) cV₀ :=
    prod.map aU (𝟙 S₀) ≫ (pbProdIso fPU cV).hom
  have : Flat pV₀ := flat_prodMap pV
  have : Flat (qV₀ ≫ pV₀) := by
    have : qV₀ ≫ pV₀ = prod.map (qV ≫ pV) (𝟙 S₀) := by simp [qV₀, pV₀]
    rw [this]; exact flat_prodMap (qV ≫ pV)
  have hFlatIso : ∀ {X Y Z : Scheme.{u}} (h : X ⟶ Y) (e : Y ≅ Z), Flat h → Flat (h ≫ e.hom) :=
    fun h e hh => (MorphismProperty.cancel_right_of_respectsIso (@Flat.{u}) h e.hom).2 hh
  have hSurjIso : ∀ {X Y Z : Scheme.{u}} (h : X ⟶ Y) (e : Y ≅ Z),
      Surjective h → Surjective (h ≫ e.hom) :=
    fun h e hh => (MorphismProperty.cancel_right_of_respectsIso (@Surjective.{u}) h e.hom).2 hh
  have : Flat rU₀ := hFlatIso (prod.map rU (𝟙 S₀)) (pbProdIso pX pV) (flat_prodMap rU)
  have : Flat cV₀ := flat_prodMap cV
  have : Surjective cV₀ := surj_prodMap cV
  have : Flat aV'₀ := hFlatIso (prod.map aV' (𝟙 S₀)) (pbProdIso fPV' cV) (flat_prodMap aV')
  have : Surjective aV'₀ := hSurjIso (prod.map aV' (𝟙 S₀)) (pbProdIso fPV' cV) (surj_prodMap aV')
  have : Flat aU₀ := hFlatIso (prod.map aU (𝟙 S₀)) (pbProdIso fPU cV) (flat_prodMap aU)
  have : Surjective aU₀ := hSurjIso (prod.map aU (𝟙 S₀)) (pbProdIso fPU cV) (surj_prodMap aU)
  have hup := scheme_torIndependent_of_flat_over_base_flat_pullback pV₀ pX₀ qV₀ rU₀
  have h1 : aV'₀ ≫ pullback.snd (prod.map fPV' (𝟙 S₀)) cV₀ = qV₀ := by
    dsimp only [aV'₀, pbProdIso, qV₀]
    rw [Category.assoc, pullback.lift_snd, prod.map_map, Category.id_comp, hqV]
  have h2 : aU₀ ≫ pullback.snd (prod.map fPU (𝟙 S₀)) cV₀ = rU₀ ≫ pullback.snd pX₀ pV₀ := by
    simp only [aU₀, rU₀, pbProdIso, cV₀, pX₀, pV₀, Category.assoc, pullback.lift_snd,
      prod.map_map, Category.id_comp, hrU]
  rw [← h1, ← h2] at hup
  exact scheme_torIndependent_of_flat_surjective_cover
    (prod.map fPV' (𝟙 S₀)) (prod.map fPU (𝟙 S₀)) cV₀ aV'₀ aU₀ hup

/-! ### Part B: Constructing the flat/étale scheme cover from the stack hypotheses -/

/-- Horizontal cancellation for 2-Cartesian squares whose common target has discrete fibres
(such as `schemeStack S` or `ofAlgSpace V`). -/
private theorem isTwoCartesian_paste_cancel_discrete
    {A B C E F D : StackInGroupoids.{u}}
    (hD : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, CategoryTheory.IsDiscrete (D.toSchPseudofunctor.obj b))
    {topL : StackInGroupoids.Hom A B} {leftL : StackInGroupoids.Hom A C}
    {mid : StackInGroupoids.Hom B E} {botL : StackInGroupoids.Hom C E}
    {topR : StackInGroupoids.Hom B F}
    {right : StackInGroupoids.Hom F D}
    {botR : StackInGroupoids.Hom E D}
    {topO : StackInGroupoids.Hom A F}
    {botO : StackInGroupoids.Hom C D}
    (htop : topO = topL.vcomp topR) (hbot : botO = botL.vcomp botR)
    (hRight : IsTwoCartesian topR mid right botR)
    (hOuter : IsTwoCartesian topO leftL right botO)
    (cellL : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := A.toSchPseudofunctor) (G := E.toSchPseudofunctor))
      (topL.vcomp mid) (leftL.vcomp botL)) :
    IsTwoCartesian topL leftL mid botL := by
  subst htop hbot
  classical
  obtain ⟨⟨_, _, hE, P, k, l, β, hβ⟩, hP, hk, hl⟩ := hRight
  change P = B.toSchPseudofunctor at hP; subst P
  change HEq k topR at hk; change HEq l mid at hl
  cases eq_of_heq hk; cases eq_of_heq hl
  obtain ⟨⟨_, _, hC, Q, kO, lO, γ, hγ⟩, hQ, hkO, hlO⟩ := hOuter
  change Q = A.toSchPseudofunctor at hQ; subst Q
  change HEq kO (topL.vcomp topR) at hkO; change HEq lO leftL at hlO
  cases eq_of_heq hkO; cases eq_of_heq hlO
  refine ⟨{
    isGroupoidValued_source := fun T => StackInGroupoids.isGroupoid B T
    isGroupoidValued_target := hE
    isGroupoidValued_base := hC
    apex := A.toSchPseudofunctor
    fst := topL
    snd := leftL
    comm := cellL
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let t := LocallyDiscrete.mk b
  have : CategoryTheory.IsDiscrete (D.toSchPseudofunctor.obj t) := hD t
  let a := (topL.app t).toFunctor
  let u := (leftL.app t).toFunctor
  let p := (mid.app t).toFunctor
  let c := (botL.app t).toFunctor
  let d := (topR.app t).toFunctor
  let f := (right.app t).toFunctor
  let g := (botR.app t).toFunctor
  let αt : a ⋙ p ≅ u ⋙ c := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellL t)
  let βt : d ⋙ f ≅ p ⋙ g := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)
  let γt := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ t)
  change (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison a u p c αt).IsEquivalence
  have : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison d p f g βt).IsEquivalence := hβ b
  have hOuterEq :
      (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (a ⋙ d) u f (c ⋙ g) γt).IsEquivalence :=
    hγ b
  have hcell : γt = Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller a u p c αt d f g βt := by
    apply Iso.ext; ext x; exact Subsingleton.elim _ _
  rw [hcell] at hOuterEq
  exact (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
    a u p c αt d f g βt).1 hOuterEq


/-- A 2-fibre product of a composite `(h ≫ g)` against `f` forms a 2-Cartesian square over
`twoFibreProductStack f g` and `h`. -/
private theorem twoFibreProduct_baseChange_isTwoCartesian
    {X S A B : StackInGroupoids.{u}}
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : B.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor) :
    let hg : A.toSchPseudofunctor ⟶ S.toSchPseudofunctor := h ≫ g
    let eW' : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f hg ≫ f ≅
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f hg ≫ h) ≫ g :=
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f hg).trans (α_ _ _ _).symm
    let top : (twoFibreProductStack f hg).toSchPseudofunctor ⟶
        (twoFibreProductStack f g).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (K := TauCeti.Stack.twoFiberProduct.{u + 1, u} f hg) f g
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f hg)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f hg ≫ h) eW'
    IsTwoCartesian (A := twoFibreProductStack f hg) (B := twoFibreProductStack f g) (C := A) (D := B)
      top
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f hg)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) h := by
  intro hg eW' top
  let cell : top ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f hg ≫ h :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u}
      (K := TauCeti.Stack.twoFiberProduct.{u + 1, u} f hg) f g _ _ eW'
  refine ⟨{
    isGroupoidValued_source := (twoFibreProductStack f g).isGroupoid
    isGroupoidValued_target := B.isGroupoid
    isGroupoidValued_base := A.isGroupoid
    apex := (twoFibreProductStack f hg).toSchPseudofunctor
    fst := top
    snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f hg
    comm := cell
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let t := LocallyDiscrete.mk b
  have hcell_app : ∀ w, (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)).hom.app w = 𝟙 _ :=
    fun w => congrArg (fun m => m.toNatTrans.app w) (Pseudofunctor.StrongTrans.isoApp_hom cell t)
  refine
    { faithful := ⟨fun {x y} p q hpq => by
        apply CategoricalPullback.hom_ext
        · exact congrArg (fun k => k.fst.fst) hpq
        · exact congrArg (fun k => k.snd) hpq⟩
      full := ⟨fun {x y} k => by
        have hcell' : k.fst.snd = (h.app t).toFunctor.map k.snd := by
          have h1 : k.fst.snd ≫ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)).hom.app y =
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)).hom.app x ≫
                (h.app t).toFunctor.map k.snd := k.w
          have h2 : k.fst.snd ≫ 𝟙 _ = 𝟙 _ ≫ (h.app t).toFunctor.map k.snd :=
            (congrArg (k.fst.snd ≫ ·) (hcell_app y)).symm.trans
              (h1.trans (congrArg (· ≫ (h.app t).toFunctor.map k.snd) (hcell_app x)))
          exact (Category.comp_id _).symm.trans (h2.trans (Category.id_comp _))
        have hw : (f.app t).toFunctor.map k.fst.fst ≫ y.iso.hom =
            x.iso.hom ≫ (hg.app t).toFunctor.map k.snd := by
          have hk : (f.app t).toFunctor.map k.fst.fst ≫ (y.iso.hom ≫ 𝟙 _) =
              (x.iso.hom ≫ 𝟙 _) ≫ (g.app t).toFunctor.map k.fst.snd := k.fst.w
          have hk' : (f.app t).toFunctor.map k.fst.fst ≫ y.iso.hom =
              x.iso.hom ≫ (g.app t).toFunctor.map k.fst.snd :=
            (congrArg ((f.app t).toFunctor.map k.fst.fst ≫ ·) (Category.comp_id _)).symm.trans
              (hk.trans (congrArg (· ≫ (g.app t).toFunctor.map k.fst.snd) (Category.comp_id _)))
          exact hk'.trans (congrArg (x.iso.hom ≫ ·) (congrArg (g.app t).toFunctor.map hcell'))
        refine ⟨⟨k.fst.fst, k.snd, hw⟩, ?_⟩
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · rfl
          · exact hcell'.symm
        · rfl⟩
      essSurj := ⟨fun z => by
        let w : (twoFibreProductStack f hg).toSchPseudofunctor.obj t :=
          ⟨z.fst.fst, z.snd, z.fst.iso ≪≫ (g.app t).toFunctor.mapIso z.iso⟩
        refine ⟨w, ⟨CategoricalPullback.mkIso
          (CategoricalPullback.mkIso (Iso.refl _) z.iso.symm (by
            have hfw : ((top.app t).toFunctor.obj w).iso.hom =
                z.fst.iso.hom ≫ (g.app t).toFunctor.map z.iso.hom :=
              Category.comp_id _
            have hL : (f.app t).toFunctor.map (𝟙 z.fst.fst) ≫ z.fst.iso.hom = z.fst.iso.hom :=
              (congrArg (· ≫ z.fst.iso.hom)
                (CategoryTheory.Functor.map_id (f.app t).toFunctor z.fst.fst)).trans
                (Category.id_comp _)
            have hR : ((top.app t).toFunctor.obj w).iso.hom ≫ (g.app t).toFunctor.map z.iso.inv =
                z.fst.iso.hom :=
              (congrArg (· ≫ (g.app t).toFunctor.map z.iso.inv) hfw).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (z.fst.iso.hom ≫ ·)
                    (((CategoryTheory.Functor.map_comp (g.app t).toFunctor z.iso.hom z.iso.inv).symm).trans
                      ((congrArg (g.app t).toFunctor.map z.iso.hom_inv_id).trans
                        (CategoryTheory.Functor.map_id (g.app t).toFunctor _)))).trans
                    (Category.comp_id _)))
            exact hL.trans hR.symm))
          (Iso.refl _) (by
            have hL : z.iso.inv ≫ z.iso.hom = 𝟙 _ := z.iso.inv_hom_id
            have hR : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)).hom.app w ≫
                (h.app t).toFunctor.map (𝟙 z.snd) = 𝟙 _ :=
              (congrArg (· ≫ (h.app t).toFunctor.map (𝟙 z.snd)) (hcell_app w)).trans
                ((Category.id_comp _).trans (CategoryTheory.Functor.map_id (h.app t).toFunctor z.snd))
            exact hL.trans hR.symm)⟩⟩⟩ }

/-- Symmetric version: a 2-fibre product of `(h ≫ f)` against `g` forms a 2-Cartesian square over
`h` and `twoFibreProductStack f g`. -/
private theorem twoFibreProduct_baseChange_left_isTwoCartesian
    {A X S B : StackInGroupoids.{u}}
    (h : A.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : B.toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    let hf : A.toSchPseudofunctor ⟶ S.toSchPseudofunctor := h ≫ f
    let eW' : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} hf g ≫ h) ≫ f ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} hf g ≫ g :=
      (α_ _ _ _).trans (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} hf g)
    let bot : (twoFibreProductStack hf g).toSchPseudofunctor ⟶
        (twoFibreProductStack f g).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (K := TauCeti.Stack.twoFiberProduct.{u + 1, u} hf g) f g
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} hf g ≫ h)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} hf g) eW'
    IsTwoCartesian (A := twoFibreProductStack hf g) (B := A)
      (C := twoFibreProductStack f g) (D := X)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} hf g)
      bot h
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) := by
  intro hf eW' bot
  let cell : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} hf g ≫ h ≅
      bot ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u}
      (K := TauCeti.Stack.twoFiberProduct.{u + 1, u} hf g) f g _ _ eW').symm
  refine ⟨{
    isGroupoidValued_source := A.isGroupoid
    isGroupoidValued_target := X.isGroupoid
    isGroupoidValued_base := (twoFibreProductStack f g).isGroupoid
    apex := (twoFibreProductStack hf g).toSchPseudofunctor
    fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} hf g
    snd := bot
    comm := cell
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let t := LocallyDiscrete.mk b
  have hcell_app : ∀ w, (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)).hom.app w = 𝟙 _ :=
    fun w => congrArg (fun m => m.toNatTrans.app w) (Pseudofunctor.StrongTrans.isoApp_hom cell t)
  refine
    { faithful := ⟨fun {x y} p q hpq => by
        apply CategoricalPullback.hom_ext
        · exact congrArg (fun k => k.fst) hpq
        · exact congrArg (fun k => k.snd.snd) hpq⟩
      full := ⟨fun {x y} k => by
        have hcell : (h.app t).toFunctor.map k.fst = k.snd.fst := by
          have h1 : (h.app t).toFunctor.map k.fst ≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)).hom.app y =
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)).hom.app x ≫ k.snd.fst := k.w
          have h2 : (h.app t).toFunctor.map k.fst ≫ 𝟙 _ = 𝟙 _ ≫ k.snd.fst :=
            (congrArg ((h.app t).toFunctor.map k.fst ≫ ·) (hcell_app y)).symm.trans
              (h1.trans (congrArg (· ≫ k.snd.fst) (hcell_app x)))
          exact (Category.comp_id _).symm.trans (h2.trans (Category.id_comp _))
        have hw : (hf.app t).toFunctor.map k.fst ≫ y.iso.hom =
            x.iso.hom ≫ (g.app t).toFunctor.map k.snd.snd := by
          have hk : (f.app t).toFunctor.map k.snd.fst ≫ (𝟙 _ ≫ y.iso.hom) =
              (𝟙 _ ≫ x.iso.hom) ≫ (g.app t).toFunctor.map k.snd.snd := k.snd.w
          have hk' : (f.app t).toFunctor.map k.snd.fst ≫ y.iso.hom =
              x.iso.hom ≫ (g.app t).toFunctor.map k.snd.snd :=
            (congrArg ((f.app t).toFunctor.map k.snd.fst ≫ ·) (Category.id_comp _)).symm.trans
              (hk.trans (congrArg (· ≫ (g.app t).toFunctor.map k.snd.snd) (Category.id_comp _)))
          exact (congrArg (· ≫ y.iso.hom) (congrArg (f.app t).toFunctor.map hcell)).trans hk'
        refine ⟨⟨k.fst, k.snd.snd, hw⟩, ?_⟩
        apply CategoricalPullback.hom_ext
        · rfl
        · apply CategoricalPullback.hom_ext
          · exact hcell
          · rfl⟩
      essSurj := ⟨fun z => by
        let w : (twoFibreProductStack hf g).toSchPseudofunctor.obj t :=
          ⟨z.fst, z.snd.snd, (f.app t).toFunctor.mapIso z.iso ≪≫ z.snd.iso⟩
        refine ⟨w, ⟨CategoricalPullback.mkIso
          (Iso.refl _)
          (CategoricalPullback.mkIso z.iso (Iso.refl _) (by
            have hfw : ((bot.app t).toFunctor.obj w).iso.hom =
                (f.app t).toFunctor.map z.iso.hom ≫ z.snd.iso.hom :=
              Category.id_comp _
            have hR : ((bot.app t).toFunctor.obj w).iso.hom ≫ (g.app t).toFunctor.map (𝟙 z.snd.snd) =
                (f.app t).toFunctor.map z.iso.hom ≫ z.snd.iso.hom :=
              (congrArg (· ≫ (g.app t).toFunctor.map (𝟙 z.snd.snd)) hfw).trans
                ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id (g.app t).toFunctor z.snd.snd)).trans
                  (Category.comp_id _))
            exact hR.symm))
          (by
            have hL : (h.app t).toFunctor.map (𝟙 z.fst) ≫ z.iso.hom = z.iso.hom :=
              (congrArg (· ≫ z.iso.hom) (CategoryTheory.Functor.map_id (h.app t).toFunctor z.fst)).trans
                (Category.id_comp _)
            have hR : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)).hom.app w ≫ z.iso.hom =
                z.iso.hom :=
              (congrArg (· ≫ z.iso.hom) (hcell_app w)).trans (Category.id_comp _)
            exact hL.trans hR.symm)⟩⟩⟩ }

/-- Cancel a fiberwise equivalence on the left of `IsRepresentableWith`. -/
private theorem isRepresentableWith_of_precomp_fiberwiseEquiv
    {P : BaseHomProperty.{u}} {A B C : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom A B) (he : e.IsFiberwiseEquiv)
    (g : StackInGroupoids.Hom B C)
    (h : IsRepresentableWith P (e.vcomp g)) :
    IsRepresentableWith P g := by
  refine ⟨B.isGroupoid, C.isGroupoid, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := h.2.2 T t
  let mapLeft (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback ((e.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (g.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun z => ⟨(e.app ⟨b⟩).toFunctor.obj z.fst, z.snd, z.iso⟩
      map := fun k => ⟨(e.app ⟨b⟩).toFunctor.map k.fst, k.snd, k.w⟩ }
  have hml_eq : ∀ b : Scheme.{u}ᵒᵖ, (mapLeft b).IsEquivalence := fun b => by
    have : (e.app ⟨b⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).1 he b.unop
    let E := (e.app ⟨b⟩).toFunctor.asEquivalence
    let invF : CategoricalPullback (g.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback ((e.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun z => ⟨E.inverse.obj z.fst, z.snd,
          (g.app ⟨b⟩).toFunctor.mapIso (E.counitIso.app z.fst) ≪≫ z.iso⟩
        map := fun {X Y} k => ⟨E.inverse.map k.fst, k.snd, by
          change (g.app ⟨b⟩).toFunctor.map (E.functor.map (E.inverse.map k.fst)) ≫
              ((g.app ⟨b⟩).toFunctor.map (E.counitIso.hom.app Y.fst) ≫ Y.iso.hom) =
            ((g.app ⟨b⟩).toFunctor.map (E.counitIso.hom.app X.fst) ≫ X.iso.hom) ≫
              (t.app ⟨b⟩).toFunctor.map k.snd
          have hnat : E.functor.map (E.inverse.map k.fst) ≫ E.counitIso.hom.app Y.fst =
              E.counitIso.hom.app X.fst ≫ k.fst := E.counitIso.hom.naturality k.fst
          rw [← Category.assoc, ← Functor.map_comp, hnat, Functor.map_comp,
            Category.assoc, k.w, ← Category.assoc]⟩ }
    exact (CategoryTheory.Equivalence.mk (mapLeft b) invF
      (NatIso.ofComponents (fun z => CategoricalPullback.mkIso
        (E.unitIso.app z.fst) (Iso.refl _) (by
          have htri : (g.app ⟨b⟩).toFunctor.map (E.functor.map (E.unitIso.hom.app z.fst)) ≫
              (g.app ⟨b⟩).toFunctor.map (E.counitIso.hom.app (E.functor.obj z.fst)) = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp]
            exact (congrArg (g.app ⟨b⟩).toFunctor.map (E.functor_unitIso_comp z.fst)).trans
              (CategoryTheory.Functor.map_id _ _)
          change (g.app ⟨b⟩).toFunctor.map (E.functor.map (E.unitIso.hom.app z.fst)) ≫
              ((g.app ⟨b⟩).toFunctor.map (E.counitIso.hom.app (E.functor.obj z.fst)) ≫ z.iso.hom) =
            z.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z.iso.hom) htri).trans
            ((Category.id_comp z.iso.hom).trans ((Category.comp_id z.iso.hom).symm.trans
              (congrArg (z.iso.hom ≫ ·) (CategoryTheory.Functor.map_id (t.app ⟨b⟩).toFunctor z.snd).symm))))))
        (fun k => by apply CategoricalPullback.hom_ext; exact E.unitIso.hom.naturality k.fst; simp [mapLeft, invF]))
      (NatIso.ofComponents (fun z => CategoricalPullback.mkIso
        (E.counitIso.app z.fst) (Iso.refl _) (by simp [mapLeft, invF]; rfl))
        (fun k => by apply CategoricalPullback.hom_ext; exact E.counitIso.hom.naturality k.fst; simp [mapLeft, invF]))).isEquivalence_functor
  have hml_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (e.vcomp g) t u ⋙ mapLeft b' ≅
        mapLeft b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u := fun {b b'} u =>
    NatIso.ofComponents
      (fun z => CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (e.naturality u.toLoc)).app z.fst)
        (Iso.refl _) (by
          have hv : ((e.vcomp g).naturality u.toLoc).hom.toNatTrans.app z.fst =
              (g.app ⟨b'⟩).toFunctor.map ((e.naturality u.toLoc).hom.toNatTrans.app z.fst) ≫
                (g.naturality u.toLoc).hom.toNatTrans.app ((e.app ⟨b⟩).toFunctor.obj z.fst) := by
            change (𝟙 _ ≫ (g.app ⟨b'⟩).toFunctor.map ((e.naturality u.toLoc).hom.toNatTrans.app z.fst) ≫
                𝟙 _ ≫ (g.naturality u.toLoc).hom.toNatTrans.app ((e.app ⟨b⟩).toFunctor.obj z.fst) ≫ 𝟙 _) = _
            simp only [Category.id_comp, Category.comp_id]
          change (g.app ⟨b'⟩).toFunctor.map ((e.naturality u.toLoc).hom.toNatTrans.app z.fst) ≫
              ((g.naturality u.toLoc).hom.toNatTrans.app ((e.app ⟨b⟩).toFunctor.obj z.fst) ≫
                (C.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app z.snd) =
            (((e.vcomp g).naturality u.toLoc).hom.toNatTrans.app z.fst ≫
              (C.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app z.snd) ≫
              (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
          have h1 : (g.app ⟨b'⟩).toFunctor.map ((e.naturality u.toLoc).hom.toNatTrans.app z.fst) ≫
              ((g.naturality u.toLoc).hom.toNatTrans.app ((e.app ⟨b⟩).toFunctor.obj z.fst) ≫
                (C.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app z.snd) =
              ((e.vcomp g).naturality u.toLoc).hom.toNatTrans.app z.fst ≫
                (C.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app z.snd :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hv.symm)
          exact h1.trans ((Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id (t.app ⟨b'⟩).toFunctor _).symm))))
      (fun k => by
        apply CategoricalPullback.hom_ext
        · exact (e.naturality u.toLoc).hom.toNatTrans.naturality k.fst
        · change ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map k.snd ≫ 𝟙 _ =
            𝟙 _ ≫ ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map k.snd
          simp only [Category.comp_id, Category.id_comp])
  let R' : SpaceRep g t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ mapLeft b
      isEquivalence := fun b =>
        haveI := R.isEquivalence b
        haveI := hml_eq b
        inferInstance
      naturality := fun u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (mapLeft _) ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv _) (hml_nat u) ≪≫
          (Functor.associator _ _ _).symm }
  refine ⟨R', ?_⟩
  have htoBase : R'.toBase = R.toBase := by ext b x; rfl
  rw [htoBase]
  exact hR

/-- A morphism `a : F ⟶ G` between algebraic spaces with `MorphismProperty.presheaf P a`
induces a stack morphism satisfying `IsRepresentableWith (HoldsViaSome P)`. -/
private theorem isRepresentableWith_of_presheaf
    {F G : AlgSpace.{u}} (a : F.obj ⟶ G.obj)
    {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    (ha : P.presheaf a) :
    IsRepresentableWith (HoldsViaSome P) (ofPresheafHom a) := by
  refine ⟨(ofAlgSpace F).isGroupoid, (ofAlgSpace G).isGroupoid, ?_⟩
  intro T t
  let t' : yoneda.obj T ⟶ G.obj := homOfStrongTrans t
  obtain ⟨W, p₂, p₁, hpb⟩ := ha.rep t'
  have hP : P p₂ := ha.property t' p₁ p₂ hpb
  have hW : Spaces.IsAlgebraicSpace (yoneda.obj W) := (AlgSpace.ofScheme.obj W).property
  obtain ⟨R, eR, htoBase⟩ := exists_spaceRep_toBase_eq (X := F) (Y := G) (m := ofPresheafHom a)
    (t := t) hW hpb
  refine ⟨R, ?_⟩
  have : MorphismProperty.ContainsIdentities (@Etale.{u}) := ⟨fun _ => inferInstance⟩
  have : MorphismProperty.ContainsIdentities (@Surjective.{u}) := ⟨fun _ => inferInstance⟩
  let idPres : EtalePresentation (yoneda.obj W) :=
    ⟨W, 𝟙 (yoneda.obj W),
      ⟨Stacks.CategoryTheory.MorphismProperty.presheaf_id @Etale (yoneda.obj W),
       Stacks.CategoryTheory.MorphismProperty.presheaf_id @Surjective (yoneda.obj W)⟩⟩
  have h1 : HoldsViaSome P (yoneda.map p₂) := ⟨idPres, by simpa [idPres] using hP⟩
  have h2 : HoldsViaSome P (eqToHom eR ≫ yoneda.map p₂) :=
    (holdsViaSome_comp_iso_iff_aux (eqToIso eR) (yoneda.map p₂)).2 h1
  rwa [← htoBase] at h2

/-- Weakening the scheme property inside `IsRepresentableWith (HoldsViaSome _)`. -/
private theorem isRepresentableWith_holdsViaSome_mono
    {F G : SchPseudofunctor.{u}} {m : F ⟶ G}
    {P Q : MorphismProperty Scheme.{u}}
    (hPQ : ∀ {X Y : Scheme.{u}} (g : X ⟶ Y), P g → Q g)
    (hm : IsRepresentableWith (HoldsViaSome P) m) :
    IsRepresentableWith (HoldsViaSome Q) m :=
  ⟨hm.1, hm.2.1, fun T t => by
    obtain ⟨R, ⟨π, hπ⟩⟩ := hm.2.2 T t
    exact ⟨R, ⟨π, hPQ _ hπ⟩⟩⟩

/-- Two `SpaceRep`s of the same cospan have isomorphic spaces over the base scheme. -/
private theorem spaceRep_iso_over_base
    {F G : SchPseudofunctor.{u}} {f : F ⟶ G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G}
    (R₁ R₂ : SpaceRep f t) :
    ∃ e : R₁.space ≅ R₂.space, e.hom ≫ R₂.toBase = R₁.toBase := by
  let hom : R₁.space ⟶ R₂.space :=
    { app := fun b => TypeCat.ofHom fun x => R₂.pointOf (R₁.objOf x)
      naturality := fun b b' u => by
        ext x
        show R₂.pointOf (R₁.objOf (R₁.space.map u x)) = R₂.space.map u (R₂.pointOf (R₁.objOf x))
        rw [← R₂.pointOf_restrict]
        exact R₂.pointOf_eq_iff.2 ⟨(R₁.naturality u).app ⟨⟨x⟩⟩⟩ }
  let inv : R₂.space ⟶ R₁.space :=
    { app := fun b => TypeCat.ofHom fun x => R₁.pointOf (R₂.objOf x)
      naturality := fun b b' u => by
        ext x
        show R₁.pointOf (R₂.objOf (R₂.space.map u x)) = R₁.space.map u (R₁.pointOf (R₂.objOf x))
        rw [← R₁.pointOf_restrict]
        exact R₁.pointOf_eq_iff.2 ⟨(R₂.naturality u).app ⟨⟨x⟩⟩⟩ }
  refine ⟨⟨hom, inv, ?_, ?_⟩, ?_⟩
  · ext b x
    show R₁.pointOf (R₂.objOf (R₂.pointOf (R₁.objOf x))) = x
    have he : Nonempty (R₂.objOf (R₂.pointOf (R₁.objOf x)) ≅ R₁.objOf x) :=
      R₂.pointOf_eq_iff.1 (R₂.pointOf_objOf _)
    exact (R₁.pointOf_eq_iff.2 he).trans (R₁.pointOf_objOf x)
  · ext b x
    show R₂.pointOf (R₁.objOf (R₁.pointOf (R₂.objOf x))) = x
    have he : Nonempty (R₁.objOf (R₁.pointOf (R₂.objOf x)) ≅ R₂.objOf x) :=
      R₁.pointOf_eq_iff.1 (R₁.pointOf_objOf _)
    exact (R₂.pointOf_eq_iff.2 he).trans (R₂.pointOf_objOf x)
  · ext b x
    show R₂.toBase.app b (R₂.pointOf (R₁.objOf x)) = R₁.toBase.app b x
    rw [R₂.toBase_pointOf, R₁.objOf_snd, objEquiv_schemePt]

/-- If `schemeStackMap g` is representable with `HoldsViaSome @Flat`, then `Flat g`. -/
private theorem flat_of_isRepresentableWith_schemeStackMap
    {X Y : Scheme.{u}} (g : X ⟶ Y)
    (hg : IsRepresentableWith (HoldsViaSome @Flat) (schemeStackMap g)) :
    Flat g := by
  obtain ⟨R, hR⟩ := hg.2.2 Y (𝟙 (schemeStack Y).toSchPseudofunctor)
  have hpb : IsPullback (𝟙 (yoneda.obj X)) (yoneda.map g) (yoneda.map g) (𝟙 (yoneda.obj Y)) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨R₀, eR₀, htoBase₀⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj X) (Y := AlgSpace.ofScheme.obj Y)
    (m := schemeStackMap g) (t := 𝟙 (schemeStack Y).toSchPseudofunctor)
    (AlgSpace.ofScheme.obj X).property hpb
  obtain ⟨eIso, heIso⟩ := spaceRep_iso_over_base R₀ R
  have hR₀ : HoldsViaSome @Flat R₀.toBase := by
    rw [← heIso]
    exact (holdsViaSome_comp_iso_iff_aux eIso R.toBase).2 hR
  rw [htoBase₀] at hR₀
  have hY : HoldsViaSome @Flat (yoneda.map g) :=
    (holdsViaSome_comp_iso_iff_aux (eqToIso eR₀) (yoneda.map g)).1 hR₀
  have hEv := (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl)))
    (AlgSpace.ofScheme.obj X).property (yoneda.map g)).1 hY
  have : MorphismProperty.ContainsIdentities (@Etale.{u}) := ⟨fun _ => inferInstance⟩
  have : MorphismProperty.ContainsIdentities (@Surjective.{u}) := ⟨fun _ => inferInstance⟩
  let idPres : EtalePresentation (yoneda.obj X) :=
    ⟨X, 𝟙 (yoneda.obj X),
      ⟨Stacks.CategoryTheory.MorphismProperty.presheaf_id @Etale (yoneda.obj X),
       Stacks.CategoryTheory.MorphismProperty.presheaf_id @Surjective (yoneda.obj X)⟩⟩
  have h := hEv idPres
  change Flat (yoneda.preimage (𝟙 (yoneda.obj X) ≫ yoneda.map g)) at h
  rw [Category.id_comp, Functor.preimage_map] at h
  exact h

/-- Pulling back the projection `(PS ×_S AV) → PS` along a morphism `PV' → AV` whose composite
to `S` is representable and flat produces a representable flat morphism `(PS ×_S AV) ×_{AV} PV' → PS`. -/
private theorem isRepresentableWith_baseChange_fst
    {S : StackInGroupoids.{u}} {PS AV PV' : Scheme.{u}}
    (pS : (schemeStack PS).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (π_AV : (schemeStack AV).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (fPV' : PV' ⟶ AV)
    (hπ_PV'_flat : IsRepresentableWith (HoldsViaSome @Flat)
      ((schemeStackMap fPV' : (schemeStack PV').toSchPseudofunctor ⟶ (schemeStack AV).toSchPseudofunctor) ≫ π_AV)) :
    let W_AV := twoFibreProductStack pS π_AV
    let sndAV : W_AV.toSchPseudofunctor ⟶ (schemeStack AV).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS π_AV
    let fPV'_st : (schemeStack PV').toSchPseudofunctor ⟶ (schemeStack AV).toSchPseudofunctor :=
      schemeStackMap fPV'
    let Q_PV' := twoFibreProductStack sndAV fPV'_st
    let q_to_PS : Q_PV'.toSchPseudofunctor ⟶ (schemeStack PS).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} sndAV fPV'_st ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS π_AV
    IsRepresentableWith (HoldsViaSome @Flat) q_to_PS := by
  intro W_AV sndAV fPV'_st Q_PV' q_to_PS
  let hg : (schemeStack PV').toSchPseudofunctor ⟶ S.toSchPseudofunctor := fPV'_st ≫ π_AV
  let W_PV' := twoFibreProductStack pS hg
  let eW' : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS hg ≫ pS ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS hg ≫ fPV'_st) ≫ π_AV :=
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} pS hg).trans
      (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS hg) fPV'_st π_AV).symm
  let topPV' : W_PV'.toSchPseudofunctor ⟶ W_AV.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (K := TauCeti.Stack.twoFiberProduct.{u + 1, u} pS hg) pS π_AV
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS hg)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS hg ≫ fPV'_st) eW'
  have hBasePV' := twoFibreProduct_baseChange_isTwoCartesian pS π_AV fPV'_st
  obtain ⟨cellPV', hEqPV'⟩ := hBasePV'.exists_lift_isEquivalence
  let E_PV' : W_PV'.toSchPseudofunctor ⟶ Q_PV'.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} sndAV fPV'_st
      topPV' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS hg) cellPV'
  have hE_PV'_eq : StackInGroupoids.Hom.IsFiberwiseEquiv (X := W_PV') (Y := Q_PV') E_PV' :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff (X := W_PV') (Y := Q_PV') E_PV').2 fun b =>
      hEqPV' (op b)
  have hfst_PV'_flat : IsRepresentableWith (HoldsViaSome @Flat)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS hg) :=
    twoFiberProductFst_isRepresentableWith_gen pS hg (schemeStack PS).isGroupoid
      (schemeStack PV').isGroupoid hπ_PV'_flat
  have hE_q_iso : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS hg ≅ E_PV' ≫ q_to_PS :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} pS π_AV
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS hg)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS hg ≫ fPV'_st) eW').symm.trans
    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} sndAV fPV'_st
        topPV' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS hg) cellPV').symm
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS π_AV)).trans
    (α_ E_PV' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} sndAV fPV'_st)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS π_AV)))
  exact isRepresentableWith_of_precomp_fiberwiseEquiv (A := W_PV') (B := Q_PV') (C := schemeStack PS)
    E_PV' hE_PV'_eq q_to_PS (isRepresentableWith_of_iso hE_q_iso hfst_PV'_flat)

/-- Flatness of the projection `TV' → PS` obtained by pulling back an étale chart `TV → PS ×_S AV`
along a scheme morphism `fPV' : PV' → AV` whose composite to `S` is representable and flat. -/
private theorem flat_pullback_over_base_atlas
    {S : StackInGroupoids.{u}} {PS AV PV' TV : Scheme.{u}}
    (pS : (schemeStack PS).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (π_AV : (schemeStack AV).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (fPV' : PV' ⟶ AV) (cV : TV ⟶ AV) (pV : TV ⟶ PS)
    (l_TV : (schemeStack TV).toSchPseudofunctor ⟶ (twoFibreProductStack pS π_AV).toSchPseudofunctor)
    (hl_TV_et : IsRepresentableWith (HoldsViaSome @Etale) l_TV)
    (heTV_fst : l_TV ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS π_AV ≅ schemeStackMap pV)
    (heTV_snd : l_TV ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS π_AV ≅ schemeStackMap cV)
    (hπ_PV'_flat : IsRepresentableWith (HoldsViaSome @Flat)
      ((schemeStackMap fPV' : (schemeStack PV').toSchPseudofunctor ⟶ (schemeStack AV).toSchPseudofunctor) ≫ π_AV)) :
    Flat (pullback.snd fPV' cV ≫ pV) := by
  have hEtFlatComp : ∀ {A B C : Scheme.{u}} (k : A ⟶ B) (l : B ⟶ C), Etale k → Flat l → Flat (k ≫ l) := by
    intro A B C k l hk hl
    have : Etale k := hk; have : Flat l := hl; infer_instance
  have hDiscreteScheme : ∀ (T : Scheme.{u}) (b : LocallyDiscrete Scheme.{u}ᵒᵖ),
      CategoryTheory.IsDiscrete ((schemeStack T).toSchPseudofunctor.obj b) := fun T b => by
    rw [schemeStack_toSchPseudofunctor]; infer_instance
  let W_AV := twoFibreProductStack pS π_AV
  let sndAV : W_AV.toSchPseudofunctor ⟶ (schemeStack AV).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS π_AV
  let fstAV : W_AV.toSchPseudofunctor ⟶ (schemeStack PS).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS π_AV
  let fPV'_st : (schemeStack PV').toSchPseudofunctor ⟶ (schemeStack AV).toSchPseudofunctor :=
    schemeStackMap fPV'
  let cV_st : (schemeStack TV).toSchPseudofunctor ⟶ (schemeStack AV).toSchPseudofunctor :=
    schemeStackMap cV
  let pV_st : (schemeStack TV).toSchPseudofunctor ⟶ (schemeStack PS).toSchPseudofunctor :=
    schemeStackMap pV
  let TV' : Scheme.{u} := pullback fPV' cV
  let qV : TV' ⟶ TV := pullback.snd fPV' cV
  let fstTV' : TV' ⟶ PV' := pullback.fst fPV' cV
  let qV_st : (schemeStack TV').toSchPseudofunctor ⟶ (schemeStack TV).toSchPseudofunctor :=
    schemeStackMap qV
  let fstTV'_st : (schemeStack TV').toSchPseudofunctor ⟶ (schemeStack PV').toSchPseudofunctor :=
    schemeStackMap fstTV'
  let Q_PV' := twoFibreProductStack sndAV fPV'_st
  have hpb_st : qV_st ≫ cV_st = fstTV'_st ≫ fPV'_st := by
    change (schemeStackMap qV).vcomp (schemeStackMap cV) =
      (schemeStackMap fstTV').vcomp (schemeStackMap fPV')
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, pullback.condition]
  have heTV_snd' : l_TV ≫ sndAV ≅ cV_st := heTV_snd
  have heTV_fst' : l_TV ≫ fstAV ≅ pV_st := heTV_fst
  let eQ : (qV_st ≫ l_TV) ≫ sndAV ≅ fstTV'_st ≫ fPV'_st :=
    (α_ qV_st l_TV sndAV).trans
    ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qV_st heTV_snd').trans
      (eqToIso hpb_st))
  let lift_Q : (schemeStack TV').toSchPseudofunctor ⟶ Q_PV'.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} sndAV fPV'_st (qV_st ≫ l_TV) fstTV'_st eQ
  let fstQ : Q_PV'.toSchPseudofunctor ⟶ W_AV.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} sndAV fPV'_st
  let sndQ : Q_PV'.toSchPseudofunctor ⟶ (schemeStack PV').toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sndAV fPV'_st
  have hRightQ : IsTwoCartesian (A := Q_PV') (B := schemeStack PV') (C := W_AV) (D := schemeStack AV)
      sndQ fstQ fPV'_st sndAV :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian sndAV fPV'_st)
  have hOuterQ : IsTwoCartesian (A := schemeStack TV') (B := schemeStack PV')
      (C := schemeStack TV) (D := schemeStack AV)
      (lift_Q ≫ sndQ) qV_st fPV'_st (l_TV ≫ sndAV) :=
    isTwoCartesian_of_iso_top_bot
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} sndAV fPV'_st (qV_st ≫ l_TV) fstTV'_st eQ).symm
      heTV_snd'.symm
      (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback fPV' cV))
  have hTopQ : IsTwoCartesian (A := schemeStack TV') (B := Q_PV') (C := schemeStack TV) (D := W_AV)
      lift_Q qV_st fstQ l_TV :=
    isTwoCartesian_paste_cancel_discrete (hDiscreteScheme AV) rfl rfl hRightQ hOuterQ
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} sndAV fPV'_st (qV_st ≫ l_TV) fstTV'_st eQ)
  have hlift_Q_et : IsRepresentableWith (HoldsViaSome @Etale) lift_Q :=
    isRepresentableWith_fst_of_isTwoCartesian hTopQ hl_TV_et
  let q_to_PS : Q_PV'.toSchPseudofunctor ⟶ (schemeStack PS).toSchPseudofunctor := fstQ ≫ fstAV
  have hq_to_PS_flat : IsRepresentableWith (HoldsViaSome @Flat) q_to_PS :=
    isRepresentableWith_baseChange_fst pS π_AV fPV' hπ_PV'_flat
  have hcomp_flat : IsRepresentableWith (HoldsViaSome @Flat) (lift_Q ≫ q_to_PS) :=
    compositionRepresentable_of_comp hEtFlatComp lift_Q q_to_PS hlift_Q_et hq_to_PS_flat
  have hlift_PS_iso : lift_Q ≫ q_to_PS ≅ schemeStackMap (qV ≫ pV) :=
    (α_ lift_Q fstQ fstAV).symm.trans
    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} sndAV fPV'_st (qV_st ≫ l_TV) fstTV'_st eQ)
      fstAV).trans
    ((α_ qV_st l_TV fstAV).trans
    ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qV_st heTV_fst').trans
      (eqToIso (schemeStackMap_comp_eq qV pV).symm))))
  exact flat_of_isRepresentableWith_schemeStackMap (qV ≫ pV)
    (isRepresentableWith_of_iso hlift_PS_iso hcomp_flat)

/-- Build the scheme diagram `(PS, AX, TV, TV', TU_tilde)` over `PV' → AV ← PU` from the stack
flatness and étaleness hypotheses. -/
private theorem exists_flat_etale_scheme_cover_of_flatCharts
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {U₀ V₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (q : V'₀ ⟶ V₀)
    (π : (ofAlgSpace V₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (π' : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hπ : IsRepresentableWith (HoldsViaSome @Flat) π)
    (hπ' : IsRepresentableWith (HoldsViaSome @Flat) π')
    (hq : Nonempty (SpaceMap q ≫ π ≅ π'))
    (r : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (twoFibreProductStack f π).toSchPseudofunctor)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hrSnd : Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅ SpaceMap d))
    {AV PU PV' : Scheme.{u}}
    (aV : yoneda.obj AV ⟶ V₀.obj) (haV : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aV)
    (aPU : yoneda.obj PU ⟶ pullback d.hom aV) (haPU : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aPU)
    (aPV' : yoneda.obj PV' ⟶ pullback q.hom aV) (haPV' : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aPV') :
    let fPV' : PV' ⟶ AV := yoneda.preimage (aPV' ≫ pullback.snd q.hom aV)
    let fPU : PU ⟶ AV := yoneda.preimage (aPU ≫ pullback.snd d.hom aV)
    ∃ (PS AX TV TV' TU_tilde : Scheme.{u})
      (pV : TV ⟶ PS) (pX : AX ⟶ PS)
      (cV : TV ⟶ AV) (qV : TV' ⟶ TV)
      (aV' : TV' ⟶ pullback fPV' cV)
      (aU : TU_tilde ⟶ pullback fPU cV)
      (rU : TU_tilde ⟶ pullback pX pV),
      Flat pV ∧ Flat (qV ≫ pV) ∧ Flat rU ∧
      Flat cV ∧ Surjective cV ∧
      Flat aV' ∧ Surjective aV' ∧
      Flat aU ∧ Surjective aU ∧
      aV' ≫ pullback.snd fPV' cV = qV ∧
      aU ≫ pullback.snd fPU cV = rU ≫ pullback.snd pX pV := by
  intro fPV' fPU
  have hEtFlat : ∀ {A B : Scheme.{u}} (k : A ⟶ B), Etale k → Flat k := fun k hk =>
    @Stacks.AlgebraicGeometry.flat_of_etale _ _ k hk
  have hEtFlatComp : ∀ {A B C : Scheme.{u}} (k : A ⟶ B) (l : B ⟶ C),
      Etale k → Flat l → Flat (k ≫ l) := fun k l hk hl => by
    have : Flat k := hEtFlat k hk; have : Flat l := hl; infer_instance
  have hEtComp : ∀ {A B C : Scheme.{u}} (k : A ⟶ B) (l : B ⟶ C),
      Etale k → Etale l → Etale (k ≫ l) := fun k l hk hl => by
    have : Etale k := hk; have : Etale l := hl; infer_instance
  have hSurjComp : ∀ {A B C : Scheme.{u}} (k : A ⟶ B) (l : B ⟶ C),
      Surjective k → Surjective l → Surjective (k ≫ l) := fun k l hk hl => by
    have : Surjective k := hk; have : Surjective l := hl; infer_instance
  have hEtId : ∀ T : Scheme.{u}, HoldsViaSome @Etale (𝟙 (yoneda.obj T)) := fun T => by
    have : MorphismProperty.ContainsIdentities (@Etale.{u}) := ⟨fun _ => inferInstance⟩
    have : MorphismProperty.ContainsIdentities (@Surjective.{u}) := ⟨fun _ => inferInstance⟩
    refine ⟨⟨T, 𝟙 (yoneda.obj T),
      ⟨Stacks.CategoryTheory.MorphismProperty.presheaf_id @Etale (yoneda.obj T),
       Stacks.CategoryTheory.MorphismProperty.presheaf_id @Surjective (yoneda.obj T)⟩⟩, ?_⟩
    simpa using (inferInstance : Etale (𝟙 T))
  have hSurjId : ∀ T : Scheme.{u}, HoldsViaSome @Surjective (𝟙 (yoneda.obj T)) := fun T => by
    have : MorphismProperty.ContainsIdentities (@Etale.{u}) := ⟨fun _ => inferInstance⟩
    have : MorphismProperty.ContainsIdentities (@Surjective.{u}) := ⟨fun _ => inferInstance⟩
    refine ⟨⟨T, 𝟙 (yoneda.obj T),
      ⟨Stacks.CategoryTheory.MorphismProperty.presheaf_id @Etale (yoneda.obj T),
       Stacks.CategoryTheory.MorphismProperty.presheaf_id @Surjective (yoneda.obj T)⟩⟩, ?_⟩
    simpa using (inferInstance : Surjective (𝟙 T))
  have hDiscreteScheme : ∀ (T : Scheme.{u}) (b : LocallyDiscrete Scheme.{u}ᵒᵖ),
      CategoryTheory.IsDiscrete ((schemeStack T).toSchPseudofunctor.obj b) := fun T b => by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have hDiscreteSpace : ∀ (Y : AlgSpace.{u}) (b : LocallyDiscrete Scheme.{u}ᵒᵖ),
      CategoryTheory.IsDiscrete ((ofAlgSpace Y).toSchPseudofunctor.obj b) :=
    fun _ _ => inferInstance
  have : (MorphismProperty.presheaf (@Etale.{u})).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange (@Etale.{u})
  have : (MorphismProperty.presheaf (@Etale.{u})).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (@Etale.{u})
  -- Atlases of `S` and `X`.
  obtain ⟨atlasS⟩ := hS.nonempty_smoothAtlas
  let PS : Scheme.{u} := atlasS.U
  let pS : StackInGroupoids.Hom (schemeStack PS) S := atlasS.map
  have hpS_sm : IsRepresentableWith (HoldsViaSome @Smooth) pS := atlasS.isSmooth
  have hpS_surj : IsRepresentableWith (HoldsViaSome @Surjective) pS := atlasS.isSurjective
  obtain ⟨UX, pX_st, hpX_et, hpX_surj⟩ := hX.exists_etale_atlas
  obtain ⟨hqIso⟩ := hq
  obtain ⟨hrSndIso⟩ := hrSnd
  -- Step 1: Build `TV` from `R_AV : SpaceRep pS π_AV`.
  let aV_st : StackInGroupoids.Hom (schemeStack AV) (ofAlgSpace V₀) := ofPresheafHom aV
  have haV_et : IsRepresentableWith (HoldsViaSome @Etale) aV_st :=
    isRepresentableWith_of_presheaf (F := AlgSpace.ofScheme.obj AV) (G := V₀) aV haV.etale
  let π_AV : StackInGroupoids.Hom (schemeStack AV) S := aV_st.vcomp π
  have hπ_AV_flat : IsRepresentableWith (HoldsViaSome @Flat) π_AV :=
    compositionRepresentable_of_comp hEtFlatComp aV_st π haV_et hπ
  obtain ⟨R_AV, hR_AV_sm⟩ := hpS_sm.2.2 AV π_AV
  have hR_AV_surj : HoldsViaSome @Surjective R_AV.toBase := by
    obtain ⟨R', hR'⟩ := hpS_surj.2.2 AV π_AV
    obtain ⟨e, he⟩ := spaceRep_iso_over_base R_AV R'
    rw [← he]
    exact (holdsViaSome_comp_iso_iff_aux e R'.toBase).2 hR'
  have hR_AV_flat_src : HoldsViaSome @Flat R_AV.toSource := by
    obtain ⟨R', hR'⟩ := hπ_AV_flat.2.2 PS pS
    obtain ⟨e, he, -⟩ := spaceRepSwapIso S.isGroupoid R_AV R'
    rw [← he]
    exact (holdsViaSome_comp_iso_iff_aux e R'.toBase).2 hR'
  obtain ⟨TV, eTV, heTV⟩ := R_AV.isAlgebraicSpace.exists_etaleAtlas
  let π_TV : EtalePresentation R_AV.space := ⟨TV, eTV, heTV⟩
  let cV : TV ⟶ AV := yoneda.preimage (eTV ≫ R_AV.toBase)
  let pV : TV ⟶ PS := yoneda.preimage (eTV ≫ R_AV.toSource)
  have hcV_sm : Smooth cV :=
    (holdsViaSome_iff_holdsViaEvery (Or.inl rfl) R_AV.isAlgebraicSpace R_AV.toBase).1 hR_AV_sm π_TV
  have hcV_flat : Flat cV := by have : Smooth cV := hcV_sm; infer_instance
  have hcV_surj : Surjective cV :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) R_AV.isAlgebraicSpace R_AV.toBase).1
      hR_AV_surj π_TV
  have hpV_flat : Flat pV :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl))) R_AV.isAlgebraicSpace
      R_AV.toSource).1 hR_AV_flat_src π_TV
  let R_AV_sp : AlgSpace.{u} := ⟨R_AV.space, R_AV.isAlgebraicSpace⟩
  let W_AV := twoFibreProductStack pS π_AV
  let l_TV : (schemeStack TV).toSchPseudofunctor ⟶ W_AV.toSchPseudofunctor :=
    (ofPresheafHom eTV).vcomp R_AV.bicategoricalEquivalence.hom
  let sndAV : W_AV.toSchPseudofunctor ⟶ (schemeStack AV).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS π_AV
  have hl_TV_et : IsRepresentableWith (HoldsViaSome @Etale) l_TV := by
    have heTV_rep : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom eTV) :=
      isRepresentableWith_of_presheaf (F := AlgSpace.ofScheme.obj TV) (G := R_AV_sp) eTV heTV.etale
    exact (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale)
      R_AV.bicategoricalEquivalence (ofPresheafHom eTV)).1 heTV_rep
  have heTV_fst : l_TV ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS π_AV ≅
      schemeStackMap pV :=
    (α_ _ _ _).trans
      ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (ofPresheafHom eTV)
        R_AV.bicategoricalEquivalenceToSource).trans
      ((Pseudofunctor.ofPresheafMapComp eTV R_AV.toSource).symm.trans
        (eqToIso (congrArg Pseudofunctor.ofPresheafMap (Functor.map_preimage yoneda _).symm))))
  have heTV_snd : l_TV ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pS π_AV ≅
      schemeStackMap cV :=
    (α_ _ _ _).trans
      ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (ofPresheafHom eTV)
        R_AV.bicategoricalEquivalenceToBase).trans
      ((Pseudofunctor.ofPresheafMapComp eTV R_AV.toBase).symm.trans
        (eqToIso (congrArg Pseudofunctor.ofPresheafMap (Functor.map_preimage yoneda _).symm))))
  let e_TV :=
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) heTV_fst.symm pS).trans
      ((α_ _ _ _).trans
      ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) l_TV
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} pS π_AV)).trans
      ((α_ _ _ _).symm.trans
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) heTV_snd π_AV))))
  -- Step 2: Build `TV' := pullback fPV' cV` and prove `Flat (qV ≫ pV)`.
  let TV' : Scheme.{u} := pullback fPV' cV
  let qV : TV' ⟶ TV := pullback.snd fPV' cV
  let aV' : TV' ⟶ pullback fPV' cV := 𝟙 TV'
  have hπ_PV'_flat : IsRepresentableWith (HoldsViaSome @Flat)
      ((schemeStackMap fPV').vcomp π_AV) := by
    have haPV'_pb : MorphismProperty.presheaf @Etale (aPV' ≫ pullback.fst q.hom aV) :=
      MorphismProperty.comp_mem _ aPV' (pullback.fst q.hom aV) haPV'.etale
        (MorphismProperty.pullback_fst q.hom aV haV.etale)
    have haPV'_st : IsRepresentableWith (HoldsViaSome @Etale)
        (ofPresheafHom (aPV' ≫ pullback.fst q.hom aV)) :=
      isRepresentableWith_of_presheaf (F := AlgSpace.ofScheme.obj PV') (G := V'₀) _ haPV'_pb
    have hcomp1 : IsRepresentableWith (HoldsViaSome @Flat)
        ((ofPresheafHom (aPV' ≫ pullback.fst q.hom aV)).vcomp π') :=
      compositionRepresentable_of_comp hEtFlatComp _ π' haPV'_st hπ'
    have hcomm_p : (aPV' ≫ pullback.fst q.hom aV) ≫ q.hom = yoneda.map fPV' ≫ aV := by
      rw [Category.assoc, pullback.condition, ← Category.assoc aPV']
      exact congrArg (· ≫ aV) (Functor.map_preimage yoneda _).symm
    let ePV' : (ofPresheafHom (aPV' ≫ pullback.fst q.hom aV) :
        (schemeStack PV').toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor) ≫ π' ≅
        (schemeStackMap fPV' : (schemeStack PV').toSchPseudofunctor ⟶ (schemeStack AV).toSchPseudofunctor) ≫ π_AV :=
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ hqIso.symm).trans
        ((α_ _ _ _).symm.trans
        ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          ((Pseudofunctor.ofPresheafMapComp _ q.hom).symm.trans
            ((eqToIso (congrArg (ofPresheafHom (C := Scheme.{u})) hcomm_p)).trans
              (Pseudofunctor.ofPresheafMapComp (yoneda.map fPV') aV))) π).trans
        (α_ _ _ _)))
    exact isRepresentableWith_of_iso ePV' hcomp1
  have hqVpV_flat : Flat (qV ≫ pV) :=
    flat_pullback_over_base_atlas pS π_AV fPV' cV pV l_TV hl_TV_et heTV_fst heTV_snd hπ_PV'_flat
  -- Step 3: Build `AX`, `P_XV := pullback pX pV`, `Z_TV_alt := (X ×_S PS) ×_{PS} TV`, and `μ_XV`.
  obtain ⟨R_XS, _⟩ := hpS_sm.2.2 UX (pX_st.vcomp f)
  obtain ⟨AX, eAX, heAX⟩ := R_XS.isAlgebraicSpace.exists_etaleAtlas
  let pX : AX ⟶ PS := yoneda.preimage (eAX ≫ R_XS.toSource)
  let ax_UX : AX ⟶ UX := yoneda.preimage (eAX ≫ R_XS.toBase)
  let R_XS_sp : AlgSpace.{u} := ⟨R_XS.space, R_XS.isAlgebraicSpace⟩
  let W_UX_R := twoFibreProductStack pS (pX_st.vcomp f)
  let W_UX_L := twoFibreProductStack (pX_st.vcomp f) pS
  let W_XS := twoFibreProductStack f pS
  let l_AX : StackInGroupoids.Hom (schemeStack AX) W_UX_R :=
    (ofPresheafHom eAX).vcomp R_XS.bicategoricalEquivalence.hom
  have hl_AX_et : IsRepresentableWith (HoldsViaSome @Etale) l_AX :=
    (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale)
      R_XS.bicategoricalEquivalence (ofPresheafHom eAX)).1
      (isRepresentableWith_of_presheaf (F := AlgSpace.ofScheme.obj AX) (G := R_XS_sp) eAX heAX.etale)
  have hl_AX_surj : IsRepresentableWith (HoldsViaSome @Surjective) l_AX :=
    (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Surjective)
      R_XS.bicategoricalEquivalence (ofPresheafHom eAX)).1
      (isRepresentableWith_of_presheaf (F := AlgSpace.ofScheme.obj AX) (G := R_XS_sp) eAX heAX.surjective)
  have heAX_fst : l_AX ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pS (pX_st.vcomp f) ≅
      schemeStackMap pX :=
    (α_ _ _ _).trans
      ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (ofPresheafHom eAX)
        R_XS.bicategoricalEquivalenceToSource).trans
      ((Pseudofunctor.ofPresheafMapComp eAX R_XS.toSource).symm.trans
        (eqToIso (congrArg Pseudofunctor.ofPresheafMap (Functor.map_preimage yoneda _).symm))))
  let swUX : StackInGroupoids.Hom W_UX_R W_UX_L :=
    TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} pS (pX_st.vcomp f)
  have hswUX_eq : swUX.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff swUX).2 fun b =>
      TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} pS (pX_st.vcomp f) ⟨op b⟩
  let proj_UX : StackInGroupoids.Hom W_UX_L W_XS :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f pS
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (pX_st.vcomp f) pS ≫ pX_st)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (pX_st.vcomp f) pS)
      ((α_ _ _ _).trans (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (pX_st.vcomp f) pS))
  have hproj_UX_cart := twoFibreProduct_baseChange_left_isTwoCartesian pX_st f pS
  have hproj_UX_et : IsRepresentableWith (HoldsViaSome @Etale) proj_UX :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hproj_UX_cart) hpX_et
  have hproj_UX_surj : IsRepresentableWith (HoldsViaSome @Surjective) proj_UX :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hproj_UX_cart) hpX_surj
  let μ_AX : (schemeStack AX).toSchPseudofunctor ⟶ W_XS.toSchPseudofunctor :=
    (l_AX ≫ swUX) ≫ proj_UX
  have hμ_AX_et : IsRepresentableWith (HoldsViaSome @Etale) μ_AX :=
    compositionRepresentable_of_comp hEtComp (l_AX.vcomp swUX) proj_UX
      (compositionRepresentable_of_comp hEtComp l_AX swUX hl_AX_et
        (IsRepresentableWith.of_fiberwiseEquiv swUX hswUX_eq _ hEtId))
      hproj_UX_et
  have hμ_AX_surj : IsRepresentableWith (HoldsViaSome @Surjective) μ_AX :=
    compositionRepresentable_of_comp hSurjComp (l_AX.vcomp swUX) proj_UX
      (compositionRepresentable_of_comp hSurjComp l_AX swUX hl_AX_surj
        (IsRepresentableWith.of_fiberwiseEquiv swUX hswUX_eq _ hSurjId))
      hproj_UX_surj
  let sndXS : W_XS.toSchPseudofunctor ⟶ (schemeStack PS).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f pS
  have hμ_AX_snd : μ_AX ≫ sndXS ≅
      (schemeStackMap pX : (schemeStack AX).toSchPseudofunctor ⟶ (schemeStack PS).toSchPseudofunctor) :=
    (α_ _ _ _).trans
      ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (l_AX ≫ swUX)
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f pS _ _ _)).trans
      ((α_ _ _ _).trans
      ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) l_AX
        (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} pS (pX_st.vcomp f))).trans heAX_fst)))
  -- Target stack `Z_TV_alt := (X ×_S PS) ×_{PS} TV`.
  let Z_TV_alt := twoFibreProductStack sndXS (schemeStackMap pV)
  let fstAlt : StackInGroupoids.Hom Z_TV_alt W_XS :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} sndXS (schemeStackMap pV)
  let sndAlt : StackInGroupoids.Hom Z_TV_alt (schemeStack TV) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sndXS (schemeStackMap pV)
  let P_XV : Scheme.{u} := pullback pX pV
  have hpb_pxpv : CategoryStruct.comp (obj := SchPseudofunctor.{u})
        (schemeStackMap (pullback.fst pX pV)) (schemeStackMap pX) =
      CategoryStruct.comp (obj := SchPseudofunctor.{u})
        (schemeStackMap (pullback.snd pX pV)) (schemeStackMap pV) := by
    change (schemeStackMap (pullback.fst pX pV)).vcomp (schemeStackMap pX) =
      (schemeStackMap (pullback.snd pX pV)).vcomp (schemeStackMap pV)
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, pullback.condition]
  let e_PXV_PS : ((schemeStackMap (pullback.fst pX pV) : (schemeStack P_XV).toSchPseudofunctor ⟶ (schemeStack AX).toSchPseudofunctor) ≫ μ_AX) ≫ sndXS ≅
      (schemeStackMap (pullback.snd pX pV) : (schemeStack P_XV).toSchPseudofunctor ⟶ (schemeStack TV).toSchPseudofunctor) ≫
      (schemeStackMap pV : (schemeStack TV).toSchPseudofunctor ⟶ (schemeStack PS).toSchPseudofunctor) :=
    (α_ _ _ _).trans
    ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
      (schemeStackMap (pullback.fst pX pV) : (schemeStack P_XV).toSchPseudofunctor ⟶ (schemeStack AX).toSchPseudofunctor) hμ_AX_snd).trans
      (eqToIso hpb_pxpv))
  let μ_XV : StackInGroupoids.Hom (schemeStack P_XV) Z_TV_alt :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} sndXS
      (schemeStackMap pV : (schemeStack TV).toSchPseudofunctor ⟶ (schemeStack PS).toSchPseudofunctor)
      ((schemeStackMap (pullback.fst pX pV) : (schemeStack P_XV).toSchPseudofunctor ⟶ (schemeStack AX).toSchPseudofunctor) ≫ μ_AX)
      (schemeStackMap (pullback.snd pX pV) : (schemeStack P_XV).toSchPseudofunctor ⟶ (schemeStack TV).toSchPseudofunctor)
      e_PXV_PS
  have hTopPXV : IsTwoCartesian μ_XV (schemeStackMap (pullback.fst pX pV)) fstAlt μ_AX := by
    have hRightPXV : IsTwoCartesian sndAlt fstAlt (schemeStackMap pV) sndXS :=
      isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian sndXS (schemeStackMap pV))
    have hOuterPXV : IsTwoCartesian (μ_XV.vcomp sndAlt) (schemeStackMap (pullback.fst pX pV))
        (schemeStackMap pV) (μ_AX.vcomp sndXS) :=
      isTwoCartesian_of_iso_top_bot
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} sndXS (schemeStackMap pV) _ _ e_PXV_PS).symm
        hμ_AX_snd.symm
        (isTwoCartesian_swap (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback pX pV)))
    exact isTwoCartesian_paste_cancel_discrete (hDiscreteScheme PS) rfl rfl hRightPXV hOuterPXV
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} sndXS (schemeStackMap pV) _ _ e_PXV_PS)
  have hμ_XV_et : IsRepresentableWith (HoldsViaSome @Etale) μ_XV :=
    isRepresentableWith_fst_of_isTwoCartesian hTopPXV hμ_AX_et
  have hμ_XV_surj : IsRepresentableWith (HoldsViaSome @Surjective) μ_XV :=
    isRepresentableWith_fst_of_isTwoCartesian hTopPXV hμ_AX_surj
  -- Step 4: Build `T_U := pullback fPU cV` and `μ_U : schemeStack T_U ⟶ Z_TV_alt`.
  let T_U : Scheme.{u} := pullback fPU cV
  let P_U0 : AlgSpace.{u} :=
    ⟨pullback d.hom (yoneda.map cV ≫ aV),
      isAlgebraicSpace_pullback d.hom (yoneda.map cV ≫ aV)
        U₀.property (AlgSpace.ofScheme.obj TV).property V₀.property⟩
  let tU_U₀ : yoneda.obj T_U ⟶ U₀.obj :=
    yoneda.map (pullback.fst fPU cV) ≫ aPU ≫ pullback.fst d.hom aV
  have htU_d : tU_U₀ ≫ d.hom = yoneda.map (pullback.snd fPU cV) ≫ yoneda.map cV ≫ aV := by
    simp only [tU_U₀, Category.assoc]
    rw [pullback.condition, ← Category.assoc aPU,
      show aPU ≫ pullback.snd d.hom aV = yoneda.map fPU from (Functor.map_preimage yoneda _).symm,
      ← Category.assoc (yoneda.map (pullback.fst fPU cV)), ← Functor.map_comp,
      pullback.condition, Functor.map_comp, Category.assoc]
  let e_TU_PU0 : yoneda.obj T_U ⟶ P_U0.obj :=
    pullback.lift tU_U₀ (yoneda.map (pullback.snd fPU cV)) htU_d
  have he_TU_PU0_et : MorphismProperty.presheaf (@Etale.{u}) e_TU_PU0 := by
    let k_pb : P_U0.obj ⟶ pullback d.hom aV :=
      pullback.lift (pullback.fst d.hom (yoneda.map cV ≫ aV))
        (pullback.snd d.hom (yoneda.map cV ≫ aV) ≫ yoneda.map cV)
        (by rw [Category.assoc]; exact pullback.condition)
    have hsq : IsPullback (yoneda.map (pullback.fst fPU cV)) e_TU_PU0 aPU k_pb := by
      have hw : yoneda.map (pullback.fst fPU cV) ≫ aPU = e_TU_PU0 ≫ k_pb := by
        apply pullback.hom_ext
        · simp [e_TU_PU0, k_pb, tU_U₀]
        · simp only [e_TU_PU0, k_pb, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
          rw [show aPU ≫ pullback.snd d.hom aV = yoneda.map fPU from (Functor.map_preimage yoneda _).symm,
            ← Functor.map_comp, ← Functor.map_comp, pullback.condition]
      refine IsPullback.of_forall_isPullback_app fun W => ?_
      rw [Types.isPullback_iff]
      refine ⟨congrArg (fun φ => φ.app W) hw, ?_, ?_⟩
      · rintro x₁ x₂ ⟨h₁, h₂⟩
        apply pullback.hom_ext
        · exact h₁
        · have hsnd := congrArg (fun φ => φ.app W)
            (pullback.lift_snd tU_U₀ (yoneda.map (pullback.snd fPU cV)) htU_d)
          have h1' : (pullback.snd d.hom (yoneda.map cV ≫ aV)).app W (e_TU_PU0.app W x₁) =
              x₁ ≫ pullback.snd fPU cV := congrArg (fun fn => fn x₁) hsnd
          have h2' : (pullback.snd d.hom (yoneda.map cV ≫ aV)).app W (e_TU_PU0.app W x₂) =
              x₂ ≫ pullback.snd fPU cV := congrArg (fun fn => fn x₂) hsnd
          exact h1'.symm.trans ((congrArg ((pullback.snd d.hom (yoneda.map cV ≫ aV)).app W) h₂).trans h2')
      · intro p q hpq
        have hpq_snd : p ≫ fPU = (pullback.snd d.hom (yoneda.map cV ≫ aV)).app W q ≫ cV := by
          have := congrArg ((pullback.snd d.hom aV).app W) hpq
          have hL : (pullback.snd d.hom aV).app W (aPU.app W p) = p ≫ fPU := by
            have hmap : aPU ≫ pullback.snd d.hom aV = yoneda.map fPU := (Functor.map_preimage yoneda _).symm
            exact congrArg (fun φ => φ.app W p) hmap
          have hR : (pullback.snd d.hom aV).app W (k_pb.app W q) =
              (pullback.snd d.hom (yoneda.map cV ≫ aV)).app W q ≫ cV :=
            congrArg (fun φ => φ.app W q)
              (pullback.lift_snd (f := d.hom) (g := aV)
                (pullback.fst d.hom (yoneda.map cV ≫ aV))
                (pullback.snd d.hom (yoneda.map cV ≫ aV) ≫ yoneda.map cV)
                (by rw [Category.assoc]; exact pullback.condition))
          exact hL.symm.trans (this.trans hR)
        let l : W.unop ⟶ T_U := pullback.lift p ((pullback.snd d.hom (yoneda.map cV ≫ aV)).app W q) hpq_snd
        refine ⟨l, by change l ≫ pullback.fst fPU cV = p; exact pullback.lift_fst p _ hpq_snd, ?_⟩
        apply Types.ext_of_isPullback ((IsPullback.of_hasPullback d.hom (yoneda.map cV ≫ aV)).map
          ((evaluation _ _).obj W))
        · have h1 := congrArg ((pullback.fst d.hom aV).app W) hpq
          have hL : (pullback.fst d.hom (yoneda.map cV ≫ aV)).app W (e_TU_PU0.app W l) =
              (pullback.fst d.hom aV).app W (aPU.app W p) := by
            have h1' : (pullback.fst d.hom (yoneda.map cV ≫ aV)).app W (e_TU_PU0.app W l) =
                tU_U₀.app W l :=
              congrArg (fun φ => φ.app W l)
                (pullback.lift_fst tU_U₀ (yoneda.map (pullback.snd fPU cV)) htU_d)
            have hl_fst : l ≫ pullback.fst fPU cV = p := pullback.lift_fst p _ hpq_snd
            rw [h1']
            change (pullback.fst d.hom aV).app W (aPU.app W (l ≫ pullback.fst fPU cV)) = _
            rw [hl_fst]
          have hR : (pullback.fst d.hom aV).app W (k_pb.app W q) =
              (pullback.fst d.hom (yoneda.map cV ≫ aV)).app W q :=
            congrArg (fun φ => φ.app W q) (pullback.lift_fst (pullback.fst d.hom (yoneda.map cV ≫ aV))
              (pullback.snd d.hom (yoneda.map cV ≫ aV) ≫ yoneda.map cV) _)
          exact hL.trans (h1.trans hR)
        · have h2' : (pullback.snd d.hom (yoneda.map cV ≫ aV)).app W (e_TU_PU0.app W l) =
              l ≫ pullback.snd fPU cV :=
            congrArg (fun φ => φ.app W l)
              (pullback.lift_snd tU_U₀ (yoneda.map (pullback.snd fPU cV)) htU_d)
          exact h2'.trans (pullback.lift_snd p _ hpq_snd)
    exact MorphismProperty.of_isPullback hsq haPU.etale
  have hTU_PU0_rep : IsRepresentableWith (HoldsViaSome @Etale)
      (ofPresheafHom e_TU_PU0 : StackInGroupoids.Hom (schemeStack T_U) (ofAlgSpace P_U0)) :=
    isRepresentableWith_of_presheaf (F := AlgSpace.ofScheme.obj T_U) (G := P_U0) e_TU_PU0 he_TU_PU0_et
  let W_XV0 := twoFibreProductStack f π
  let sndXV0 : StackInGroupoids.Hom W_XV0 (ofAlgSpace V₀) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π
  let tv_to_V0 : StackInGroupoids.Hom (schemeStack TV) (ofAlgSpace V₀) :=
    ofPresheafHom (yoneda.map cV ≫ aV)
  let Z_TV_V0 := twoFibreProductStack sndXV0 tv_to_V0
  let fstV0 : StackInGroupoids.Hom Z_TV_V0 W_XV0 :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} sndXV0 tv_to_V0
  let sndV0 : StackInGroupoids.Hom Z_TV_V0 (schemeStack TV) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sndXV0 tv_to_V0
  let e_PU0_V0 : (ofPresheafHom (pullback.fst d.hom (yoneda.map cV ≫ aV)) ≫ r) ≫ sndXV0 ≅
      ofPresheafHom (pullback.snd d.hom (yoneda.map cV ≫ aV)) ≫ tv_to_V0 :=
    (α_ _ _ _).trans
    ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ hrSndIso).trans
    ((Pseudofunctor.ofPresheafMapComp _ d.hom).symm.trans
    ((eqToIso (congrArg (ofPresheafHom (C := Scheme.{u})) pullback.condition)).trans
    (Pseudofunctor.ofPresheafMapComp _ (yoneda.map cV ≫ aV)))))
  let lift_PU0 : StackInGroupoids.Hom (ofAlgSpace P_U0) Z_TV_V0 :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} sndXV0 tv_to_V0
      (ofPresheafHom (pullback.fst d.hom (yoneda.map cV ≫ aV)) ≫ r)
      (ofPresheafHom (pullback.snd d.hom (yoneda.map cV ≫ aV))) e_PU0_V0
  have hlift_PU0_et : IsRepresentableWith (HoldsViaSome @Etale) lift_PU0 := by
    let fstPU0 : StackInGroupoids.Hom (ofAlgSpace P_U0) (ofAlgSpace U₀) :=
      ofPresheafHom (pullback.fst d.hom (yoneda.map cV ≫ aV))
    have hRightV0 : IsTwoCartesian sndV0 fstV0 tv_to_V0 sndXV0 :=
      isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian sndXV0 tv_to_V0)
    have hOuterV0 : IsTwoCartesian (lift_PU0.vcomp sndV0) fstPU0 tv_to_V0 (r.vcomp sndXV0) :=
      isTwoCartesian_of_iso_top_bot
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} sndXV0 tv_to_V0 _ _ e_PU0_V0).symm
        hrSndIso.symm
        (isTwoCartesian_swap (algSpacePullbackIsTwoCartesian (A := P_U0) (B := U₀)
          (C := AlgSpace.ofScheme.obj TV) (D := V₀) (IsPullback.of_hasPullback d.hom (yoneda.map cV ≫ aV))))
    have hTopV0 : IsTwoCartesian lift_PU0 fstPU0 fstV0 r :=
      isTwoCartesian_paste_cancel_discrete (hDiscreteSpace V₀) rfl rfl hRightV0 hOuterV0
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} sndXV0 tv_to_V0 _ _ e_PU0_V0)
    exact isRepresentableWith_fst_of_isTwoCartesian hTopV0 hr
  -- Fiberwise equivalence `E_mid : Z_TV_V0 ⟶ Z_TV_alt` preserving `snd` to `schemeStack TV`.
  let e_TV_V0 :=
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (Pseudofunctor.ofPresheafMapComp (yoneda.map cV) aV) π).trans
    ((α_ _ _ _).trans e_TV.symm)
  let e_mid_S : (fstV0 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π) ≫ f ≅
      (sndV0 ≫ schemeStackMap pV) ≫ pS :=
    (α_ _ _ _).trans
    ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) fstV0
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f π)).trans
    ((α_ _ _ _).symm.trans
    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} sndXV0 tv_to_V0) π).trans
    ((α_ _ _ _).trans
    ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) sndV0 e_TV_V0).trans
    (α_ _ _ _).symm)))))
  let mid_to_XS : StackInGroupoids.Hom Z_TV_V0 W_XS :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f pS
      (fstV0 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π)
      (sndV0 ≫ schemeStackMap pV) e_mid_S
  let E_mid : StackInGroupoids.Hom Z_TV_V0 Z_TV_alt :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} sndXS (schemeStackMap pV)
      mid_to_XS sndV0
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f pS _ _ e_mid_S)
  have hE_mid_eq : E_mid.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro b
    let t := LocallyDiscrete.mk (op b)
    have : CategoryTheory.IsDiscrete ((schemeStack PS).toSchPseudofunctor.obj t) :=
      hDiscreteScheme PS t
    have : CategoryTheory.IsDiscrete ((schemeStack TV).toSchPseudofunctor.obj t) :=
      hDiscreteScheme TV t
    have : CategoryTheory.IsDiscrete ((ofAlgSpace V₀).toSchPseudofunctor.obj t) :=
      hDiscreteSpace V₀ t
    let eTVt := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_TV_V0 t)
    have hE_mid_iso : ∀ z : Z_TV_V0.toSchPseudofunctor.obj t,
        ((E_mid.app t).toFunctor.obj z).fst.iso.hom =
          z.fst.iso.hom ≫ (π.app t).toFunctor.map z.iso.hom ≫ eTVt.hom.app z.snd := by
      intro z
      change (e_mid_S.hom.as.app t).toNatTrans.app z = _
      have heTV : eTVt.hom.app z.snd = (e_TV_V0.hom.as.app t).toNatTrans.app z.snd :=
        congrArg (fun m => m.toNatTrans.app z.snd) (Pseudofunctor.StrongTrans.isoApp_hom e_TV_V0 t)
      rw [heTV]
      change 𝟙 _ ≫ z.fst.iso.hom ≫ 𝟙 _ ≫ (π.app t).toFunctor.map z.iso.hom ≫ 𝟙 _ ≫
          (e_TV_V0.hom.as.app t).toNatTrans.app z.snd ≫ 𝟙 _ = _
      exact (Category.id_comp _).trans (congrArg (z.fst.iso.hom ≫ ·)
        ((Category.id_comp _).trans (congrArg ((π.app t).toFunctor.map z.iso.hom ≫ ·)
          ((Category.id_comp _).trans (Category.comp_id _)))))
    refine
      { faithful := ⟨fun {z₁ z₂} k₁ k₂ hk => by
          apply CategoricalPullback.hom_ext
          · apply CategoricalPullback.hom_ext
            · exact congrArg (fun m => m.fst.fst) hk
            · exact Subsingleton.elim _ _
          · exact congrArg (fun m => m.snd) hk⟩
        full := ⟨fun {z₁ z₂} k => by
          let ksnd : z₁.snd ⟶ z₂.snd := k.snd
          let hfst_snd : z₁.fst.snd ⟶ z₂.fst.snd :=
            z₁.iso.hom ≫ (tv_to_V0.app t).toFunctor.map ksnd ≫ z₂.iso.inv
          have hcomm : (f.app t).toFunctor.map k.fst.fst ≫ z₂.fst.iso.hom =
              z₁.fst.iso.hom ≫ (π.app t).toFunctor.map hfst_snd := by
            have hk : (f.app t).toFunctor.map k.fst.fst ≫
                ((E_mid.app t).toFunctor.obj z₂).fst.iso.hom =
              ((E_mid.app t).toFunctor.obj z₁).fst.iso.hom ≫
                (pS.app t).toFunctor.map k.fst.snd := k.fst.w
            have hnat : (π.app t).toFunctor.map ((tv_to_V0.app t).toFunctor.map ksnd) ≫
                eTVt.hom.app z₂.snd =
                eTVt.hom.app z₁.snd ≫ (pS.app t).toFunctor.map ((schemeStackMap pV |>.app t).toFunctor.map ksnd) :=
              eTVt.hom.naturality ksnd
            have hksnd : k.fst.snd = (schemeStackMap pV |>.app t).toFunctor.map ksnd :=
              Subsingleton.elim _ _
            have hk' : (f.app t).toFunctor.map k.fst.fst ≫
                (z₂.fst.iso.hom ≫ (π.app t).toFunctor.map z₂.iso.hom ≫ eTVt.hom.app z₂.snd) =
              (z₁.fst.iso.hom ≫ (π.app t).toFunctor.map z₁.iso.hom ≫ eTVt.hom.app z₁.snd) ≫
                (pS.app t).toFunctor.map ((schemeStackMap pV |>.app t).toFunctor.map ksnd) :=
              (congrArg ((f.app t).toFunctor.map k.fst.fst ≫ ·) (hE_mid_iso z₂).symm).trans
                (hk.trans ((congrArg (· ≫ (pS.app t).toFunctor.map k.fst.snd) (hE_mid_iso z₁)).trans
                  (congrArg (_ ≫ ·) (congrArg (pS.app t).toFunctor.map hksnd))))
            have hk'' : ((f.app t).toFunctor.map k.fst.fst ≫ z₂.fst.iso.hom ≫
                (π.app t).toFunctor.map z₂.iso.hom) ≫ eTVt.hom.app z₂.snd =
                (z₁.fst.iso.hom ≫ (π.app t).toFunctor.map z₁.iso.hom ≫
                  (π.app t).toFunctor.map ((tv_to_V0.app t).toFunctor.map ksnd)) ≫ eTVt.hom.app z₂.snd := by
              have h1 : (f.app t).toFunctor.map k.fst.fst ≫
                  z₂.fst.iso.hom ≫ (π.app t).toFunctor.map z₂.iso.hom ≫ eTVt.hom.app z₂.snd =
                  z₁.fst.iso.hom ≫ (π.app t).toFunctor.map z₁.iso.hom ≫
                    (eTVt.hom.app z₁.snd ≫
                      (pS.app t).toFunctor.map ((schemeStackMap pV |>.app t).toFunctor.map ksnd)) :=
                hk'.trans ((Category.assoc _ _ _).trans (congrArg (z₁.fst.iso.hom ≫ ·) (Category.assoc _ _ _)))
              have h2 := h1.trans (congrArg (z₁.fst.iso.hom ≫ ·)
                (congrArg ((π.app t).toFunctor.map z₁.iso.hom ≫ ·) hnat.symm))
              have hL := (Category.assoc ((f.app t).toFunctor.map k.fst.fst)
                (z₂.fst.iso.hom ≫ (π.app t).toFunctor.map z₂.iso.hom) (eTVt.hom.app z₂.snd)).trans
                (congrArg ((f.app t).toFunctor.map k.fst.fst ≫ ·)
                  (Category.assoc z₂.fst.iso.hom ((π.app t).toFunctor.map z₂.iso.hom) (eTVt.hom.app z₂.snd)))
              have hR := (Category.assoc z₁.fst.iso.hom
                ((π.app t).toFunctor.map z₁.iso.hom ≫
                  (π.app t).toFunctor.map ((tv_to_V0.app t).toFunctor.map ksnd)) (eTVt.hom.app z₂.snd)).trans
                (congrArg (z₁.fst.iso.hom ≫ ·)
                  (Category.assoc ((π.app t).toFunctor.map z₁.iso.hom)
                    ((π.app t).toFunctor.map ((tv_to_V0.app t).toFunctor.map ksnd)) (eTVt.hom.app z₂.snd)))
              exact hL.trans (h2.trans hR.symm)
            have hcancel := (cancel_mono (eTVt.hom.app z₂.snd)).mp hk''
            have hmul := congrArg (· ≫ (π.app t).toFunctor.map z₂.iso.inv) hcancel
            have hL2 : ((f.app t).toFunctor.map k.fst.fst ≫ z₂.fst.iso.hom ≫
                (π.app t).toFunctor.map z₂.iso.hom) ≫ (π.app t).toFunctor.map z₂.iso.inv =
                (f.app t).toFunctor.map k.fst.fst ≫ z₂.fst.iso.hom :=
              (Category.assoc _ _ _).trans (congrArg ((f.app t).toFunctor.map k.fst.fst ≫ ·)
                ((Category.assoc _ _ _).trans
                  ((congrArg (z₂.fst.iso.hom ≫ ·)
                    (((CategoryTheory.Functor.map_comp (π.app t).toFunctor z₂.iso.hom z₂.iso.inv).symm).trans
                      ((congrArg (π.app t).toFunctor.map z₂.iso.hom_inv_id).trans
                        (CategoryTheory.Functor.map_id (π.app t).toFunctor _)))).trans
                    (Category.comp_id _))))
            have hR2 : (z₁.fst.iso.hom ≫ (π.app t).toFunctor.map z₁.iso.hom ≫
                (π.app t).toFunctor.map ((tv_to_V0.app t).toFunctor.map ksnd)) ≫
                (π.app t).toFunctor.map z₂.iso.inv =
                z₁.fst.iso.hom ≫ (π.app t).toFunctor.map hfst_snd :=
              (Category.assoc _ _ _).trans (congrArg (z₁.fst.iso.hom ≫ ·)
                ((Category.assoc _ _ _).trans
                  ((congrArg ((π.app t).toFunctor.map z₁.iso.hom ≫ ·)
                    (CategoryTheory.Functor.map_comp (π.app t).toFunctor _ _).symm).trans
                    (CategoryTheory.Functor.map_comp (π.app t).toFunctor _ _).symm)))
            exact hL2.symm.trans (hmul.trans hR2)
          refine ⟨⟨⟨k.fst.fst, hfst_snd, hcomm⟩, ksnd, Subsingleton.elim _ _⟩, ?_⟩
          apply CategoricalPullback.hom_ext
          · apply CategoricalPullback.hom_ext
            · rfl
            · exact Subsingleton.elim _ _
          · rfl⟩
        essSurj := ⟨fun w => by
          let v₀ := (tv_to_V0.app t).toFunctor.obj w.snd
          let iso_v : (f.app t).toFunctor.obj w.fst.fst ≅ (π.app t).toFunctor.obj v₀ :=
            w.fst.iso ≪≫ (pS.app t).toFunctor.mapIso w.iso ≪≫ (eTVt.app w.snd).symm
          let z : Z_TV_V0.toSchPseudofunctor.obj t := ⟨⟨w.fst.fst, v₀, iso_v⟩, w.snd, Iso.refl _⟩
          refine ⟨z, ⟨CategoricalPullback.mkIso
            (CategoricalPullback.mkIso (Iso.refl _) w.iso.symm (by
              have hz : ((E_mid.app t).toFunctor.obj z).fst.iso.hom =
                  w.fst.iso.hom ≫ (pS.app t).toFunctor.map w.iso.hom := by
                have h1 := hE_mid_iso z
                have h2 : (π.app t).toFunctor.map (𝟙 v₀) ≫ eTVt.hom.app w.snd = eTVt.hom.app w.snd :=
                  (congrArg (· ≫ eTVt.hom.app w.snd)
                    (CategoryTheory.Functor.map_id (π.app t).toFunctor v₀)).trans (Category.id_comp _)
                have h3 : iso_v.hom ≫ eTVt.hom.app w.snd =
                    w.fst.iso.hom ≫ (pS.app t).toFunctor.map w.iso.hom :=
                  (Category.assoc _ _ _).trans (congrArg (w.fst.iso.hom ≫ ·)
                    ((Category.assoc _ _ _).trans
                      ((congrArg ((pS.app t).toFunctor.map w.iso.hom ≫ ·) (eTVt.app w.snd).inv_hom_id).trans
                        (Category.comp_id _))))
                exact h1.trans ((congrArg (iso_v.hom ≫ ·) h2).trans h3)
              have hL : (f.app t).toFunctor.map (𝟙 w.fst.fst) ≫ w.fst.iso.hom = w.fst.iso.hom :=
                (congrArg (· ≫ w.fst.iso.hom)
                  (CategoryTheory.Functor.map_id (f.app t).toFunctor w.fst.fst)).trans (Category.id_comp _)
              have hR : ((E_mid.app t).toFunctor.obj z).fst.iso.hom ≫ (pS.app t).toFunctor.map w.iso.inv =
                  w.fst.iso.hom :=
                (congrArg (· ≫ (pS.app t).toFunctor.map w.iso.inv) hz).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (w.fst.iso.hom ≫ ·)
                      (((CategoryTheory.Functor.map_comp (pS.app t).toFunctor w.iso.hom w.iso.inv).symm).trans
                        ((congrArg (pS.app t).toFunctor.map w.iso.hom_inv_id).trans
                          (CategoryTheory.Functor.map_id (pS.app t).toFunctor _)))).trans
                      (Category.comp_id _)))
              exact hL.trans hR.symm))
            (Iso.refl _) (Subsingleton.elim _ _)⟩⟩⟩ }
  let μ_U : StackInGroupoids.Hom (schemeStack T_U) Z_TV_alt :=
    ((ofPresheafHom e_TU_PU0 : StackInGroupoids.Hom (schemeStack T_U) (ofAlgSpace P_U0)).vcomp
      lift_PU0).vcomp E_mid
  have hμ_U_et : IsRepresentableWith (HoldsViaSome @Etale) μ_U :=
    compositionRepresentable_of_comp hEtComp _ E_mid
      (compositionRepresentable_of_comp hEtComp _ lift_PU0 hTU_PU0_rep hlift_PU0_et)
      (IsRepresentableWith.of_fiberwiseEquiv E_mid hE_mid_eq _ hEtId)
  -- Step 5: Intersect `μ_XV` and `μ_U` over `Z_TV_alt` to get `TU_tilde`, `aU`, `rU`.
  have hμ_XV_flat : IsRepresentableWith (HoldsViaSome @Flat) μ_XV :=
    isRepresentableWith_holdsViaSome_mono hEtFlat hμ_XV_et
  have hμ_U_flat : IsRepresentableWith (HoldsViaSome @Flat) μ_U :=
    isRepresentableWith_holdsViaSome_mono hEtFlat hμ_U_et
  obtain ⟨R_U, hR_U_flat⟩ := hμ_XV_flat.2.2 T_U μ_U
  have hR_U_surj : HoldsViaSome @Surjective R_U.toBase := by
    obtain ⟨R', hR'⟩ := hμ_XV_surj.2.2 T_U μ_U
    obtain ⟨e, he⟩ := spaceRep_iso_over_base R_U R'
    rw [← he]
    exact (holdsViaSome_comp_iso_iff_aux e R'.toBase).2 hR'
  have hR_U_flat_src : HoldsViaSome @Flat R_U.toSource := by
    obtain ⟨R', hR'⟩ := hμ_U_flat.2.2 P_XV μ_XV
    obtain ⟨e, he, -⟩ := spaceRepSwapIso Z_TV_alt.isGroupoid R_U R'
    rw [← he]
    exact (holdsViaSome_comp_iso_iff_aux e R'.toBase).2 hR'
  obtain ⟨TU_tilde, eTU, heTU⟩ := R_U.isAlgebraicSpace.exists_etaleAtlas
  let π_TU : EtalePresentation R_U.space := ⟨TU_tilde, eTU, heTU⟩
  let aU : TU_tilde ⟶ T_U := yoneda.preimage (eTU ≫ R_U.toBase)
  let rU : TU_tilde ⟶ P_XV := yoneda.preimage (eTU ≫ R_U.toSource)
  have haU_flat : Flat aU :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl))) R_U.isAlgebraicSpace
      R_U.toBase).1 hR_U_flat π_TU
  have haU_surj : Surjective aU :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) R_U.isAlgebraicSpace
      R_U.toBase).1 hR_U_surj π_TU
  have hrU_flat : Flat rU :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl))) R_U.isAlgebraicSpace
      R_U.toSource).1 hR_U_flat_src π_TU
  have hcomm_U : aU ≫ pullback.snd fPU cV = rU ≫ pullback.snd pX pV := by
    let x : R_U.space.obj (op TU_tilde) := eTU.app (op TU_tilde) (𝟙 TU_tilde)
    have hx_base : R_U.toBase.app (op TU_tilde) x = aU := by
      change (eTU ≫ R_U.toBase).app (op TU_tilde) (𝟙 TU_tilde) = aU
      have h1 : eTU ≫ R_U.toBase = yoneda.map aU := (Functor.map_preimage yoneda _).symm
      rw [h1]; exact Category.id_comp aU
    have hx_src : R_U.toSource.app (op TU_tilde) x = rU := by
      change (eTU ≫ R_U.toSource).app (op TU_tilde) (𝟙 TU_tilde) = rU
      have h1 : eTU ≫ R_U.toSource = yoneda.map rU := (Functor.map_preimage yoneda _).symm
      rw [h1]; exact Category.id_comp rU
    let obj := R_U.objOf x
    have hfst : obj.fst = schemePt rU := by rw [R_U.objOf_fst, hx_src]
    have hsnd : obj.snd = schemePt aU := by rw [R_U.objOf_snd, hx_base]
    let isoTV : ((μ_XV.app ⟨op TU_tilde⟩).toFunctor.obj (schemePt rU)).snd ⟶
        ((μ_U.app ⟨op TU_tilde⟩).toFunctor.obj (schemePt aU)).snd :=
      ((μ_XV.app ⟨op TU_tilde⟩).toFunctor.map (eqToHom hfst.symm)).snd ≫
        obj.iso.hom.snd ≫
        ((μ_U.app ⟨op TU_tilde⟩).toFunctor.map (eqToHom hsnd)).snd
    have hXV_snd_eq : ((μ_XV.app ⟨op TU_tilde⟩).toFunctor.obj (schemePt rU)).snd =
        schemePt (rU ≫ pullback.snd pX pV) := by
      rw [schemePt_eq_mk, schemePt_eq_mk]; rfl
    have hU_snd_eq : ((μ_U.app ⟨op TU_tilde⟩).toFunctor.obj (schemePt aU)).snd =
        schemePt (aU ≫ pullback.snd fPU cV) := by
      rw [schemePt_eq_mk, schemePt_eq_mk]
      have h1 : (pullback.snd d.hom (yoneda.map cV ≫ aV)).app (op TU_tilde)
          (e_TU_PU0.app (op TU_tilde) aU) = aU ≫ pullback.snd fPU cV :=
        congrArg (fun φ => φ.app (op TU_tilde) aU)
          (pullback.lift_snd tU_U₀ (yoneda.map (pullback.snd fPU cV)) htU_d)
      exact congrArg (fun u => ULift.up (Discrete.mk u)) h1
    rw [hXV_snd_eq, hU_snd_eq] at isoTV
    exact (eq_of_hom_schemePt isoTV).symm
  exact ⟨PS, AX, TV, TV', TU_tilde, pV, pX, cV, qV, aV', aU, rU,
    hpV_flat, hqVpV_flat, hrU_flat, hcV_flat, hcV_surj,
    inferInstance, inferInstance, haU_flat, haU_surj, Category.id_comp qV, hcomm_U⟩

/-! ### Part C: Site restriction bridge to `torIndependent_of_torIndependent_scheme_diagram` -/

/-- For a presheaf `F` on all schemes, a scheme `A` with `hA0 : B.Contains (A ⨯ S₀)`, and a
morphism `a : yoneda.obj A ⟶ F` with `P.presheaf a`, the induced morphism from
`siteObject B S₀ hS₀ hA0 prod.snd` to the restriction `toScheme.op ⋙ F` has
`(P.inverseImage toScheme).presheaf`. -/
private theorem presheaf_restrict_of_contains_prod
    {S₀ : Scheme.{u}} {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    {F : SchemePresheaf.{u}} {A : Scheme.{u}} (a : yoneda.obj A ⟶ F)
    (hA0 : B.Contains (A ⨯ S₀))
    {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    (ha : P.presheaf a) :
    let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀
    let A₀ : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
      Stacks.AlgebraicGeometry.siteObject B S₀ hS₀ hA0 (prod.snd : A ⨯ S₀ ⟶ S₀)
    let aRes : yoneda.obj A₀ ⟶ ι.op ⋙ F :=
      yonedaEquiv.symm (F.map (prod.fst : A ⨯ S₀ ⟶ A).op (yonedaEquiv a))
    (P.inverseImage ι).presheaf aRes := by
  intro ι A₀ aRes
  refine MorphismProperty.relative.of_exists fun T g => ?_
  let gsec : F.obj (op (ι.obj T)) := yonedaEquiv (F := ι.op ⋙ F) g
  let g' : yoneda.obj (ι.obj T) ⟶ F := yonedaEquiv.symm gsec
  obtain ⟨W, p₂, p₁, hpb⟩ := ha.rep g'
  have hP : P p₂ := ha.property g' p₁ p₂ hpb
  let p₁' : W ⟶ A := yoneda.preimage p₁
  have hp₁' : yoneda.map p₁' = p₁ := Functor.map_preimage yoneda p₁
  rw [← hp₁'] at hpb
  have hw_F : F.map p₁'.op (yonedaEquiv a) = F.map p₂.op gsec := by
    have := hpb.w
    rw [show a = yonedaEquiv.symm (yonedaEquiv a) from (Equiv.symm_apply_apply _ _).symm,
      yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left] at this
    exact yonedaEquiv.symm.injective this
  let qA : W ⟶ A ⨯ S₀ := prod.lift p₁' (p₂ ≫ B.inclusion.map T.hom)
  have hqA_S : qA ≫ prod.snd = p₂ ≫ B.inclusion.map T.hom := prod.lift_snd _ _
  have hW : B.Contains W := by
    let m : W ⟶ pullback (prod.snd : A ⨯ S₀ ⟶ S₀) (B.inclusion.map T.hom) :=
      pullback.lift qA p₂ hqA_S
    have hm : Mono m := ⟨fun {Z} k k' hk => by
      have e₁ : k ≫ p₁' = k' ≫ p₁' := by
        have := congrArg (· ≫ pullback.fst _ _ ≫ prod.fst) hk
        simpa [m, qA] using this
      have e₂ : k ≫ p₂ = k' ≫ p₂ := by
        simpa [m] using congrArg (· ≫ pullback.snd _ _) hk
      exact Types.ext_of_isPullback (hpb.map ((evaluation _ _).obj (op Z)))
        (x₁ := k) (y₁ := k') e₁ e₂⟩
    exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B m
      (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hA0 T.left.property)
  let W' : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
    Stacks.AlgebraicGeometry.siteObject B S₀ hS₀ hW (p₂ ≫ B.inclusion.map T.hom)
  let fst : W' ⟶ A₀ := Over.homMk (ObjectProperty.homMk qA)
    (B.inclusion.map_injective (by rw [Functor.map_comp]; exact hqA_S))
  let snd : W' ⟶ T := Over.homMk (ObjectProperty.homMk p₂)
    (B.inclusion.map_injective (by rw [Functor.map_comp]; rfl))
  have map_comp_app : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj (op Z)),
      F.map (f ≫ g).op x = F.map f.op (F.map g.op x) := fun f g x => by
    rw [op_comp, Functor.map_comp]; rfl
  have hw_res : yoneda.map fst ≫ aRes = yoneda.map snd ≫ g := by
    apply (yonedaEquiv (F := ι.op ⋙ F)).injective
    have hL : yonedaEquiv (F := ι.op ⋙ F) (yoneda.map fst ≫ aRes) =
        F.map qA.op (F.map (prod.fst : A ⨯ S₀ ⟶ A).op (yonedaEquiv a)) := by
      dsimp only [aRes]
      rw [yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
      rfl
    have hR : yonedaEquiv (F := ι.op ⋙ F) (yoneda.map snd ≫ g) = F.map p₂.op gsec := by
      rw [show g = (yonedaEquiv (F := ι.op ⋙ F)).symm gsec from (Equiv.symm_apply_apply _ _).symm,
        yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
      rfl
    rw [hL, hR, ← map_comp_app, prod.lift_fst]
    exact hw_F
  refine ⟨W', yoneda.map fst, snd, ?_, hP⟩
  refine Stacks.CategoryTheory.Presheaf.isPullback_of_forall_app hw_res fun Y => ?_
  have hY := hpb.map ((evaluation _ _).obj (op (ι.obj Y.unop)))
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun φ => φ.app Y) hw_res, ?_, ?_⟩
  · rintro k₁ k₂ ⟨e₁, e₂⟩
    apply ι.map_injective
    refine Types.ext_of_isPullback hY ?_ ?_
    · change ι.map k₁ ≫ p₁' = ι.map k₂ ≫ p₁'
      have := congrArg (fun m => ι.map m ≫ prod.fst) e₁
      simpa [ι, fst, qA] using this
    · change ι.map k₁ ≫ p₂ = ι.map k₂ ≫ p₂
      simpa [ι, snd] using congrArg ι.map e₂
  · intro u₁ u₂ hu
    have hu_F : F.map (ι.map u₁ ≫ prod.fst).op (yonedaEquiv a) = F.map (ι.map u₂).op gsec := by
      have hL : aRes.app Y u₁ = F.map (ι.map u₁ ≫ prod.fst).op (yonedaEquiv a) := by
        change F.map (ι.map u₁).op (F.map (prod.fst : A ⨯ S₀ ⟶ A).op (yonedaEquiv a)) = _
        rw [← map_comp_app]
      have hR : g.app Y u₂ = F.map (ι.map u₂).op gsec := by
        have := NatTrans.naturality_apply g u₂.op (𝟙 T)
        simpa [gsec, yonedaEquiv] using this
      exact hL.symm.trans (hu.trans hR)
    have hu_F' : a.app (op (ι.obj Y.unop)) (ι.map u₁ ≫ prod.fst) =
        g'.app (op (ι.obj Y.unop)) (ι.map u₂) := by
      have ha_app : a.app (op (ι.obj Y.unop)) (ι.map u₁ ≫ prod.fst) =
          F.map (ι.map u₁ ≫ prod.fst).op (yonedaEquiv a) := by
        simpa [yonedaEquiv] using NatTrans.naturality_apply a (ι.map u₁ ≫ prod.fst).op (𝟙 A)
      have hg'_app : g'.app (op (ι.obj Y.unop)) (ι.map u₂) = F.map (ι.map u₂).op gsec := rfl
      rw [ha_app, hg'_app, hu_F]
    obtain ⟨k, hk₁, hk₂⟩ := Types.exists_of_isPullback hY (ι.map u₁ ≫ prod.fst) (ι.map u₂) hu_F'
    change k ≫ p₁' = ι.map u₁ ≫ prod.fst at hk₁
    change k ≫ p₂ = ι.map u₂ at hk₂
    let l : Y.unop ⟶ W' := Over.homMk (ObjectProperty.homMk k) (B.inclusion.map_injective (by
      rw [Functor.map_comp]
      change k ≫ p₂ ≫ B.inclusion.map T.hom = B.inclusion.map Y.unop.hom
      rw [← Category.assoc, hk₂, ← Over.w u₂]; rfl))
    refine ⟨l, ι.map_injective ?_, ι.map_injective ?_⟩
    · change k ≫ qA = ι.map u₁
      apply prod.hom_ext
      · simpa [qA] using hk₁
      · rw [Category.assoc, hqA_S, ← Category.assoc, hk₂]
        have hw1 : ι.map u₁ ≫ prod.snd = B.inclusion.map Y.unop.hom := by
          have := congrArg B.inclusion.map (Over.w u₁)
          rw [Functor.map_comp] at this
          exact this
        have hw2 : ι.map u₂ ≫ B.inclusion.map T.hom = B.inclusion.map Y.unop.hom := by
          have := congrArg B.inclusion.map (Over.w u₂)
          rw [Functor.map_comp] at this
          exact this
        exact hw2.trans hw1.symm
    · change k ≫ p₂ = ι.map u₂
      exact hk₂

/-- Reduce `Stacks.AlgebraicGeometry.Space.TorIndependent` of the restricted algebraic spaces
to scheme-level `TorIndependent` of `PV' ⨯ S₀ → AV ⨯ S₀ ← PU ⨯ S₀`. -/
private theorem space_torIndependent_of_scheme_prod_torIndependent
    {U₀ V₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (q : V'₀ ⟶ V₀)
    {S₀ : Scheme.{u}} {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    (hU0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ U₀.obj))
    (hV0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V₀.obj))
    (hV'0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V'₀.obj))
    {AV PU PV' : Scheme.{u}}
    (aV : yoneda.obj AV ⟶ V₀.obj) (haV : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aV)
    (hAV0 : B.Contains (AV ⨯ S₀))
    (aPU : yoneda.obj PU ⟶ pullback d.hom aV)
    (haPU : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aPU)
    (hPU0 : B.Contains (PU ⨯ S₀))
    (aPV' : yoneda.obj PV' ⟶ pullback q.hom aV)
    (haPV' : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aPV')
    (hPV'0 : B.Contains (PV' ⨯ S₀))
    (hScheme : Stacks.AlgebraicGeometry.TorIndependent
      (prod.map (yoneda.preimage (aPV' ≫ pullback.snd q.hom aV)) (𝟙 S₀))
      (prod.map (yoneda.preimage (aPU ≫ pullback.snd d.hom aV)) (𝟙 S₀))) :
    let Um0 : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ U₀.obj, hU0m⟩
    let V0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V₀.obj, hV0m⟩
    let V'0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V'₀.obj, hV'0m⟩
    let dm2 : Um0 ⟶ V0m :=
      ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft d.hom)
    let qm2 : V'0m ⟶ V0m :=
      ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft q.hom)
    Stacks.AlgebraicGeometry.Space.TorIndependent V'0m.property Um0.property V0m.property
      qm2.hom dm2.hom := by
  intro Um0 V0m V'0m dm2 qm2
  have : (MorphismProperty.presheaf (@Etale.{u})).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange (@Etale.{u})
  have : (MorphismProperty.presheaf (@Etale.{u})).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (@Etale.{u})
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀
  let W₀ : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
    Stacks.AlgebraicGeometry.siteObject B S₀ hS₀ hAV0 (prod.snd : AV ⨯ S₀ ⟶ S₀)
  let U₀b : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
    Stacks.AlgebraicGeometry.siteObject B S₀ hS₀ hPV'0 (prod.snd : PV' ⨯ S₀ ⟶ S₀)
  let V₀b : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
    Stacks.AlgebraicGeometry.siteObject B S₀ hS₀ hPU0 (prod.snd : PU ⨯ S₀ ⟶ S₀)
  let fPV' : PV' ⟶ AV := yoneda.preimage (aPV' ≫ pullback.snd q.hom aV)
  let fPU : PU ⟶ AV := yoneda.preimage (aPU ≫ pullback.snd d.hom aV)
  let uw : U₀b ⟶ W₀ := Over.homMk (ObjectProperty.homMk (prod.map fPV' (𝟙 S₀)))
    (B.inclusion.map_injective (by
      rw [Functor.map_comp]
      change prod.map fPV' (𝟙 S₀) ≫ prod.snd = prod.snd; simp))
  let vw : V₀b ⟶ W₀ := Over.homMk (ObjectProperty.homMk (prod.map fPU (𝟙 S₀)))
    (B.inclusion.map_injective (by
      rw [Functor.map_comp]
      change prod.map fPU (𝟙 S₀) ≫ prod.snd = prod.snd; simp))
  let c : yoneda.obj W₀ ⟶ V0m.obj :=
    yonedaEquiv.symm (V₀.obj.map (prod.fst : AV ⨯ S₀ ⟶ AV).op (yonedaEquiv aV))
  let a : yoneda.obj U₀b ⟶ V'0m.obj :=
    yonedaEquiv.symm (V'₀.obj.map (prod.fst : PV' ⨯ S₀ ⟶ PV').op
      (yonedaEquiv (aPV' ≫ pullback.fst q.hom aV)))
  let b : yoneda.obj V₀b ⟶ Um0.obj :=
    yonedaEquiv.symm (U₀.obj.map (prod.fst : PU ⨯ S₀ ⟶ PU).op
      (yonedaEquiv (aPU ≫ pullback.fst d.hom aV)))
  let eW : yoneda.obj W₀ ≅ ι.op ⋙ yoneda.obj AV :=
    NatIso.ofComponents
      (fun T =>
        { hom := TypeCat.ofHom fun k => ι.map k ≫ prod.fst
          inv := TypeCat.ofHom fun g => Over.homMk (ObjectProperty.homMk (prod.lift g (B.inclusion.map T.unop.hom)))
            (B.inclusion.map_injective (by rw [Functor.map_comp]; exact prod.lift_snd _ _))
          hom_inv_id := by
            ext k
            apply ι.map_injective
            apply prod.hom_ext
            · change prod.lift (ι.map k ≫ prod.fst) (B.inclusion.map T.unop.hom) ≫ prod.fst = ι.map k ≫ prod.fst
              exact prod.lift_fst _ _
            · change prod.lift (ι.map k ≫ prod.fst) (B.inclusion.map T.unop.hom) ≫ prod.snd = ι.map k ≫ prod.snd
              rw [prod.lift_snd]
              exact (congrArg B.inclusion.map (Over.w k)).symm
          inv_hom_id := by
            ext g
            exact prod.lift_fst _ _ })
      (fun {T₁ T₂} f => by
        ext k
        change ι.map (f.unop ≫ k) ≫ prod.fst = ι.map f.unop ≫ ι.map k ≫ prod.fst
        rw [Functor.map_comp, Category.assoc])
  have hc_eq : eW.hom ≫ ι.op.whiskerLeft aV = c := by
    apply (yonedaEquiv (F := V0m.obj)).injective
    simp only [c, Equiv.apply_symm_apply]
    change aV.app (op (AV ⨯ S₀)) (ι.map (𝟙 W₀) ≫ prod.fst) = _
    have hid : ι.map (𝟙 W₀) = 𝟙 (AV ⨯ S₀) := CategoryTheory.Functor.map_id ι W₀
    rw [hid, Category.id_comp]
    have := NatTrans.naturality_apply aV (prod.fst : AV ⨯ S₀ ⟶ AV).op (𝟙 AV)
    simpa [yonedaEquiv] using this
  have hsqX_raw : IsPullback (ι.op.whiskerLeft (pullback.fst q.hom aV))
      (ι.op.whiskerLeft (pullback.snd q.hom aV) ≫ eW.inv) qm2.hom c := by
    have h1 : IsPullback (ι.op.whiskerLeft (pullback.fst q.hom aV))
        (ι.op.whiskerLeft (pullback.snd q.hom aV))
        (ι.op.whiskerLeft q.hom) (ι.op.whiskerLeft aV) :=
      IsPullback.of_forall_isPullback_app fun Y =>
        (IsPullback.of_hasPullback q.hom aV).map ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (ι.op.obj Y))
    refine IsPullback.of_iso h1 (Iso.refl _) (Iso.refl _) eW.symm (Iso.refl _)
      (by simp) (by simp) (by rfl) (by simp [← hc_eq])
  have hsqY_raw : IsPullback (ι.op.whiskerLeft (pullback.fst d.hom aV))
      (ι.op.whiskerLeft (pullback.snd d.hom aV) ≫ eW.inv) dm2.hom c := by
    have h1 : IsPullback (ι.op.whiskerLeft (pullback.fst d.hom aV))
        (ι.op.whiskerLeft (pullback.snd d.hom aV))
        (ι.op.whiskerLeft d.hom) (ι.op.whiskerLeft aV) :=
      IsPullback.of_forall_isPullback_app fun Y =>
        (IsPullback.of_hasPullback d.hom aV).map ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (ι.op.obj Y))
    refine IsPullback.of_iso h1 (Iso.refl _) (Iso.refl _) eW.symm (Iso.refl _)
      (by simp) (by simp) (by rfl) (by simp [← hc_eq])
  have hPX_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ (ι.op ⋙ pullback q.hom aV) :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_of_isPullback hV'0m
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S₀ hS₀ W₀)
      hV0m.isSheaf hV0m.diagonal_representable hsqX_raw
  have hPY_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ (ι.op ⋙ pullback d.hom aV) :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_of_isPullback hU0m
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S₀ hS₀ W₀)
      hV0m.isSheaf hV0m.diagonal_representable hsqY_raw
  let PX : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ := ⟨_, hPX_alg⟩
  let PY : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ := ⟨_, hPY_alg⟩
  let pX : PX ⟶ V'0m := ObjectProperty.homMk (ι.op.whiskerLeft (pullback.fst q.hom aV))
  let pW : PX.obj ⟶ yoneda.obj W₀ := ι.op.whiskerLeft (pullback.snd q.hom aV) ≫ eW.inv
  let qY : PY ⟶ Um0 := ObjectProperty.homMk (ι.op.whiskerLeft (pullback.fst d.hom aV))
  let qW : PY.obj ⟶ yoneda.obj W₀ := ι.op.whiskerLeft (pullback.snd d.hom aV) ≫ eW.inv
  let u' : yoneda.obj U₀b ⟶ PX.obj :=
    yonedaEquiv.symm ((pullback q.hom aV).map (prod.fst : PV' ⨯ S₀ ⟶ PV').op (yonedaEquiv aPV'))
  let v' : yoneda.obj V₀b ⟶ PY.obj :=
    yonedaEquiv.symm ((pullback d.hom aV).map (prod.fst : PU ⨯ S₀ ⟶ PU).op (yonedaEquiv aPU))
  have hu'X : u' ≫ pX.hom = a := by
    apply (yonedaEquiv (F := V'0m.obj)).injective
    simp only [yonedaEquiv_comp, u', a, Equiv.apply_symm_apply]
    change (pullback.fst q.hom aV).app _ ((pullback q.hom aV).map (prod.fst : PV' ⨯ S₀ ⟶ PV').op _) = _
    rw [NatTrans.naturality_apply]
  have hv'Y : v' ≫ qY.hom = b := by
    apply (yonedaEquiv (F := Um0.obj)).injective
    simp only [yonedaEquiv_comp, v', b, Equiv.apply_symm_apply]
    change (pullback.fst d.hom aV).app _ ((pullback d.hom aV).map (prod.fst : PU ⨯ S₀ ⟶ PU).op _) = _
    rw [NatTrans.naturality_apply]
  have hu'W : u' ≫ pW = yoneda.map uw := by
    apply (yonedaEquiv (F := yoneda.obj W₀)).injective
    apply ι.map_injective
    apply prod.hom_ext
    · have h1 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (u' ≫ pW)) ≫ prod.fst =
          (pullback.snd q.hom aV).app (op (PV' ⨯ S₀))
            ((pullback q.hom aV).map (prod.fst : PV' ⨯ S₀ ⟶ PV').op (yonedaEquiv aPV')) := by
        change prod.lift _ _ ≫ prod.fst = _
        rw [prod.lift_fst]
        change (pullback.snd q.hom aV).app (op (PV' ⨯ S₀)) (yonedaEquiv (F := PX.obj) u') = _
        simp only [u', Equiv.apply_symm_apply]
      rw [h1, NatTrans.naturality_apply]
      change prod.fst ≫ (yonedaEquiv (aPV' ≫ pullback.snd q.hom aV)) = prod.map fPV' (𝟙 S₀) ≫ prod.fst
      rw [prod.map_fst]
      congr 1
      have h2 : aPV' ≫ pullback.snd q.hom aV = yoneda.map fPV' :=
        (Functor.map_preimage yoneda _).symm
      rw [h2, yonedaEquiv_yoneda_map]
    · have h1 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (u' ≫ pW)) ≫ prod.snd =
          B.inclusion.map U₀b.hom :=
        congrArg B.inclusion.map (Over.w (yonedaEquiv (F := yoneda.obj W₀) (u' ≫ pW)))
      have h2 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (yoneda.map uw)) ≫ prod.snd =
          B.inclusion.map U₀b.hom := by
        rw [yonedaEquiv_yoneda_map]
        exact congrArg B.inclusion.map (Over.w uw)
      exact h1.trans h2.symm
  have hv'W : v' ≫ qW = yoneda.map vw := by
    apply (yonedaEquiv (F := yoneda.obj W₀)).injective
    apply ι.map_injective
    apply prod.hom_ext
    · have h1 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (v' ≫ qW)) ≫ prod.fst =
          (pullback.snd d.hom aV).app (op (PU ⨯ S₀))
            ((pullback d.hom aV).map (prod.fst : PU ⨯ S₀ ⟶ PU).op (yonedaEquiv aPU)) := by
        change prod.lift _ _ ≫ prod.fst = _
        rw [prod.lift_fst]
        change (pullback.snd d.hom aV).app (op (PU ⨯ S₀)) (yonedaEquiv (F := PY.obj) v') = _
        simp only [v', Equiv.apply_symm_apply]
      rw [h1, NatTrans.naturality_apply]
      change prod.fst ≫ (yonedaEquiv (aPU ≫ pullback.snd d.hom aV)) = prod.map fPU (𝟙 S₀) ≫ prod.fst
      rw [prod.map_fst]
      congr 1
      have h2 : aPU ≫ pullback.snd d.hom aV = yoneda.map fPU :=
        (Functor.map_preimage yoneda _).symm
      rw [h2, yonedaEquiv_yoneda_map]
    · have h1 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (v' ≫ qW)) ≫ prod.snd =
          B.inclusion.map V₀b.hom :=
        congrArg B.inclusion.map (Over.w (yonedaEquiv (F := yoneda.obj W₀) (v' ≫ qW)))
      have h2 : ι.map (yonedaEquiv (F := yoneda.obj W₀) (yoneda.map vw)) ≫ prod.snd =
          B.inclusion.map V₀b.hom := by
        rw [yonedaEquiv_yoneda_map]
        exact congrArg B.inclusion.map (Over.w vw)
      exact h1.trans h2.symm
  have hcEtale : Stacks.AlgebraicGeometry.Space.IsEtale B S₀ hS₀ c :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S₀ hS₀
      (presheaf_restrict_of_contains_prod aV hAV0 haV.etale)
  have hcSurj : Stacks.AlgebraicGeometry.Space.IsSurjective B S₀ hS₀ c :=
    Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective B S₀ hS₀ c
      (presheaf_restrict_of_contains_prod aV hAV0 haV.surjective)
  have huEtale : Stacks.AlgebraicGeometry.Space.IsEtale B S₀ hS₀ u' :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S₀ hS₀
      (presheaf_restrict_of_contains_prod aPV' hPV'0 haPV'.etale)
  have huSurj : Stacks.AlgebraicGeometry.Space.IsSurjective B S₀ hS₀ u' :=
    Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective B S₀ hS₀ u'
      (presheaf_restrict_of_contains_prod aPV' hPV'0 haPV'.surjective)
  have hvEtale : Stacks.AlgebraicGeometry.Space.IsEtale B S₀ hS₀ v' :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S₀ hS₀
      (presheaf_restrict_of_contains_prod aPU hPU0 haPU.etale)
  have hvSurj : Stacks.AlgebraicGeometry.Space.IsSurjective B S₀ hS₀ v' :=
    Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective B S₀ hS₀ v'
      (presheaf_restrict_of_contains_prod aPU hPU0 haPU.surjective)
  have haEtale : Stacks.AlgebraicGeometry.Space.IsEtale B S₀ hS₀ a :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S₀ hS₀
      (presheaf_restrict_of_contains_prod (aPV' ≫ pullback.fst q.hom aV) hPV'0
        (MorphismProperty.comp_mem _ aPV' (pullback.fst q.hom aV) haPV'.etale
          (MorphismProperty.pullback_fst q.hom aV haV.etale)))
  have hbEtale : Stacks.AlgebraicGeometry.Space.IsEtale B S₀ hS₀ b :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S₀ hS₀
      (presheaf_restrict_of_contains_prod (aPU ≫ pullback.fst d.hom aV) hPU0
        (MorphismProperty.comp_mem _ aPU (pullback.fst d.hom aV) haPU.etale
          (MorphismProperty.pullback_fst d.hom aV haV.etale)))
  exact Stacks.AlgebraicGeometry.Space.torIndependent_of_torIndependent_scheme_diagram
    B S₀ hS₀ qm2 dm2 c a uw b vw pX pW qY qW u' v' hsqX_raw hsqY_raw
    hu'X hu'W hv'Y hv'W hcEtale hcSurj haEtale hbEtale huEtale huSurj hvEtale hvSurj hScheme

/-- Tor independence of a Cartesian square of algebraic spaces whose charts
are flat over a common algebraic stack and whose source chart is étale over
the fibre product with the first chart (Stacks Tags 08IP, 08QQ): after
restriction to a big fppf site over any scheme `S₀` for which the three
relevant restrictions are algebraic spaces and which contains étale atlas
schemes of `U₀`, `V₀` and `V'₀`, their products with `S₀`, and étale atlas
schemes of the fibre products `U₀ ×_{V₀} AV` and `V'₀ ×_{V₀} AV` together
with their products with `S₀`, the restricted square is Tor-independent. -/
@[blueprint "alg_space_tor_independent_flat_charts"]
theorem algSpace_torIndependent_of_flatCharts
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {U₀ V₀ Z₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : pr1 ≫ d = gZ ≫ q)
    (hcart : IsPullback pr1.hom gZ.hom d.hom q.hom)
    (π : (ofAlgSpace V₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (π' : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hπ : IsRepresentableWith (HoldsViaSome @Flat) π)
    (hπ' : IsRepresentableWith (HoldsViaSome @Flat) π')
    (hq : Nonempty (SpaceMap q ≫ π ≅ π'))
    (r : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (twoFibreProductStack f π).toSchPseudofunctor)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hrSnd : Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅ SpaceMap d))
    {S₀ : Scheme.{u}} {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    (hU0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ U₀.obj))
    (hV0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V₀.obj))
    (hV'0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V'₀.obj))
    {AU AV AV' : Scheme.{u}}
    (aU : yoneda.obj AU ⟶ U₀.obj) (haU : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aU)
    (hAU : B.Contains AU) (hAU0 : B.Contains (AU ⨯ S₀))
    (aV : yoneda.obj AV ⟶ V₀.obj) (haV : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aV)
    (hAV : B.Contains AV) (hAV0 : B.Contains (AV ⨯ S₀))
    (aV' : yoneda.obj AV' ⟶ V'₀.obj) (haV' : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aV')
    (hAV' : B.Contains AV') (hAV'0 : B.Contains (AV' ⨯ S₀))
    {PU PV' : Scheme.{u}}
    (aPU : yoneda.obj PU ⟶ pullback d.hom aV)
    (haPU : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aPU)
    (hPU : B.Contains PU) (hPU0 : B.Contains (PU ⨯ S₀))
    (aPV' : yoneda.obj PV' ⟶ pullback q.hom aV)
    (haPV' : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aPV')
    (hPV' : B.Contains PV') (hPV'0 : B.Contains (PV' ⨯ S₀)) :
    let Um0 : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ U₀.obj, hU0m⟩
    let V0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V₀.obj, hV0m⟩
    let V'0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V'₀.obj, hV'0m⟩
    let dm2 : Um0 ⟶ V0m :=
      ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft d.hom)
    let qm2 : V'0m ⟶ V0m :=
      ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft q.hom)
    Stacks.AlgebraicGeometry.Space.TorIndependent V'0m.property Um0.property V0m.property
      qm2.hom dm2.hom := by
  have _ : True := by
    have _ := hw; have _ := hcart; have _ := hAU; have _ := hAU0; have _ := hAV
    have _ := hAV'; have _ := hAV'0; have _ := hPU; have _ := hPV'
    let _ := haU; let _ := haV'
    trivial
  obtain ⟨PS, AX, TV, TV', TU_tilde, pV, pX, cV, qV, aV', aU, rU,
    hpV_flat, hqVpV_flat, hrU_flat, hcV_flat, hcV_surj,
    haV'_flat, haV'_surj, haU_flat, haU_surj, hqV, hrU⟩ :=
    exists_flat_etale_scheme_cover_of_flatCharts hX hS d q π π' hπ hπ' hq r hr hrSnd
      aV haV aPU haPU aPV' haPV'
  have : Flat pV := hpV_flat
  have : Flat (qV ≫ pV) := hqVpV_flat
  have : Flat rU := hrU_flat
  have : Flat cV := hcV_flat
  have : Surjective cV := hcV_surj
  have : Flat aV' := haV'_flat
  have : Surjective aV' := haV'_surj
  have : Flat aU := haU_flat
  have : Surjective aU := haU_surj
  have hScheme := scheme_torIndependent_prod_map_of_flat_cover (S₀ := S₀)
    (yoneda.preimage (aPV' ≫ pullback.snd q.hom aV))
    (yoneda.preimage (aPU ≫ pullback.snd d.hom aV))
    pV pX cV qV aV' aU rU hqV hrU
  exact space_torIndependent_of_scheme_prod_torIndependent d q hU0m hV0m hV'0m
    aV haV hAV0 aPU haPU hPU0 aPV' haPV' hPV'0 hScheme

end HodgeAtoms.Stack
