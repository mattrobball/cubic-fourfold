module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.trivial_weight
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficient_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_line_ulift_pullback_first_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_two_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.«kernel_torsion_evaluation_chern_comparison.borelAssociatedLineBundle_fibreInclusion_fiberwise»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_first_chern_pullback_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.isomorphic_lines_first_chern_eq

public section

open CategoryTheory Bundle

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- An equality of pullbacks of an integral first Chern class, restated for the linear structure
of `ℤ`-modules used by the `ULift ℤ` coefficient identification. -/
theorem singularCohomologyMap_integralLineFirstChernClass_eq_algebra {V B : TopCat.{0}} (s : V ⟶ B)
    {ι : Type} (Z : VectorBundleCore ℂ B ℂ ι)
    (x : V.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)
    (h : TopCat.singularCohomologyMap s 2
        (integralLineFirstChernClass B ℂ Z.Fiber (Module.finrank_self ℂ)) = x) :
    @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _ s 2
        (integralLineFirstChernClass B ℂ Z.Fiber (Module.finrank_self ℂ)) = x := by
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Equal pullbacks of integral first Chern classes give equal pullbacks of the `ULift ℤ`
identified first Chern classes. -/
theorem singularCohomologyMap_uliftEquiv_firstChernClass_eq {V B : TopCat.{0}} (s : V ⟶ B)
    {ι : Type} (Z Z' : VectorBundleCore ℂ B ℂ ι)
    (h : @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _ s 2
        (integralLineFirstChernClass B ℂ Z.Fiber (Module.finrank_self ℂ)) =
      @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _ s 2
        (integralLineFirstChernClass B ℂ Z'.Fiber (Module.finrank_self ℂ))) :
    @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _ s 2
        (singularCohomologyULiftEquiv ℤ B 2 (TauCeti.firstChernClass ℂ Z.Fiber)) =
      @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _ s 2
        (singularCohomologyULiftEquiv ℤ B 2 (TauCeti.firstChernClass ℂ Z'.Fiber)) := by
  rw [TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ),
    TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ),
    ← integralLineFirstChernClass_eq B ℂ Z.Fiber (Module.finrank_self ℂ),
    ← integralLineFirstChernClass_eq B ℂ Z'.Fiber (Module.finrank_self ℂ)]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Equal pullbacks of the identified first Chern classes give equal pullbacks of the classes
with `ULift ℤ` coefficients. -/
theorem singularCohomologyMap_firstChernClass_eq_of_uliftEquiv {V B : TopCat.{0}} (s : V ⟶ B)
    {ι : Type} (Z Z' : VectorBundleCore ℂ B ℂ ι)
    (h : @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _ s 2
        (singularCohomologyULiftEquiv ℤ B 2 (TauCeti.firstChernClass ℂ Z.Fiber)) =
      @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _ s 2
        (singularCohomologyULiftEquiv ℤ B 2 (TauCeti.firstChernClass ℂ Z'.Fiber))) :
    @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
        CategoryTheory.Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _
        (TopCat.ofHom s.hom) 2 (TauCeti.firstChernClass ℂ Z.Fiber) =
      @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
        CategoryTheory.Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _
        (TopCat.ofHom s.hom) 2 (TauCeti.firstChernClass ℂ Z'.Fiber) := by
  have a := integralLineULiftEquiv_pullback_firstChernClass (g := s.hom) (E := Z.Fiber)
  have b := integralLineULiftEquiv_pullback_firstChernClass (g := s.hom) (E := Z'.Fiber)
  exact (singularCohomologyULiftEquiv ℤ V 2).injective (a.trans (h.trans b.symm))

set_option backward.isDefEq.respectTransparency false in
/-- Restates an equality of pullbacks with `ULift ℤ` coefficients for the default linear
structure. -/
theorem singularCohomologyMap_ulift_eq_of_preadditive {V B : TopCat.{0}} (s : V ⟶ B)
    (w w' : B.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (h : @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
        CategoryTheory.Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _
        (TopCat.ofHom s.hom) 2 w =
      @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
        CategoryTheory.Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _
        (TopCat.ofHom s.hom) 2 w') :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) s 2).hom w =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) s 2).hom w' := by
  exact h

/-- Equal pullbacks with `ULift ℤ` coefficients give equal pullbacks of minus the complex
images. -/
theorem singularCohomologyMap_neg_uliftEquiv_coefficientChange_eq {V B : TopCat.{0}} (s : V ⟶ B)
    (w w' : B.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hw : (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) s 2).hom w =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) s 2).hom w') :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        s 2).hom
        (-singularCohomologyULiftEquiv ℂ B 2
          ((singularCoefficientChange (Int.castRingHom ℂ) B).1.2 2 w)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        s 2).hom
        (-singularCohomologyULiftEquiv ℂ B 2
          ((singularCoefficientChange (Int.castRingHom ℂ) B).1.2 2 w')) := by
  have hcoeff : ∀ z : B.singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift.{0} ℂ)) s 2).hom
          ((singularCoefficientChange (Int.castRingHom ℂ) B).1.2 2 z) =
        (singularCoefficientChange (Int.castRingHom ℂ) V).1.2 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
            (M := ModuleCat.of ℤ (ULift.{0} ℤ)) s 2).hom z) := by
    intro z
    exact (ConcreteCategory.congr_hom
      ((singularCoefficientChange_naturality (Int.castRingHom ℂ) s).2 2) z).symm
  rw [map_neg, map_neg]
  refine congrArg Neg.neg ?_
  refine (singularCohomologyULiftEquiv_map ℂ s 2 _).trans
    (Eq.trans ?_ (singularCohomologyULiftEquiv_map ℂ s 2 _).symm)
  refine congrArg _ ((hcoeff _).trans (Eq.trans ?_ (hcoeff _).symm))
  exact congrArg _ hw

/-- The restriction of `c₁^T(L)` to the fibre of the second finite model does not depend on the
lifted action: it is the ordinary first Chern class of `L`. -/
theorem singularCohomologyMap_borelFibreInclusion_equivariantFirstChernClass_eq
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ ρ' : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (h₁ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (h₁' : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ' 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ' : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ' (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ' s (t • y) (ρ' t y v)⟩)
    (hc' : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ' p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelFibreInclusion Y 2) 2).hom (equivariantFirstChernClass Y L ρ h₁ hₘ hc) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelFibreInclusion Y 2) 2).hom (equivariantFirstChernClass Y L ρ' h₁' hₘ' hc') := by
  have h0 := (singularCohomologyMap_integralLineFirstChernClass_eq_algebra
      (borelFibreInclusion Y 2) (borelAssociatedLineBundle Y L ρ h₁ hₘ hc 2) _
      (borelAssociatedLineBundle_fibreInclusion_fiberwise Y L ρ h₁ hₘ hc 2)).trans
    (singularCohomologyMap_integralLineFirstChernClass_eq_algebra
      (borelFibreInclusion Y 2) (borelAssociatedLineBundle Y L ρ' h₁' hₘ' hc' 2) _
      (borelAssociatedLineBundle_fibreInclusion_fiberwise Y L ρ' h₁' hₘ' hc' 2)).symm
  have h1 := singularCohomologyMap_uliftEquiv_firstChernClass_eq _ _ _ h0
  have h2 := singularCohomologyMap_firstChernClass_eq_of_uliftEquiv _ _ _ h1
  have h3 := singularCohomologyMap_ulift_eq_of_preadditive _ _ _ h2
  rw [equivariantFirstChernClass_eq_neg_lineFirstChernClass,
    equivariantFirstChernClass_eq_neg_lineFirstChernClass,
    ← TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ),
    ← TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ)]
  exact singularCohomologyMap_neg_uliftEquiv_coefficientChange_eq (borelFibreInclusion Y 2) _ _ h3

/-- The equivariant parameter restricts to zero on the fibre of the second finite model. -/
theorem singularCohomologyMap_borelFibreInclusion_borelLambda_two
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelFibreInclusion Y 2) 2).hom (borelLambda Y ℂ 2) = 0 := by
  have hg : ∀ (t : ℂˣ) (y : Y), ContinuousMap.const Y PUnit.unit.{1} (t • y) =
      t • ContinuousMap.const Y PUnit.unit.{1} y := fun _ _ => rfl
  have h1 : borelLambda Y ℂ 2 =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap (ContinuousMap.const Y PUnit.unit.{1}) hg 2) 2).hom
        (borelLambda PUnit.{1} ℂ 2) := by
    refine (borelRestriction_borelLambda_two (ContinuousMap.const Y PUnit.unit.{1}) hg).symm.trans ?_
    rw [borelRestriction_eq_singularCohomologyMap]
    rfl
  have h2 : borelFibreInclusion Y 2 ≫
      borelApproximationMap (ContinuousMap.const Y PUnit.unit.{1}) hg 2 =
      TopCat.const (borelFibreInclusion PUnit.{1} 2 PUnit.unit) := by
    rw [borelFibreInclusion_borelApproximationMap_comp]
    rfl
  have h3 : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Y 2 ≫
        borelApproximationMap (ContinuousMap.const Y PUnit.unit.{1}) hg 2) 2 = 0 := by
    rw [h2]
    exact TopCat.singularCohomologyMap_const_eq_zero (X := borelApproximation PUnit.{1} 2)
      (Y := TopCat.of Y) (borelFibreInclusion PUnit.{1} 2 PUnit.unit) two_ne_zero
  rw [h1]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (borelFibreInclusion Y 2)
      (borelApproximationMap (ContinuousMap.const Y PUnit.unit.{1}) hg 2) 2)) _).symm.trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h3) _)

/-- Over a point, the trivial lift gives `c₁^T = 0`. -/
theorem equivariantFirstChernClass_punit_weight_zero
    (P : PUnit.{1} → Type) {_ : ∀ y, AddCommGroup (P y)} {_ : ∀ y, Module ℂ (P y)}
    {_ : ∀ y, TopologicalSpace (P y)} {_ : TopologicalSpace (TotalSpace ℂ P)}
    {_ : FiberBundle ℂ P} {_ : VectorBundle ℂ ℂ P}
    (ρ : ∀ (t : ℂˣ) (y : PUnit.{1}), P y →L[ℂ] P (t • y))
    (hρ : ∀ (t : ℂˣ) (y : PUnit.{1}) (v : P y), HEq (ρ t y v) v)
    (h₁ : ∀ (y : PUnit.{1}) (v : P y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ P) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : P y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ P) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ P =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ P))) :
    equivariantFirstChernClass PUnit.{1} P ρ h₁ hₘ hc = 0 := by
  have hmem := mem_baseSet_trivializationAt ℂ P PUnit.unit.{1}
  let v0 : P PUnit.unit.{1} :=
    ((trivializationAt ℂ P PUnit.unit.{1}).continuousLinearEquivAt ℂ PUnit.unit.{1} hmem).symm 1
  have hv0 : v0 ≠ 0 := by
    intro h
    have h' := congrArg
      ((trivializationAt ℂ P PUnit.unit.{1}).continuousLinearEquivAt ℂ PUnit.unit.{1} hmem) h
    rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h'
    exact one_ne_zero h'
  refine equivariantFirstChernClass_eq_zero_of_equivariant_section P ρ h₁ hₘ hc
    (fun _ => v0) ?_ ?_ (fun _ => hv0)
  · exact continuous_of_discreteTopology
  · intro t y
    exact eq_of_heq (hρ t y v0)

/-- Over a point, the weight-one lift gives `c₁^T = λ`. -/
theorem equivariantFirstChernClass_punit_weight_one
    (P : PUnit.{1} → Type) {_ : ∀ y, AddCommGroup (P y)} {_ : ∀ y, Module ℂ (P y)}
    {_ : ∀ y, TopologicalSpace (P y)} {_ : TopologicalSpace (TotalSpace ℂ P)}
    {_ : FiberBundle ℂ P} {_ : VectorBundle ℂ ℂ P}
    (ρ : ∀ (t : ℂˣ) (y : PUnit.{1}), P y →L[ℂ] P (t • y))
    (hρ : ∀ (t : ℂˣ) (y : PUnit.{1}) (v : P y), HEq (ρ t y v) ((t : ℂ) • v))
    (h₁ : ∀ (y : PUnit.{1}) (v : P y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ P) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : P y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ P) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ P =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ P))) :
    equivariantFirstChernClass PUnit.{1} P ρ h₁ hₘ hc = borelLambda PUnit.{1} ℂ 2 := by
  have htriv : ∀ (t : ℂˣ) (y : PUnit.{1}), t • y = y := fun _ _ => rfl
  obtain ⟨l₁, lₘ, lc, hl⟩ := equivariantFirstChernClass_trivial_weight_one htriv
  obtain ⟨m₁, mₘ, mc, -⟩ := equivariantFirstChernClass_trivial_weight_neg_one htriv
  have hmem := mem_baseSet_trivializationAt ℂ P PUnit.unit.{1}
  let e : ∀ y : PUnit.{1}, P y ≃L[ℂ] ℂ := fun y =>
    (trivializationAt ℂ P y).continuousLinearEquivAt ℂ y (mem_baseSet_trivializationAt ℂ P y)
  have hsndC : Continuous (fun p : TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) => p.2) :=
    continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).continuous
  refine Eq.trans ?_ hl
  refine equivariantFirstChernClass_eq_of_equivariantIso
    (fun _ : PUnit.{1} => ℂ) P (fun _ : PUnit.{1} => ℂ)
    (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) l₁ lₘ lc ρ h₁ hₘ hc
    (fun u _ => ((u : ℂ)⁻¹) • ContinuousLinearMap.id ℂ ℂ) m₁ mₘ mc
    (fun _ => ContinuousLinearMap.mul ℂ ℂ) ?_ ?_ ?_ e ?_ ?_
  · exact (hsndC.comp (continuous_fst.comp continuous_subtypeVal)).mul
      (hsndC.comp (continuous_snd.comp continuous_subtypeVal))
  · intro t y v w
    have ht : (t : ℂ) ≠ 0 := Units.ne_zero t
    show ((t : ℂ) * v) * ((t : ℂ)⁻¹ * w) = v * w
    field_simp
  · intro y v w hv hw
    exact mul_ne_zero hv hw
  · have hcoord : Continuous (fun p : TotalSpace ℂ P => e p.1 p.2) := by
      have h0 : Continuous (fun p : TotalSpace ℂ P =>
          (trivializationAt ℂ P PUnit.unit.{1} p).2) :=
        ((trivializationAt ℂ P PUnit.unit.{1}).continuousOn.comp_continuous continuous_id
          (fun p => (trivializationAt ℂ P PUnit.unit.{1}).mem_source.2 hmem)).snd
      refine h0.congr fun p => ?_
      obtain ⟨⟨⟩, v⟩ := p
      rfl
    exact (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).symm.continuous.comp
      ((FiberBundle.continuous_proj ℂ P).prodMk hcoord)
  · intro t y v
    have h : ρ t y v = (t : ℂ) • v := eq_of_heq (hρ t y v)
    show e y (ρ t y v) = (t : ℂ) * e y v
    rw [h, map_smul, smul_eq_mul]

/-- **Weight-one twist.** Over a path-connected space with trivial `ℂˣ`-action, the lift of a
line bundle by the weight-one character has `c₁^T` equal to that of the fibrewise trivial lift
plus `λ`. -/
theorem equivariantFirstChernClass_eq_add_borelLambda_of_weight_one
    {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ ρ₀ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρ : ∀ (t : ℂˣ) (y : Y) (v : L y), HEq (ρ t y v) ((t : ℂ) • v))
    (hρ₀ : ∀ (t : ℂˣ) (y : Y) (v : L y), HEq (ρ₀ t y v) v)
    (h₁ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (h₁₀ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ₀ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ₀ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ₀ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ₀ s (t • y) (ρ₀ t y v)⟩)
    (hc₀ : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ₀ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    equivariantFirstChernClass Y L ρ h₁ hₘ hc =
      equivariantFirstChernClass Y L ρ₀ h₁₀ hₘ₀ hc₀ + borelLambda Y ℂ 2 := by
  obtain ⟨d, hdd⟩ : ∃ d : borelCohomology (ModuleCat.of ℂ ℂ) Y 2,
      d = equivariantFirstChernClass Y L ρ h₁ hₘ hc -
        equivariantFirstChernClass Y L ρ₀ h₁₀ hₘ₀ hc₀ := ⟨_, rfl⟩
  obtain ⟨x, c, hd⟩ := borelTrivialAction_degree_two Y htriv d
  have hsd : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Y 2) 2).hom d = 0 := by
    rw [hdd]
    refine (LinearMap.map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    exact singularCohomologyMap_borelFibreInclusion_equivariantFirstChernClass_eq Y L ρ ρ₀
      h₁ hₘ hc h₁₀ hₘ₀ hc₀
  have hsp : borelFibreInclusion Y 2 ≫ finiteModelProjection Y htriv 2 = 𝟙 (TopCat.of Y) := by
    ext y
    show finiteModelProjection Y htriv 2 (borelFibreInclusion Y 2 y) = y
    rw [borelFibreInclusion_apply]
    exact finiteModelProjection_mk Y htriv 2 _ y
  have hx : x = 0 := by
    have h := singularCohomologyMap_trivial_degree_two Y htriv d x c hd
      (borelFibreInclusion Y 2)
    rw [hsd, hsp, singularCohomologyMap_borelFibreInclusion_borelLambda_two, smul_zero,
      add_zero, TopCat.singularCohomologyMap_id] at h
    exact h.symm
  have hdc : d = c • borelLambda Y ℂ 2 := by
    refine DirectSum.of_injective
      (β := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2 ?_
    rw [hd, hx, map_zero, map_zero, zero_add, ← of_borelLambda_two Y ℂ]
    exact ((DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type))
      2).map_smul c _).symm
  have hc1 : c = 1 := by
    let a : Y := Classical.arbitrary Y
    have ha : ∀ (t : ℂˣ) (p : PUnit.{1}),
        ContinuousMap.const PUnit.{1} a (t • p) = t • ContinuousMap.const PUnit.{1} a p :=
      fun t _ => (htriv t a).symm
    have happ : ∀ (z z' : Y) (_ : z = z') (φ : L a →L[ℂ] L z) (ψ : L a →L[ℂ] L z')
        (_ : HEq φ ψ) (v : L a), HEq (φ v) (ψ v) := by
      intro z z' h φ ψ hh v
      subst h
      rw [eq_of_heq hh]
    have h3 := borelRestriction_point_degree_two Y htriv a ha d x c hd
    obtain ⟨p₁, pₘ, pc, hp⟩ :=
      (equivariantFirstChernClass_pullback_dual (ContinuousMap.const PUnit.{1} a) ha).1
        L ρ h₁ hₘ hc
    obtain ⟨q₁, qₘ, qc, hq⟩ :=
      (equivariantFirstChernClass_pullback_dual (ContinuousMap.const PUnit.{1} a) ha).1
        L ρ₀ h₁₀ hₘ₀ hc₀
    have h4 : (borelRestriction (ModuleCat.of ℂ ℂ) (ContinuousMap.const PUnit.{1} a) ha 2).hom
          (equivariantFirstChernClass Y L ρ h₁ hₘ hc) -
        (borelRestriction (ModuleCat.of ℂ ℂ) (ContinuousMap.const PUnit.{1} a) ha 2).hom
          (equivariantFirstChernClass Y L ρ₀ h₁₀ hₘ₀ hc₀) = c • borelLambda PUnit.{1} ℂ 2 := by
      refine (LinearMap.map_sub _ _ _).symm.trans ?_
      rw [← hdd]
      exact h3
    have h5 := (congrArg₂ (· - ·) hp hq).symm.trans h4
    have h6 : borelLambda PUnit.{1} ℂ 2 - 0 = c • borelLambda PUnit.{1} ℂ 2 := by
      refine Eq.trans ?_ h5
      refine congrArg₂ (· - ·)
        (equivariantFirstChernClass_punit_weight_one _ _ ?weight _ _ _).symm
        (equivariantFirstChernClass_punit_weight_zero _ _ ?zero _ _ _).symm
      case weight =>
        intro t y v
        refine (happ _ _ (ha t y) _ (ρ t a) ?_ v).trans (hρ t a v)
        exact cast_heq _ _
      case zero =>
        intro t y v
        refine (happ _ _ (ha t y) _ (ρ₀ t a) ?_ v).trans (hρ₀ t a v)
        exact cast_heq _ _
    have h3' : c • borelLambda PUnit.{1} ℂ 2 = borelLambda PUnit.{1} ℂ 2 := by
      rw [← h6, sub_zero]
    by_contra hne
    have h0 : (c - 1) • borelLambda PUnit.{1} ℂ 2 = 0 := by
      rw [sub_smul, one_smul, h3', sub_self]
    have h2 : borelLambda PUnit.{1} ℂ 2 = 0 :=
      (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
    refine borelLambda_punit_pow_ne_zero 1 ?_
    rw [pow_one, ← of_borelLambda_two PUnit.{1} ℂ, h2, map_zero]
  rw [hc1, one_smul] at hdc
  rw [← hdc, hdd]
  abel

end HodgeAtoms
