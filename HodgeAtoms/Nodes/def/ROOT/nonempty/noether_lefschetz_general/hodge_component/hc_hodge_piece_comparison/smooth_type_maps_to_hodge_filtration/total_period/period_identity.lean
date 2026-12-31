module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.smooth_triangle
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.global_sections_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti.top_open_simplex
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.singular_to_de_rham_j_eq
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti.ordinary_equiv_factorization
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint Opposite
open AlgebraicTopology.Singular
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

/-- Extending complex constants to complex constants does nothing. -/
private theorem fieldToComplexConstantSheafComplexInt_complex
    (X : Over (Spec (CommRingCat.of ℂ))) :
    fieldToComplexConstantSheafComplexInt ℂ X = 𝟙 _ := by
  have h00 : fieldToComplexConstantSheaf ℂ X = 𝟙 _ := by
    have e : AddCommGrpCat.ofHom (algebraMap ℂ ℂ).toAddMonoidHom =
        𝟙 (AddCommGrpCat.of ℂ) := by
      ext z
      rfl
    unfold fieldToComplexConstantSheaf
    rw [e, CategoryTheory.Functor.map_id]
  unfold fieldToComplexConstantSheafComplexInt
  rw [h00]
  simp
  rfl

/-- With complex coefficients, the constant-sheaf de Rham map is the map induced by the
constant augmentation of the holomorphic de Rham complex. -/
private theorem fieldToDeRham_complex
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom] (n : ℕ)
    (β : H^n(X; ℂ)) :
    fieldToDeRhamCohomologyLinear ℂ X n β =
      hypercohomologyMap X (constantsToHolomorphicDeRhamComplexInt X) n
        ((hypercohomologyAddEquivConstantCohomology ℂ X n).symm β) := by
  change hypercohomologyMap X (fieldToHolomorphicDeRhamComplexInt ℂ X) n
    ((hypercohomologyAddEquivConstantCohomology ℂ X n).symm β) = _
  unfold fieldToHolomorphicDeRhamComplexInt
  rw [fieldToComplexConstantSheafComplexInt_complex, hypercohomologyMap_comp_apply,
    hypercohomologyMap_id]
  rfl

/-- Two cycles whose underlying chains differ by a boundary have the same class. -/
private theorem homologyπ_eq_of_iCycles_eq_add_d (K : CochainComplex AddCommGrpCat.{0} ℤ)
    (i n : ℤ) (a z : K.cycles n) (w : K.X i)
    (h : K.iCycles n a = K.iCycles n z + K.d i n w) :
    K.homologyπ n a = K.homologyπ n z := by
  have h1 : a = z + K.toCycles i n w := by
    apply (AddCommGrpCat.mono_iff_injective (K.iCycles n)).1 inferInstance
    rw [map_add, h]
    congr 1
    exact (ConcreteCategory.congr_hom (K.toCycles_i i n) w).symm
  have h2 : K.homologyπ n (K.toCycles i n w) = 0 :=
    ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i n) w
  rw [h1, map_add, h2, add_zero]

/-- A chain killed by the differential underlies a cycle. -/
private theorem exists_cycle_of_d_eq_zero (C : ChainComplex (ModuleCat.{0} ℂ) ℕ) (n : ℕ)
    (z : C.X n) (hz : (C.d n ((ComplexShape.down ℕ).next n)).hom z = 0) :
    ∃ ζ : C.cycles n, (C.iCycles n).hom ζ = z :=
  ⟨C.cyclesMk z _ rfl hz, C.i_cyclesMk _ _ _ _⟩

/-- A square of rational maps which commutes commutes after extending scalars to `ℂ`. -/
private theorem liftBaseChange_baseChange_eq {V W N M : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [AddCommGroup N] {_ : Module ℚ N} [Module ℂ N]
    {_ : IsScalarTower ℚ ℂ N} [AddCommGroup M] {_ : Module ℚ M} [Module ℂ M]
    [IsScalarTower ℚ ℂ M]
    (e : V ≃ₗ[ℚ] W) (r : V →ₗ[ℚ] N) (f : W →ₗ[ℚ] M) (G : N →ₗ[ℂ] M)
    (h : ∀ v, f (e v) = G (r v)) (t : ℂ ⊗[ℚ] V) :
    LinearMap.liftBaseChange ℂ f (LinearEquiv.baseChange ℚ ℂ V W e t) =
      G (LinearMap.liftBaseChange ℂ r t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul z v =>
    rw [LinearEquiv.baseChange_tmul, LinearMap.liftBaseChange_tmul,
      LinearMap.liftBaseChange_tmul, map_smul, h]

set_option maxRecDepth 4096 in
-- the two forms of singular cohomology agree only after deep unfolding
/-- The comparison from singular cohomology to de Rham hypercohomology is computed by
the complex constant sheaf: it is the constant-sheaf de Rham map applied to the class
matching the singular class under the complex constant-sheaf comparison. -/
private theorem singularToDeRham_complexConstant
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (n : ℕ)
    (α : (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) n) :
    singularToDeRhamComparison X n α =
      fieldToDeRhamCohomologyLinear ℂ X n
        ((TwistInvariance.complexConstantSheafSingularCohomologyEquiv X n).symm
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1.symm).toLinearEquiv α)) := by
  letI : T2Space (ComplexPoint X) := IsProjective.complexPoint_t2Space
  letI : ∀ U : Opens (ComplexPoint X), ParacompactSpace U := fun U => openParacompactSpace X U
  have hF : ∀ x : H^n(X; ℚ),
      fieldToDeRhamCohomologyLinear ℚ X n x =
        fieldToDeRhamCohomologyLinear ℂ X n
          ((hypercohomologyAddEquivConstantCohomology ℂ X n)
            (fieldToComplexCohomology ℚ X n x)) := by
    intro x
    change hypercohomologyMap X (fieldToHolomorphicDeRhamComplexInt ℚ X) n
        ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm x) =
      hypercohomologyMap X (fieldToHolomorphicDeRhamComplexInt ℂ X) n
        ((hypercohomologyAddEquivConstantCohomology ℂ X n).symm
          ((hypercohomologyAddEquivConstantCohomology ℂ X n)
            (hypercohomologyMap X (fieldToComplexConstantSheafComplexInt ℚ X) n
              ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm x))))
    rw [AddEquiv.symm_apply_apply]
    unfold fieldToHolomorphicDeRhamComplexInt
    rw [fieldToComplexConstantSheafComplexInt_complex, hypercohomologyMap_comp_apply,
      hypercohomologyMap_comp_apply, hypercohomologyMap_id]
    rfl
  rw [singularToDeRhamComparison_eq]
  refine (LinearEquiv.trans_apply _).trans ?_
  refine (LinearEquiv.trans_apply _).trans ?_
  refine (LinearEquiv.trans_apply _).trans ?_
  generalize (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
    (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1.symm).toLinearEquiv α) = w
  obtain ⟨t, ht⟩ :=
    (bijective_liftBaseChange_rationalToComplexBettiCoefficients X n).2 w
  subst ht
  erw [LinearEquiv.ofBijective_symm_apply_apply]
  haveI : IsScalarTower ℚ ℂ (H_dR^(n : ℤ)(X)) := IsScalarTower.of_algebraMap_smul fun q x => by
    rw [eq_ratCast]
    exact Rat.cast_smul_eq_qsmul ℂ q x
  refine liftBaseChange_baseChange_eq _ _ _
    ((fieldToDeRhamCohomologyLinear ℂ X n).comp
      (TwistInvariance.complexConstantSheafSingularCohomologyEquiv X n).symm.toLinearMap)
    (fun y => ?_) t
  letI : Module ℚ (H^n(X; ℂ)) := Module.compHom _ (algebraMap ℚ ℂ)
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let eULiftQ :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℚ T).1).toLinearEquiv
  let x : H^n(X; ℚ) := (rationalCohomologyLinearEquivSingularCohomology X n).symm
    (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso ℚ T)).toLinearEquiv (eULiftQ y))
  have hQ : eULiftQ.symm ((cochainModelComparison ℚ T n).toLinearEquiv
      (rationalCohomologyLinearEquivSingularCohomology X n x)) = y := by
    apply (LinearEquiv.symm_apply_eq _).2
    simp only [x, LinearEquiv.apply_symm_apply]
    rw [cochainModelComparison_eq_homologyMapIso]
    exact Iso.hom_inv_id_apply
      (HomologicalComplex.homologyMapIso (bettiHcCochainIso ℚ T) n) (eULiftQ y)
  have hC : TwistInvariance.complexConstantSheafSingularCohomologyEquiv X n
      ((hypercohomologyAddEquivConstantCohomology ℂ X n)
        (fieldToComplexCohomology ℚ X n x)) =
      ((rationalToComplexBettiCoefficients T).1.2.1 n).hom y :=
    (TwistInvariance.rationalToComplexSheafCoefficientCompatibility X n x).trans
      (congrArg _ hQ)
  change fieldToDeRhamCohomologyLinear ℚ X n x =
    fieldToDeRhamCohomologyLinear ℂ X n
      ((TwistInvariance.complexConstantSheafSingularCohomologyEquiv X n).symm
        (((rationalToComplexBettiCoefficients T).1.2.1 n).hom y))
  rw [← hC, LinearEquiv.symm_apply_apply]
  exact hF x

/-- A singular cocycle class of `T`, read in the raw singular cochain presheaf on the top
open subset, is represented by the same cochain transported along the identification of the
chains of the top open subset with the chains of `T`. -/
private theorem exists_rawCycle (T : TopCat.{0}) (n : ℕ)
    (ψ : (T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).cycles n) :
    ∃ c : (globalRawSingularCochainComplex ℂ T).cycles n,
      ordinarySingularCohomologyEquivGlobalRaw ℂ T n
          ((cochainModelComparison ℂ T n).inv
            ((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ)).homologyπ n ψ)) =
        (globalRawSingularCochainComplex ℂ T).homologyπ n c ∧
      ∀ v : (TopOpenSingularChainComplex ℂ T).X n,
        (show Module.Dual ℂ ((TopOpenSingularChainComplex ℂ T).X n) from
            (globalRawSingularCochainComplex ℂ T).iCycles n c) v =
          ((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ)).iCycles n ψ).hom
            (((SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusionTopIso T).hom)
              (ModuleCat.of ℂ ℂ)).f n).hom v) := by
  let F := forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}
  let A := (TopOpenSingularChainComplex ℂ T).linearDualCochainComplex
  let ψ1 := HomologicalComplex.cyclesMap (bettiHcCochainIso ℂ T).hom n ψ
  let ψ2 := HomologicalComplex.cyclesMap (singularCochainComplexIsoTopOpen ℂ T).hom n ψ1
  let ψ3 := ((A.sc n).mapCyclesIso F).inv ψ2
  let c := HomologicalComplex.cyclesMap (globalRawSingularCochainComplexIso ℂ T).inv n ψ3
  have h1 : (cochainModelComparison ℂ T n).inv
      ((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ)).homologyπ n ψ) =
      (SingularCochainComplex ℂ T).homologyπ n ψ1 := by
    rw [cochainModelComparison_eq_homologyMapIso]
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (bettiHcCochainIso ℂ T).hom n) ψ
  have h2 : HomologicalComplex.homologyMap (singularCochainComplexIsoTopOpen ℂ T).hom n
      ((SingularCochainComplex ℂ T).homologyπ n ψ1) = A.homologyπ n ψ2 :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (singularCochainComplexIsoTopOpen ℂ T).hom n) ψ1
  have h3 : ((A.sc n).mapHomologyIso F).inv (A.homologyπ n ψ2) =
      (topOpenForgottenSingularCochainComplex ℂ T).homologyπ n ψ3 :=
    ConcreteCategory.congr_hom
      (ShortComplex.map_homologyπ_comp_mapHomologyIso_inv (A.sc n) F) ψ2
  have h4 : HomologicalComplex.homologyMap (globalRawSingularCochainComplexIso ℂ T).inv n
      ((topOpenForgottenSingularCochainComplex ℂ T).homologyπ n ψ3) =
      (globalRawSingularCochainComplex ℂ T).homologyπ n c :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        (globalRawSingularCochainComplexIso ℂ T).inv n) ψ3
  refine ⟨c, ?_, ?_⟩
  · rw [h1, TwistInvariance.ordinarySingularCohomologyEquivGlobalRaw_factorization]
    change HomologicalComplex.homologyMap (globalRawSingularCochainComplexIso ℂ T).inv n
      (((A.sc n).mapHomologyIso F).inv
        (HomologicalComplex.homologyMap (singularCochainComplexIsoTopOpen ℂ T).hom n
          ((SingularCochainComplex ℂ T).homologyπ n ψ1))) = _
    rw [h2, h3, h4]
  · intro v
    have i1 : (SingularCochainComplex ℂ T).iCycles n ψ1 =
        (bettiHcCochainIso ℂ T).hom.f n
          ((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ)).iCycles n ψ) :=
      ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (bettiHcCochainIso ℂ T).hom n) ψ
    have i2 : A.iCycles n ψ2 = (singularCochainComplexIsoTopOpen ℂ T).hom.f n
        ((SingularCochainComplex ℂ T).iCycles n ψ1) :=
      ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (singularCochainComplexIsoTopOpen ℂ T).hom n) ψ1
    have i3 : (topOpenForgottenSingularCochainComplex ℂ T).iCycles n ψ3 =
        F.map (A.iCycles n) ψ2 :=
      ConcreteCategory.congr_hom
        (ShortComplex.mapCyclesIso_inv_comp_iCycles (A.sc n) F) ψ2
    have i4 : (globalRawSingularCochainComplex ℂ T).iCycles n c =
        (globalRawSingularCochainComplexIso ℂ T).inv.f n
          ((topOpenForgottenSingularCochainComplex ℂ T).iCycles n ψ3) :=
      ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (globalRawSingularCochainComplexIso ℂ T).inv n) ψ3
    have i5 : ∀ y : (topOpenForgottenSingularCochainComplex ℂ T).X n,
        (globalRawSingularCochainComplexIso ℂ T).inv.f n y = y := by
      intro y
      have h := globalRawSingularCochainComplexIso_hom_f_apply ℂ T n
        ((globalRawSingularCochainComplexIso ℂ T).inv.f n y)
      have h' : (globalRawSingularCochainComplexIso ℂ T).hom.f n
          ((globalRawSingularCochainComplexIso ℂ T).inv.f n y) = y :=
        ConcreteCategory.congr_hom
          (congrArg (fun φ => HomologicalComplex.Hom.f φ n)
            (globalRawSingularCochainComplexIso ℂ T).inv_hom_id) y
      exact h.symm.trans h'
    rw [i4, i5, i3]
    change (show Module.Dual ℂ ((TopOpenSingularChainComplex ℂ T).X n) from
      A.iCycles n ψ2) v = _
    set χ := (T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ)).iCycles n ψ with hχ
    have i6 : (SingularCochainComplex ℂ T).iCycles n ψ1 = χ.hom :=
      i1.trans (bettiHcCochainIso_hom_f_apply ℂ T n χ)
    rw [i2, i6]
    have key : ModuleCat.ofHom (show Module.Dual ℂ ((TopOpenSingularChainComplex ℂ T).X n) from
        (singularCochainComplexIsoTopOpen ℂ T).hom.f n χ.hom) =
        (SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusionTopIso T).hom)
          (ModuleCat.of ℂ ℂ)).f n ≫ χ := by
      apply SSet.chainComplex_hom_ext
      intro σ
      ext
      rw [← Category.assoc, SSet.ι_chainComplexMap_f]
      exact TwistInvariance.singularCochainComplexIsoTopOpen_simplex ℂ T n χ.hom σ
    exact congrArg (fun f => f.hom v) key

/-- A linear functional on the chains of a chain complex of complex vector spaces which
vanishes on cycles is a coboundary. -/
private theorem exists_eq_comp_d_of_vanishes_on_cycles
    (C : ChainComplex (ModuleCat.{0} ℂ) ℕ) (m : ℕ) (ξ : Module.Dual ℂ (C.X (m + 1)))
    (hξ : ∀ z, (C.d (m + 1) m).hom z = 0 → ξ z = 0) :
    ∃ h : Module.Dual ℂ (C.X m), ξ = h ∘ₗ (C.d (m + 1) m).hom := by
  let d := (C.d (m + 1) m).hom
  have hker : LinearMap.ker d ≤ LinearMap.ker ξ := fun z hz => hξ z hz
  let g : LinearMap.range d →ₗ[ℂ] ℂ :=
    (LinearMap.ker d).liftQ ξ hker ∘ₗ d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨h, hh⟩ := g.exists_extend
  refine ⟨h, LinearMap.ext fun z => ?_⟩
  have h1 := LinearMap.congr_fun hh ⟨d z, LinearMap.mem_range_self d z⟩
  have h2 : d.quotKerEquivRange.symm ⟨d z, LinearMap.mem_range_self d z⟩ =
      Submodule.Quotient.mk z := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, g, LinearEquiv.coe_coe, h2,
    Submodule.liftQ_apply] at h1
  exact h1.symm

/-- Extension by zero commutes with an additive functor compatibly with cycle classes. -/
private theorem mapExtend_cycles_homologyπ {C D : Type*} [Category C] [Abelian C]
    [Category D] [Abelian D] (F : C ⥤ D) [F.Additive] (S : CochainComplex C ℕ) (n : ℕ) :
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S).extendCyclesIso
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
      HomologicalComplex.cyclesMap
        (HomologicalComplex.mapExtendCanonicalIso F S ComplexShape.embeddingUpNat).inv
          (n : ℤ) ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (S.extend ComplexShape.embeddingUpNat)).homologyπ (n : ℤ) ≫
      HomologicalComplex.homologyMap
        (HomologicalComplex.mapExtendCanonicalIso F S ComplexShape.embeddingUpNat).hom
          (n : ℤ) ≫
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S).extendHomologyIso
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom =
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S).homologyπ n := by
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    ← HomologicalComplex.cyclesMap_comp_assoc, Iso.inv_hom_id,
    HomologicalComplex.cyclesMap_id, Category.id_comp,
    HomologicalComplex.homologyπ_extendHomologyIso_hom, Iso.inv_hom_id_assoc]

/-- Extension by zero commutes with an additive functor compatibly with the underlying
cochains of cycles. -/
private theorem mapExtend_cycles_iCycles {C D : Type*} [Category C] [Abelian C]
    [Category D] [Abelian D] (F : C ⥤ D) [F.Additive] (S : CochainComplex C ℕ) (n : ℕ) :
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S).extendCyclesIso
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
      HomologicalComplex.cyclesMap
        (HomologicalComplex.mapExtendCanonicalIso F S ComplexShape.embeddingUpNat).inv
          (n : ℤ) ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (S.extend ComplexShape.embeddingUpNat)).iCycles (n : ℤ) =
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S).iCycles n ≫
        F.map (S.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv := by
  have hef : (HomologicalComplex.mapExtendCanonicalIso F S ComplexShape.embeddingUpNat).inv.f
        (n : ℤ) =
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S).extendXIso
        ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom ≫
      F.map (S.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv := by
    rw [← cancel_epi ((HomologicalComplex.mapExtendCanonicalIso F S
        ComplexShape.embeddingUpNat).hom.f (n : ℤ)), ← HomologicalComplex.comp_f,
      Iso.hom_inv_id, HomologicalComplex.id_f, HomologicalComplex.mapExtendCanonicalIso_hom_f F S
        ComplexShape.embeddingUpNat (i := n) (j := (n : ℤ)) rfl, Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    rw [← F.map_comp, Iso.hom_inv_id, F.map_id]
    rfl
  rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.extendCyclesIso_inv_iCycles_assoc,
    hef]
  erw [Iso.inv_hom_id_assoc]

section SmoothGlobal

variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]

/-- Restriction to smooth cochains, on the global section of a continuous cochain. -/
private theorem continuousToSmooth_globalSection (n : ℕ)
    (w : (singularCochainPresheaf ℂ (TopCat.of Y) n).obj (op ⊤)) :
    (((singularCochainSheafComplex ℂ (TopCat.of Y)).extendXIso ComplexShape.embeddingUpNat
          (i := n) (i' := (n : ℤ)) rfl).inv ≫
        (continuousToSmoothCochainSheafComplexInt (d := d) (Y := Y)).f (n : ℤ)).hom.app (op ⊤)
      ((toSheafify (Opens.grothendieckTopology (TopCat.of Y))
        (singularCochainPresheaf ℂ (TopCat.of Y) n)).app (op ⊤) w) =
    (((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso ComplexShape.embeddingUpNat
        (i := n) (i' := (n : ℤ)) rfl).inv.hom.app (op ⊤))
      (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat).unit.app (smoothCochainPresheaf (d := d) (Y := Y) n)).app (op ⊤)
        ((continuousToSmoothCochainPresheafMap (d := d) (Y := Y) n).app (op ⊤) w)) := by
  have h2 : ((singularCochainSheafComplex ℂ (TopCat.of Y)).extendXIso
        ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv ≫
        (continuousToSmoothCochainSheafComplexInt (d := d) (Y := Y)).f (n : ℤ) =
      (continuousToSmoothCochainSheafComplexNat (d := d) (Y := Y)).f n ≫
        ((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso
          ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv := by
    rw [continuousToSmoothCochainSheafComplexInt_eq,
      HomologicalComplex.extendMap_f _ _ (i := n) (i' := (n : ℤ)) rfl]
    erw [Iso.inv_hom_id_assoc]
  rw [h2, continuousToSmoothCochainSheafComplexNat_f]
  refine congrArg (((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso
    ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv.hom.app (op ⊤)) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
      AddCommGrpCat).unit.naturality (continuousToSmoothCochainPresheafMap
        (d := d) (Y := Y) n)) (op ⊤)) w).symm

/-- The differential of the global section of a smooth cochain is the global section of
its coboundary. -/
private theorem smoothGlobalSection_d (m : ℕ)
    (h : (smoothCochainPresheaf (d := d) (Y := Y) m).obj (op ⊤)) :
    (((smoothCochainSheafComplexInt (d := d) (Y := Y)).d (m : ℤ) ((m + 1 : ℕ) : ℤ)).hom.app
        (op ⊤))
      ((((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso ComplexShape.embeddingUpNat
          (i := m) (i' := (m : ℤ)) rfl).inv.hom.app (op ⊤))
        (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat).unit.app (smoothCochainPresheaf (d := d) (Y := Y) m)).app (op ⊤) h)) =
    (((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso ComplexShape.embeddingUpNat
        (i := m + 1) (i' := ((m + 1 : ℕ) : ℤ)) rfl).inv.hom.app (op ⊤))
      (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat).unit.app (smoothCochainPresheaf (d := d) (Y := Y) (m + 1))).app (op ⊤)
        ((smoothCochainCoboundary (d := d) (Y := Y) m).app (op ⊤) h)) := by
  have h1 : ((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso
          ComplexShape.embeddingUpNat (i := m) (i' := (m : ℤ)) rfl).inv ≫
        (smoothCochainSheafComplexInt (d := d) (Y := Y)).d (m : ℤ) ((m + 1 : ℕ) : ℤ) =
      (presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).map
          (smoothCochainCoboundary (d := d) (Y := Y) m) ≫
        ((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso
          ComplexShape.embeddingUpNat (i := m + 1) (i' := ((m + 1 : ℕ) : ℤ)) rfl).inv := by
    rw [HomologicalComplex.extend_d_eq (smoothCochainSheafComplexNat (d := d) (Y := Y))
        ComplexShape.embeddingUpNat (i' := (m : ℤ)) (j' := ((m + 1 : ℕ) : ℤ))
        (i := m) (j := m + 1) rfl rfl,
      smoothCochainSheafComplexNat_d]
    erw [Iso.inv_hom_id_assoc]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun k => k.hom) h1) (op ⊤)) _).trans ?_
  refine congrArg (((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso
    ComplexShape.embeddingUpNat (i := m + 1) (i' := ((m + 1 : ℕ) : ℤ)) rfl).inv.hom.app
      (op ⊤)) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
      AddCommGrpCat).unit.naturality (smoothCochainCoboundary
        (d := d) (Y := Y) m)) (op ⊤)) h).symm

/-- Two global cycles coming from smooth cochains which agree on all cycles have the same
class. -/
private theorem homologyπ_eq_of_eq_on_cycles (n : ℕ)
    (f g : (smoothCochainPresheaf (d := d) (Y := Y) n).obj (op ⊤))
    (hfg : ∀ v : ((smoothOpenChainComplexFunctor (d := d) (Y := Y)).obj ⊤).X n,
      (((smoothOpenChainComplexFunctor (d := d) (Y := Y)).obj ⊤).d n
        ((ComplexShape.down ℕ).next n)).hom v = 0 →
      (show Module.Dual ℂ (((smoothOpenChainComplexFunctor (d := d) (Y := Y)).obj ⊤).X n)
        from f) v =
      (show Module.Dual ℂ (((smoothOpenChainComplexFunctor (d := d) (Y := Y)).obj ⊤).X n)
        from g) v)
    (a z : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of Y)
      (smoothCochainSheafComplexInt (d := d) (Y := Y))).cycles (n : ℤ))
    (ha : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of Y)
        (smoothCochainSheafComplexInt (d := d) (Y := Y))).iCycles (n : ℤ) a =
      (((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso ComplexShape.embeddingUpNat
          (i := n) (i' := (n : ℤ)) rfl).inv.hom.app (op ⊤))
        (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat).unit.app (smoothCochainPresheaf (d := d) (Y := Y) n)).app (op ⊤) f))
    (hz : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of Y)
        (smoothCochainSheafComplexInt (d := d) (Y := Y))).iCycles (n : ℤ) z =
      (((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso ComplexShape.embeddingUpNat
          (i := n) (i' := (n : ℤ)) rfl).inv.hom.app (op ⊤))
        (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat).unit.app (smoothCochainPresheaf (d := d) (Y := Y) n)).app (op ⊤) g)) :
    (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of Y)
        (smoothCochainSheafComplexInt (d := d) (Y := Y))).homologyπ (n : ℤ) a =
      (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of Y)
        (smoothCochainSheafComplexInt (d := d) (Y := Y))).homologyπ (n : ℤ) z := by
  obtain _ | m := n
  · have hfg' : f = g := by
      refine LinearMap.ext fun v => hfg v ?_
      rw [HomologicalComplex.shape _ _ _ (by simp)]
      rfl
    subst hfg'
    refine congrArg _ ?_
    apply (AddCommGrpCat.mono_iff_injective ((TopCat.Sheaf.globalSectionsComplexInt
      (TopCat.of Y) (smoothCochainSheafComplexInt (d := d) (Y := Y))).iCycles
        ((0 : ℕ) : ℤ))).1 inferInstance
    exact ha.trans hz.symm
  · let C := (smoothOpenChainComplexFunctor (d := d) (Y := Y)).obj ⊤
    let f' : Module.Dual ℂ (C.X (m + 1)) := f
    let g' : Module.Dual ℂ (C.X (m + 1)) := g
    obtain ⟨h, hh⟩ := exists_eq_comp_d_of_vanishes_on_cycles C m (f' - g') (fun v hv => by
      rw [LinearMap.sub_apply, sub_eq_zero]
      refine hfg v ?_
      rw [ChainComplex.next_nat_succ]
      exact hv)
    let δh : (smoothCochainPresheaf (d := d) (Y := Y) (m + 1)).obj (op ⊤) :=
      (smoothCochainCoboundary (d := d) (Y := Y) m).app (op ⊤) h
    have hf : f = g + δh := by
      have e : (show Module.Dual ℂ (C.X (m + 1)) from δh) = f' - g' := hh.symm
      change f' = g' + (show Module.Dual ℂ (C.X (m + 1)) from δh)
      rw [e, add_sub_cancel]
    refine homologyπ_eq_of_iCycles_eq_add_d _ (m : ℤ) _ a z
      ((((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso ComplexShape.embeddingUpNat
          (i := m) (i' := (m : ℤ)) rfl).inv.hom.app (op ⊤))
        (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat).unit.app (smoothCochainPresheaf (d := d) (Y := Y) m)).app (op ⊤) h)) ?_
    refine ha.trans ?_
    rw [hf, map_add, map_add]
    exact congrArg₂ (· + ·) hz.symm (smoothGlobalSection_d (d := d) (Y := Y) m h).symm

end SmoothGlobal

/-- A raw singular cocycle representing the de Rham comparison class of a closed form
integrates that form on every smooth cycle. -/
private theorem rawCycle_eq_integration_on_cycles {d : ℕ} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [T2Space Y] [SigmaCompactSpace Y] (n : ℕ)
    (φ : TauCeti.complexClosedForms 𝓘(ℝ, Fin d → ℂ) Y n)
    (ψ : ((TopCat.of Y).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).cycles n)
    (hψ : ((TopCat.of Y).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ)).homologyπ n ψ =
      complexDeRhamComparison 𝓘(ℝ, Fin d → ℂ) Y n
        (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, Fin d → ℂ) n φ))
    (w : (singularCochainPresheaf ℂ (TopCat.of Y) n).obj (op ⊤))
    (hw : ∀ v : (TopOpenSingularChainComplex ℂ (TopCat.of Y)).X n,
      (show Module.Dual ℂ ((TopOpenSingularChainComplex ℂ (TopCat.of Y)).X n) from w) v =
        (((TopCat.of Y).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ)).iCycles n ψ).hom
          (((SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusionTopIso (TopCat.of Y)).hom)
            (ModuleCat.of ℂ ℂ)).f n).hom v))
    (v : ((smoothOpenChainComplexFunctor (d := d) (Y := Y)).obj ⊤).X n)
    (hv : (((smoothOpenChainComplexFunctor (d := d) (Y := Y)).obj ⊤).d n
      ((ComplexShape.down ℕ).next n)).hom v = 0) :
    (show Module.Dual ℂ (((smoothOpenChainComplexFunctor (d := d) (Y := Y)).obj ⊤).X n) from
        (continuousToSmoothCochainPresheafMap (d := d) (Y := Y) n).app (op ⊤) w) v =
      (TauCeti.integrationCochain (R := ℂ)
        (TauCeti.SmoothForm.mpullback
          (Subtype.val : ↥(⊤ : Opens Y) → Y)
          (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤)) φ.val).val).hom v := by
  obtain ⟨ζ, hζ⟩ := exists_cycle_of_d_eq_zero _ n v hv
  have hval : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (Subtype.val : ↥(⊤ : Opens Y) → Y) := contMDiff_subtypeVal
  let vm := SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
    (I := 𝓘(ℝ, Fin d → ℂ)) (J := 𝓘(ℝ, Fin d → ℂ))
    (Subtype.val : ↥(⊤ : Opens Y) → Y) hval) (ModuleCat.of ℂ ℂ)
  let ιY := SSet.chainComplexMap
    (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) Y).ι (ModuleCat.of ℂ ℂ)
  let w' := HomologicalComplex.cyclesMap vm n ζ
  have hw' := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i vm n) ζ
  have p := complexDeRhamComparison_period 𝓘(ℝ, Fin d → ℂ) Y n φ w'
  rw [← hψ, TauCeti.smoothSingularHomologyIso_hom] at p
  have h7 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ιY n) w'
  have h8 := ConcreteCategory.congr_hom (TopCat.singularKronecker_homologyπ
    (TopCat.of Y) ℂ n ψ) (HomologicalComplex.cyclesMap ιY n w')
  have h9 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ιY n) w'
  have h10 := ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k n)
    (TauCeti.chainComplexMap_smoothSingularSubcomplexMap_ι
      (I := 𝓘(ℝ, Fin d → ℂ)) (J₁ := 𝓘(ℝ, Fin d → ℂ)) hval (ModuleCat.of ℂ ℂ))) v
  have h11 := TauCeti.integrationCochain_chainComplexMap_apply hval φ.val.val v
  have hfv : (show Module.Dual ℂ (((smoothOpenChainComplexFunctor (d := d) (Y := Y)).obj ⊤).X n)
        from (continuousToSmoothCochainPresheafMap (d := d) (Y := Y) n).app (op ⊤) w) v =
      (((TopCat.of Y).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ)).iCycles n ψ).hom
        (((SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusionTopIso
          (TopCat.of Y)).hom) (ModuleCat.of ℂ ℂ)).f n).hom
          (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ)
            ↥(⊤ : Opens Y)).ι (ModuleCat.of ℂ ℂ)).f n).hom v)) := by
    exact (LinearMap.congr_fun (continuousToSmoothCochainPresheafMap_app
      (d := d) (Y := Y) n (op ⊤) w) v).trans (hw _)
  have hw'' : (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) Y : SSet).chainComplex
        (ModuleCat.of ℂ ℂ)).iCycles n).hom w' = (vm.f n).hom v :=
    hw'.trans (congrArg (vm.f n).hom hζ)
  rw [hfv]
  refine (congrArg _ h10.symm).trans ?_
  refine Eq.trans ?_ (h11.trans (by rw [TauCeti.SmoothForm.coe_mpullback]))
  refine Eq.trans ?_ (congrArg _ hw'')
  refine Eq.trans ?_ p
  refine Eq.trans ?_ (congrArg _ h7.symm)
  refine Eq.trans ?_ h8.symm
  exact congrArg _ ((congrArg (ιY.f n).hom hw''.symm).trans h9.symm)

/-- The de Rham comparison class of a closed smooth form, pushed along any map of complexes
which carries the constant augmentation to smooth singular cochains, is the global-section
class of the integration cochain of the form. -/
@[blueprint "smooth_type_native_total_period_identity"]
theorem smoothType_periodIdentity
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom]
    [IsManifold 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) ∞ (ComplexPoint X)]
    [T2Space (ComplexPoint X)] [SigmaCompactSpace (ComplexPoint X)]
    (n : ℕ)
    (φ : TauCeti.complexClosedForms 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ)
      (ComplexPoint X) n)
    (B : CochainComplex (AnalyticAdditiveSheaf X) ℤ)
    (j : holomorphicDeRhamComplexInt X ⟶ B)
    (τ : B ⟶ smoothCochainSheafComplexInt
      (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))
    (hτ : constantsToHolomorphicDeRhamComplexInt X ≫ j ≫ τ =
      constantsToSmoothCochainSheafComplexInt
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))
    (flS : ∀ q, ((smoothCochainSheafComplexInt
      (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)).X q).IsFlasque)
    [CochainComplex.IsStrictlyGE (smoothCochainSheafComplexInt
      (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)) 0]
    (x : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (smoothCochainSheafComplexInt
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))).X (n : ℤ))
    (hx : x = (((smoothCochainSheafComplexNat
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)).extendXIso
          ComplexShape.embeddingUpNat (i := n) rfl).inv.hom.app (op ⊤))
      (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          AddCommGrpCat).unit.app
        (smoothCochainPresheaf (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)
          n)).app (op ⊤)
        ((TauCeti.integrationCochain (R := ℂ)
          (TauCeti.SmoothForm.mpullback
            (Subtype.val : ↥(⊤ : Opens (ComplexPoint X)) → ComplexPoint X)
            (contMDiff_subtypeVal
              (I := 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ)) (U := ⊤)) φ.val).val).hom)))
    (z : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (smoothCochainSheafComplexInt
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))).cycles (n : ℤ))
    (hz : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (smoothCochainSheafComplexInt
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))).iCycles (n : ℤ) z = x) :
    hypercohomologyAddEquivGlobalSections X
        (smoothCochainSheafComplexInt
          (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)) 0 flS (n : ℤ)
        (hypercohomologyMap X τ (n : ℤ) (hypercohomologyMap X j (n : ℤ)
          (singularToDeRhamComparison X n
            (complexDeRhamComparison 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ)
              (ComplexPoint X) n
              (TauCeti.complexDeRhamCohomology.mk
                𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) n φ))))) =
      (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
        (smoothCochainSheafComplexInt
          (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))).homologyπ (n : ℤ) z := by
  letI : ∀ V : Opens (ComplexPoint X), ParacompactSpace V :=
    ComplexPoint.openParacompactSpace X
  letI : (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
      (TopCat.of (ComplexPoint X))).Additive :=
    (fun (Y : TopCat) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive))
        (TopCat.of (ComplexPoint X))
  set α := complexDeRhamComparison 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ)
    (ComplexPoint X) n (TauCeti.complexDeRhamCohomology.mk
      𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) n φ) with hα
  rw [singularToDeRham_complexConstant]
  set β := (TwistInvariance.complexConstantSheafSingularCohomologyEquiv X n).symm
    (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1.symm).toLinearEquiv α) with hβ
  rw [fieldToDeRham_complex, ← hypercohomologyMap_comp_apply,
    ← hypercohomologyMap_comp_apply, hτ,
    ← constantsToSingular_comp_continuousToSmooth (X := X)]
  erw [hypercohomologyMap_comp_apply]
  have hSing : ∀ q, ((singularCochainSheafComplexInt X ℂ).X q).IsFlasque :=
    TopCat.Sheaf.extendNat_term_isFlasque
      (singularCochainSheafComplex ℂ (TopCat.of (ComplexPoint X))) fun m =>
        singularCochainSheaf_isFlasque_of_opens_paracompact (R := ℂ)
          (X := TopCat.of (ComplexPoint X)) m
  refine (hypercohomologyAddEquivGlobalSections_naturality X
    (singularCochainSheafComplexInt X ℂ) _ 0 0 hSing flS
    (continuousToSmoothCochainSheafComplexInt
      (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)) (n : ℤ) _).trans ?_
  have hhead : TwistInvariance.singularHeadComparison ℂ X n β =
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint X)) n).inv α := by
    have h : ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1.symm).toLinearEquiv α =
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1.symm).toLinearEquiv
          ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X)) n).hom
            (TwistInvariance.singularHeadComparison ℂ X n β)) :=
      (LinearEquiv.apply_symm_apply
        (TwistInvariance.complexConstantSheafSingularCohomologyEquiv X n) _).symm.trans
        (TwistInvariance.complexConstantSheafSingularCohomologyEquiv_apply X n β)
    rw [LinearEquiv.injective _ h]
    exact (Iso.hom_inv_id_apply (cochainModelComparison ℂ (TopCat.of (ComplexPoint X)) n) _).symm
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ((TopCat.of (ComplexPoint X)).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ)).homologyπ n ψ = α :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance α
  obtain ⟨c, hc1, hc2⟩ := exists_rawCycle (TopCat.of (ComplexPoint X)) n ψ
  have hG := TwistInvariance.singularHeadComparison_globalSections X n
    ((hypercohomologyAddEquivConstantCohomology ℂ X n).symm β)
  dsimp only at hG
  rw [AddEquiv.apply_symm_apply, hhead, ← hψ, hc1] at hG
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
    (TopCat.of (ComplexPoint X))
  let S := singularCochainSheafComplex ℂ (TopCat.of (ComplexPoint X))
  let K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj S
  let q : globalRawSingularCochainComplex ℂ (TopCat.of (ComplexPoint X)) ⟶ K :=
    topOpenToGlobalSingularCochainSheafComplex ℂ (TopCat.of (ComplexPoint X))
  let e := HomologicalComplex.mapExtendCanonicalIso G S ComplexShape.embeddingUpNat
  let cq := HomologicalComplex.cyclesMap q n c
  let c₁ := HomologicalComplex.cyclesMap e.inv (n : ℤ)
    ((K.extendCyclesIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv cq)
  have h6 : (K.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom
      (HomologicalComplex.homologyMap e.hom (n : ℤ)
        (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (S.extend ComplexShape.embeddingUpNat)).homologyπ (n : ℤ) c₁)) =
      K.homologyπ n cq :=
    ConcreteCategory.congr_hom (mapExtend_cycles_homologyπ G S n) cq
  have hb : hypercohomologyAddEquivGlobalSections X (singularCochainSheafComplexInt X ℂ) 0
        hSing (n : ℤ)
        (hypercohomologyMap X (constantsToSingularCochainComplexInt X ℂ) (n : ℤ)
          ((hypercohomologyAddEquivConstantCohomology ℂ X n).symm β)) =
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (S.extend ComplexShape.embeddingUpNat)).homologyπ (n : ℤ) c₁ := by
    have hq : HomologicalComplex.homologyMap q n
        ((globalRawSingularCochainComplex ℂ (TopCat.of (ComplexPoint X))).homologyπ n c) =
        K.homologyπ n cq :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality q n) c
    apply (HomologicalComplex.homologyMapIso e (n : ℤ) ≪≫
      K.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl
      ).addCommGroupIsoToAddEquiv.injective
    exact (hG.symm.trans hq).trans h6.symm
  refine (congrArg _ hb).trans ?_
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (continuousToSmoothCochainSheafComplexInt
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))) (n : ℤ)) c₁).trans ?_
  rw [ConcreteCategory.comp_apply]
  let w := (globalRawSingularCochainComplex ℂ (TopCat.of (ComplexPoint X))).iCycles n c
  have hi1 : ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (S.extend ComplexShape.embeddingUpNat)).iCycles (n : ℤ) c₁ =
      G.map (S.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv
        (q.f n w) := by
    have hw : K.iCycles n cq = q.f n w :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i q n) c
    exact (ConcreteCategory.congr_hom (mapExtend_cycles_iCycles G S n) cq).trans
      (congrArg _ hw)
  refine homologyπ_eq_of_eq_on_cycles (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) n
    ((continuousToSmoothCochainPresheafMap
      (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) n).app (op ⊤) w) _
    (fun v hv => rawCycle_eq_integration_on_cycles n φ ψ hψ w hc2 v hv) _ z ?_ (hz.trans hx)
  have h1 : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
        (smoothCochainSheafComplexInt
          (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))).iCycles (n : ℤ)
        (HomologicalComplex.cyclesMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (continuousToSmoothCochainSheafComplexInt
            (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))) (n : ℤ) c₁) =
      G.map ((continuousToSmoothCochainSheafComplexInt
          (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)).f (n : ℤ))
        (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (S.extend ComplexShape.embeddingUpNat)).iCycles (n : ℤ) c₁) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (continuousToSmoothCochainSheafComplexInt
          (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))) (n : ℤ)) c₁
  have hq : q.f n w = (toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      (singularCochainPresheaf ℂ (TopCat.of (ComplexPoint X)) n)).app (op ⊤) w :=
    ConcreteCategory.congr_hom
      (topOpenToGlobalSingularCochainSheafComplex_f ℂ (X := TopCat.of (ComplexPoint X)) n) w
  refine h1.trans ((congrArg _ hi1).trans ?_)
  refine (congrArg (fun y => G.map ((continuousToSmoothCochainSheafComplexInt
    (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)).f (n : ℤ))
      (G.map (S.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv y))
      hq).trans ?_
  exact continuousToSmooth_globalSection (d := TopologicalSpace.dim X.left)
    (Y := ComplexPoint X) n w

end HodgeAtoms
