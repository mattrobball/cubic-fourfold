module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.base_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.kronecker_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.additivity
public import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_algebraic

import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_evaluation_ordinary_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_evaluation_chern_comparison
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.point_homotopy
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Singular.Contractible
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
public noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z₀" => ModuleCat.of ℤ ℤ
local notation "H₂(" X ")" => (Homology ℤ X 2 : Type)
local notation "H²(" X ")" => ((X : TopCat).singularCohomology Z₀ ℤ Z₀ 2 : Type)
local notation "pull(" f ")" => (TopCat.singularCohomologyMap (R := Z₀) (k := ℤ) (M := Z₀) f 2).hom
local notation "ev(" X ")" => ((X : TopCat).singularKronecker (R := Z₀) (M := Z₀) ℤ 2)

/-- A degree-zero cycle kills every integral two-class vanishing on the zero fibre. -/
theorem seidelCurvePairingKernel {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (j : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint E.variety.over))
    (hj : ∀ y, j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y)) :
    let π : C(ComplexPoint E.variety.over, ComplexPoint P₁) :=
      (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
        C(_, ComplexPoint P₁)).comp
          ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
    let X := TopCat.of (ComplexPoint E.variety.over)
    ∀ (a : H²(X)) (b : H₂(X)), pull(j) a = 0 →
      homologyMap ℤ 2 (TopCat.ofHom π) b = 0 → (ev(X) a).hom b = 0 := by
  intro π X a b ha hb
  let W := TopCat.of (ComplexPoint Y.over)
  let c := (cochainModelComparison ℤ X 2).inv a
  have hc : (cochainModelComparison ℤ X 2).hom c = a := by
    unfold c
    exact ConcreteCategory.congr_hom (cochainModelComparison ℤ X 2).inv_hom_id a
  have he : cohomologyMap ℤ 2 j c = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (cochainModelComparison ℤ W 2).hom).injective
    rw [integralCochainModelComparison_naturality, hc, map_zero]
    exact ha
  have hz : complexIntegralClass W 2 0 = 0 := by
    have e := complexIntegralClass_add W 2 0 0
    rw [zero_add] at e
    exact (add_left_cancel ((add_zero _).trans e).symm)
  obtain ⟨η,hη⟩ := E.kernel_two j hj (complexIntegralClass X 2 c) (by
    rw [complexIntegralClass_singularCohomologyMap, he]
    exact hz)
  have e := singularKronecker_complexIntegralClass_integralToComplexHomology X 2 c b
  rw [hc, ← hη] at e
  have t := singularKronecker_integralToComplexHomology_naturality (TopCat.ofHom π) η b
  change _ = ((TopCat.of (ComplexPoint P₁)).singularKronecker (R := ModuleCat.of ℂ ℂ)
    (M := ModuleCat.of ℂ ℂ) ℂ 2 η).hom
    (integralToComplexHomology _ 2 (homologyMap ℤ 2 (TopCat.ofHom π) b)) at t
  rw [hb, map_zero, map_zero] at t
  have h : ((ev(X) a).hom b : ℂ) = 0 := e.symm.trans t
  exact_mod_cast h

/-- Correct the two transverse integral degrees by a triangular pair of curves.
The residual pairs trivially with every integral two-class and is torsion. -/
theorem seidelCurveAdjust {X W : TopCat.{0}} [Module.Finite ℤ H₂(X)]
    (j : W ⟶ X) (G N : AddSubgroup H₂(X)) (a b : H²(X))
    (hd : ∀ c : H²(X), ∃ d : H²(X), ∃ m n : ℤ,
      (∀ u ∈ N, (ev(X) d).hom u = 0) ∧ pull(j) (c - d - m • a - n • b) = 0)
    (hk : ∀ c : H²(X), pull(j) c = 0 → ∀ u ∈ N, (ev(X) c).hom u = 0)
    (f e : H₂(X)) (hf : f ∈ G) (he : e ∈ G) (hfn : f ∈ N) (hen : e ∈ N)
    (haf : (ev(X) a).hom f = 1) (hae : (ev(X) a).hom e = 0)
    (hbe : (ev(X) b).hom e = -1)
    (x y : H₂(X)) (hy : y ∈ G) (hxy : x - y ∈ N) :
    ∃ z ∈ G, ∃ n : ℕ, n ≠ 0 ∧ n • (x - z) = 0 := by
  let m := (ev(X) a).hom (x - y)
  let n := (ev(X) b).hom (x - y - m • f)
  let z := y + m • f - n • e
  have hz : z ∈ G := G.sub_mem (G.add_mem hy (G.zsmul_mem hf m)) (G.zsmul_mem he n)
  have eq : x - z = (x - y - m • f) + n • e := by unfold z; abel
  have hu : x - z ∈ N := eq.symm ▸
    N.add_mem (N.sub_mem hxy (N.zsmul_mem hfn m)) (N.zsmul_mem hen n)
  have ha : (ev(X) a).hom (x - z) = 0 := by
    rw [eq, map_add, map_zsmul, hae, smul_zero, add_zero, map_sub, map_zsmul, haf,
      zsmul_eq_mul, mul_one]
    exact sub_self _
  have hb : (ev(X) b).hom (x - z) = 0 := by
    rw [eq, map_add, map_zsmul, hbe, zsmul_eq_mul, mul_neg, mul_one]
    exact add_neg_cancel _
  refine ⟨z, hz, masterNumericalPairingKernel_kernelTorsionAlgebraic _ ?_⟩
  intro φ
  obtain ⟨c,hc⟩ : ∃ c : H²(X), ev(X) c = ModuleCat.ofHom φ := by
    obtain ⟨c,hc⟩ := (TopCat.singularKronecker_surjective (k := ℤ) X Z₀ Z₀ 2) (ModuleCat.ofHom φ)
    refine ⟨c, ?_⟩
    exact (TopCat.singularKronecker_instLinear Z₀ X 2 c).symm.trans hc
  obtain ⟨d,i,l,hdu,h⟩ := hd c
  let evalAt : H²(X) →+ ℤ :=
    { toFun := fun q => (ev(X) q).hom (x - z)
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun u v => by rw [map_add]; rfl }
  have heq : evalAt (c - d - i • a - l • b) = 0 := hk _ h _ hu
  rw [map_sub, map_sub, map_sub, map_zsmul, map_zsmul,
    show evalAt a = 0 from ha, show evalAt b = 0 from hb,
    show evalAt d = 0 from hdu _ hu, smul_zero, smul_zero, sub_zero, sub_zero, sub_zero] at heq
  change (ev(X) c).hom (x - z) = 0 at heq
  rw [hc] at heq
  exact heq


/-- Subtract the two projected cycles, then correct on the fibre. -/
theorem seidelTransverseCorrection {X W Y P : TopCat.{0}} [Module.Finite ℤ H₂(X)]
    (j : W ⟶ X) (π : X ⟶ P) (d : X ⟶ Y) (s : Y ⟶ W) (t : P ⟶ X)
    (f e : P ⟶ W) (a b : H²(W)) (u : H₂(P)) (p : P) (y v w : Y)
    (hs : s ≫ j ≫ d = 𝟙 Y) (ht : t ≫ π = 𝟙 P)
    (hj : j ≫ π = TopCat.ofHom (ContinuousMap.const W p))
    (htd : t ≫ d = TopCat.ofHom (ContinuousMap.const P y))
    (hf : f ≫ j ≫ d = TopCat.ofHom (ContinuousMap.const P v))
    (he : e ≫ j ≫ d = TopCat.ofHom (ContinuousMap.const P w))
    (hlift : ∀ c : H²(W), ∃ A : H²(X), pull(j) A = c)
    (haf : (ev(P) (pull(f) a)).hom u = 1)
    (hae : (ev(P) (pull(e) a)).hom u = 0)
    (hbe : (ev(P) (pull(e) b)).hom u = -1)
    (hspan : ∀ c : H²(W), pull(s) c = 0 → ∃ m n : ℤ, c = m • a + n • b)
    (hk : ∀ (c : H²(X)) (z : H₂(X)), pull(j) c = 0 →
      homologyMap ℤ 2 π z = 0 → (ev(X) c).hom z = 0)
    (G : AddSubgroup H₂(X)) (x : H₂(X))
    (hF : homologyMap ℤ 2 j (homologyMap ℤ 2 f u) ∈ G)
    (hE : homologyMap ℤ 2 j (homologyMap ℤ 2 e u) ∈ G)
    (hX : homologyMap ℤ 2 j (homologyMap ℤ 2 s (homologyMap ℤ 2 d x)) ∈ G)
    (hT : homologyMap ℤ 2 t (homologyMap ℤ 2 π x) ∈ G) :
    ∃ z ∈ G, ∃ n : ℕ, n ≠ 0 ∧ n • (x - z) = 0 := by
  obtain ⟨A,hA⟩ := hlift a
  obtain ⟨B,hB⟩ := hlift b
  let N := (homologyMap ℤ 2 π).toAddMonoidHom.ker ⊓
    (homologyMap ℤ 2 d).toAddMonoidHom.ker
  have comp {U V T : TopCat.{0}} (l : U ⟶ V) (r : V ⟶ T) (z : H₂(U)) :
      homologyMap ℤ 2 r (homologyMap ℤ 2 l z) = homologyMap ℤ 2 (l ≫ r) z :=
    (LinearMap.congr_fun (homologyMap_comp ℤ 2 l r) z).symm
  have zero {U V : TopCat.{0}} (q : V) (z : H₂(U)) :
      homologyMap ℤ 2 (TopCat.ofHom (ContinuousMap.const U q)) z = 0 := by
    unfold homologyMap
    rw [TauCeti.singularHomologyFunctor_map_const_eq_zero Z₀ q (show 2 ≠ 0 by decide)]
    rfl
  have nat {U V : TopCat.{0}} (l : U ⟶ V) (c : H²(V)) (z : H₂(U)) :
      (ev(V) c).hom (homologyMap ℤ 2 l z) = (ev(U) (pull(l) c)).hom z :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (TopCat.singularKronecker_naturality (R := Z₀) (M := Z₀) l ℤ 2 c)) z).symm
  refine seidelCurveAdjust j G N A B ?_ (fun c hc z hz => hk c z hc hz.1)
    _ _ hF hE ?_ ?_ ?_ ?_ ?_ x _ (G.add_mem hX hT) ?_
  · intro c
    let q := pull(s) (pull(j) c)
    have eq : pull(s) (pull(j) (pull(d) q)) = q := by
      have cp {U V T : TopCat.{0}} (l : U ⟶ V) (r : V ⟶ T) (z : H²(T)) :
          pull(l) (pull(r) z) = pull(l ≫ r) z :=
        (TopCat.singularCohomologyMap_comp_apply l r 2 z).symm
      rw [cp, cp, Category.assoc, hs, TopCat.singularCohomologyMap_id]
      rfl
    obtain ⟨m,n,hm⟩ := hspan (pull(j) (c - pull(d) q)) (by
      rw [map_sub, map_sub, eq]; exact sub_self q)
    refine ⟨pull(d) q,m,n,?_,?_⟩
    · intro z hz
      rw [← nat, show homologyMap ℤ 2 d z = 0 from hz.2, map_zero]
    · rw [map_sub, map_sub, hm, map_zsmul, map_zsmul, hA, hB]
      abel
  · constructor
    · change homologyMap ℤ 2 π _ = 0
      rw [comp, hj, zero]
    · change homologyMap ℤ 2 d _ = 0
      rw [comp, comp, hf, zero]
  · constructor
    · change homologyMap ℤ 2 π _ = 0
      rw [comp, hj, zero]
    · change homologyMap ℤ 2 d _ = 0
      rw [comp, comp, he, zero]
  · rw [nat, hA, nat, haf]
  · rw [nat, hA, nat, hae]
  · rw [nat, hB, nat, hbe]
  · constructor
    · change homologyMap ℤ 2 π _ = 0
      rw [map_sub, map_add, comp, hj, zero, comp, ht, homologyMap_id, LinearMap.id_apply,
        zero_add, sub_self]
    · change homologyMap ℤ 2 d _ = 0
      rw [map_sub, map_add, comp, comp, hs, homologyMap_id, LinearMap.id_apply,
        comp, htd, zero, add_zero, sub_self]

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

theorem integralLift_of_restriction {U V : TopCat.{0}} (f : U ⟶ V) (x : H²(U))
    (h : ∃ a : V.integralCohomology 2, U.integralCohomologyEquiv 2
      (TopCat.singularCohomologyMap f 2 a) = x) :
    ∃ b : H²(V), pull(f) b = x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨V.integralCohomologyEquiv 2 a, (TopCat.integralCohomologyEquiv_naturality U f 2 a).symm⟩

/-- Every integral two-class on the master space has an integral Borel lift. -/
theorem masterBorelIntegralLift
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := W[X,I]
    letI : ModObj (Grp.X Ttor) W := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
    let B := borelApproximation (ComplexPoint W) 2
    ∀ x : H²(TopCat.of (ComplexPoint W)), ∃ b : H²(B),
      pull(borelFibreInclusion (ComplexPoint W) 2) b = x := by
  intro W B x
  letI : ModObj (Grp.X Ttor) W := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  have hgen := masterNumericalPairingKernel_kernelTorsionEvaluation_ordinaryGeneration
    X I r hr hcodim g
    x
  apply integralLift_of_restriction
  refine AddSubgroup.closure_induction
    (p := fun y _ => ∃ b : B.integralCohomology 2,
      (TopCat.of (ComplexPoint W)).integralCohomologyEquiv 2
        (TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 b) = y)
    ?mem ?zero ?add ?neg hgen
  case mem =>
    intro x hx
    obtain ⟨L, h1, h2, h3, h4, h5, h6, ρ, hρ1, hρ2, hρ3, hxeq⟩ := hx
    obtain ⟨b, hbR, hbC⟩ :=
      @masterNumericalPairingKernel_kernelTorsionEvaluation_chernComparison
        (ComplexPoint W) _ _ _ L h1 h2 h3 h4 h5 h6 ρ hρ1 hρ2 hρ3
    exact ⟨b, hbR.trans hxeq.symm⟩
  case zero => exact ⟨0, by simp⟩
  case add =>
    rintro y z _ _ ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨b+c, by rw [map_add, map_add, hb, hc]⟩
  case neg =>
    rintro y _ ⟨b,hb⟩
    exact ⟨-b, by rw [map_neg, map_neg, hb]⟩

local notation "V" => (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)
attribute [local instance high] SubMulAction.mulAction

theorem seidelFibreIntegralPullback {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (φ : C(SeidelVector, V))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    (j : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint E.variety.over))
    (hj : ∀ y, j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y)) :
    pull(j ≫ E.toBorel φ hφ) = pull(borelFibreInclusion (ComplexPoint Y.over) 2) := by
  let v : V := ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin 3 → ℂ); simp⟩
  have hr : 1 < Module.rank ℝ (Fin 3 → ℂ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype]
    norm_num [Complex.finrank_real_complex]
  have hpc : PathConnectedSpace V :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_singleton_of_one_lt_rank hr 0)
  have happ (u : C(SeidelSpace k (ComplexPoint Y.over), borelApproximation (ComplexPoint Y.over) 2))
      (x : SeidelSpace k (ComplexPoint Y.over)) :
      TopCat.ofHom (u.comp ⟨E.points.symm, E.points.symm.continuous⟩) (E.points x) = u x :=
    congrArg u (E.points.symm_apply_apply x)
  have hbase (w : SeidelVector) (hw : ∀ y, j y = E.points (seidelMk k w y)) :
      (j ≫ E.toBorel φ hφ).hom.Homotopic
        (borelFibreInclusion (ComplexPoint Y.over) 2).hom := by
    obtain ⟨vectorPath⟩ := PathConnectedSpace.joined (φ w) v
    refine ⟨{ toFun := fun p => TauCeti.BalancedProduct.mk ℂˣ (vectorPath p.1) p.2
              continuous_toFun := continuous_quotient_mk'.comp
                ((vectorPath.continuous.comp continuous_fst).prodMk continuous_snd)
              map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro y
      change TauCeti.BalancedProduct.mk ℂˣ (vectorPath 0) y = E.toBorel φ hφ (j y)
      rw [vectorPath.source, hw]
      unfold SeidelVariety.toBorel
      erw [happ]
      rfl
    · intro y
      change TauCeti.BalancedProduct.mk ℂˣ (vectorPath 1) y = borelFibreInclusion (ComplexPoint Y.over) 2 y
      rw [vectorPath.target, borelFibreInclusion_apply]
  obtain ⟨H⟩ := hbase seidelZeroVector (fun y =>
    (hj y).trans (congrArg E.points (seidelFibreZero_apply k _ y)))
  have ht : TopCat.Homotopy (j ≫ E.toBorel φ hφ)
      (borelFibreInclusion (ComplexPoint Y.over) 2) := H
  exact congrArg ModuleCat.Hom.hom (ht.congr_singularCohomologyMap Z₀ ℤ Z₀ 2)

end HodgeAtoms
