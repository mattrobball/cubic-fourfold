module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import Mathlib.CategoryTheory.Monoidal.Ring
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.cohomology_koszul
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The weight minus one Euler factor of the actual normal bundle is a central unit. -/
@[blueprint "master_center_euler_unit"]
theorem masterCenterEulerUnit
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
      SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
    let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    let emb : TauCeti.SmoothEmbedding
        𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
        𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
        (ComplexPoint Z[X,I]) (ComplexPoint X) :=
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
        (closedImmersion_complexPoint_isSmoothEmbedding i
          (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
    have hdim : Module.finrank ℂ (Fin r → ℂ) =
        Module.finrank ℂ (Fin (TopologicalSpace.dim X.left) → ℂ) -
        Module.finrank ℂ (Fin (TopologicalSpace.dim I.subscheme) → ℂ) := by
      have : JacobsonSpace I.subscheme :=
        LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
      have hcl : closure (closedPoints I.subscheme) = Set.univ := by
        simpa using JacobsonSpace.closure_inter_closedPoints (X := I.subscheme) isClosed_univ
      obtain ⟨z, hz⟩ : (closedPoints I.subscheme).Nonempty := by
        rw [← closure_nonempty_iff, hcl]
        exact Set.univ_nonempty
      have hzX : IsClosed ({I.subschemeι z} : Set X.left) := by
        simpa [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap _ hz
      obtain ⟨m, hmZ, hmX⟩ := hcodim z
      have hZ : Order.coheight z = TopologicalSpace.dim I.subscheme :=
        SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
          (f := I.subschemeι ≫ X.hom) z hz
      have hX : Order.coheight (I.subschemeι z) = TopologicalSpace.dim X.left :=
        SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
          (f := X.hom) (I.subschemeι z) hzX
      have hmZ' : m = TopologicalSpace.dim I.subscheme := Nat.cast_injective (hmZ.trans hZ)
      have hmX' : m + r = TopologicalSpace.dim X.left := Nat.cast_injective (hmX.trans hX)
      simp only [Module.finrank_fin_fun]
      omega
    letI : FiberBundle (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
      emb.normalSpaceFiberBundle WithTop.top_ne_zero hdim
    letI : VectorBundle ℂ (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
      emb.normalSpaceVectorBundle WithTop.top_ne_zero hdim
    let ch : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ :=
      fun k => masterNormalChernClass (ComplexPoint Z[X,I]) (Fin r → ℂ)
        (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ
        (k.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
    (∃ h : masterNormalFactorZNeg (ComplexPoint Z[X,I]) r ch c ∈
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ),
      IsUnit (⟨masterNormalFactorZNeg (ComplexPoint Z[X,I]) r ch c, h⟩ :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))) := by
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  let : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  let emb : TauCeti.SmoothEmbedding
      𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
      𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
      (ComplexPoint Z[X,I]) (ComplexPoint X) :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
      (closedImmersion_complexPoint_isSmoothEmbedding i
        (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
  have hdim : Module.finrank ℂ (Fin r → ℂ) =
      Module.finrank ℂ (Fin (TopologicalSpace.dim X.left) → ℂ) -
      Module.finrank ℂ (Fin (TopologicalSpace.dim I.subscheme) → ℂ) := by
    have : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
    have hcl : closure (closedPoints I.subscheme) = Set.univ := by
      simpa using JacobsonSpace.closure_inter_closedPoints (X := I.subscheme) isClosed_univ
    obtain ⟨z, hz⟩ : (closedPoints I.subscheme).Nonempty := by
      rw [← closure_nonempty_iff, hcl]
      exact Set.univ_nonempty
    have hzX : IsClosed ({I.subschemeι z} : Set X.left) := by
      simpa [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap _ hz
    obtain ⟨m, hmZ, hmX⟩ := hcodim z
    have hZ : Order.coheight z = TopologicalSpace.dim I.subscheme :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := I.subschemeι ≫ X.hom) z hz
    have hX : Order.coheight (I.subschemeι z) = TopologicalSpace.dim X.left :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := X.hom) (I.subschemeι z) hzX
    have hmZ' : m = TopologicalSpace.dim I.subscheme := Nat.cast_injective (hmZ.trans hZ)
    have hmX' : m + r = TopologicalSpace.dim X.left := Nat.cast_injective (hmX.trans hX)
    simp only [Module.finrank_fin_fun]
    omega
  let : FiberBundle (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
    emb.normalSpaceFiberBundle WithTop.top_ne_zero hdim
  let : VectorBundle ℂ (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
    emb.normalSpaceVectorBundle WithTop.top_ne_zero hdim
  let ch : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ :=
    fun k => masterNormalChernClass (ComplexPoint Z[X,I]) (Fin r → ℂ)
      (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ
      (k.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
  change ∃ h : masterNormalFactorZNeg (ComplexPoint Z[X,I]) r ch c ∈
      Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ),
    IsUnit (⟨masterNormalFactorZNeg (ComplexPoint Z[X,I]) r ch c, h⟩ :
      Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))
  let F := ComplexPoint Z[X,I]
  let t : LocalizedBorelLoopCohomology F ℂ := -(localizedLambda F) + (c : ℂ) • localizedZ F
  have hcommCenter : ∀ x y : Subring.center (LocalizedBorelLoopCohomology F ℂ), Commute x y :=
    fun x y => Subtype.ext ((Subring.mem_center_iff.mp y.2) x.1)
  -- Step 1: Lift `t = -λ + c z` to a central unit `tC` in the center.
  let p : MvPolynomial Bool ℂ :=
    MvPolynomial.C (-1 : ℂ) * MvPolynomial.X true + MvPolynomial.C (c : ℂ) * MvPolynomial.X false
  have hp_hom : p.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X ℂ true).C_mul (-1 : ℂ)).add
      ((MvPolynomial.isHomogeneous_X ℂ false).C_mul (c : ℂ))
  have hp_ne : p ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (fun b : Bool => if b then (1 : ℂ) else 0)) h0
    simp [p] at heval
  have hp_mem :
      p ∈ Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
    Submonoid.subset_closure ⟨hp_ne, 1, hp_hom⟩
  have hp_unit :
      IsUnit (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) :=
    IsLocalization.map_units (HomogeneousParameterLocalization ℂ) ⟨p, hp_mem⟩
  let toCenter :
      HomogeneousParameterLocalization ℂ →+* Subring.center (LocalizedBorelLoopCohomology F ℂ) :=
    (algebraMap (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology F ℂ)).codRestrict
      (Subring.center (LocalizedBorelLoopCohomology F ℂ))
      (fun s => Subring.mem_center_iff.mpr fun x => (Algebra.commutes s x).symm)
  let tC : Subring.center (LocalizedBorelLoopCohomology F ℂ) :=
    toCenter (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p)
  have htC_unit : IsUnit tC := hp_unit.map toCenter
  have htC_val : (tC : LocalizedBorelLoopCohomology F ℂ) = t := by
    change algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) = _
    rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)]
    simp only [p, map_add, map_mul, ← localizedLambda_def, ← localizedZ_def,
      ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)]
    rw [← Algebra.smul_def, ← Algebra.smul_def, neg_one_smul ℂ (localizedLambda F)]
  -- Step 2: Chern class properties (c_0 = 1, and each c_k lies in degree 2k).
  have hspec := masterNormalChernClass_spec (ComplexPoint Z[X,I]) (Fin r → ℂ)
    (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ
  have hch0 : ch 0 = 1 := by
    have h0 : ((0 : Fin (r + 1)).cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)) = 0 :=
      Fin.ext rfl
    change masterNormalChernClass (ComplexPoint Z[X,I]) (Fin r → ℂ)
      (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ
      ((0 : Fin (r + 1)).cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)) = 1
    rw [h0]
    exact hspec.1
  have hch_deg : ∀ k : Fin (r + 1),
      ∃ α : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k.1),
        ch k = DirectSum.of (fun n : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * k.1) α := by
    intro k
    exact hspec.2.1 (k.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
  -- Step 3: Even-degree classes in H^*(F; ℂ) are central, and embed into the center.
  have hEvenCenter : ∀ (d : ℕ)
      (α : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)),
      embedOrdinaryToLocalized F (DirectSum.of (fun n : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) ∈
        Subring.center (LocalizedBorelLoopCohomology F ℂ) := by
    intro d α
    set a : OrdinaryCohomologyRing F ℂ := DirectSum.of (fun n : ℕ => ((TopCat.of F).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α
    have ha_comm : ∀ b : OrdinaryCohomologyRing F ℂ, b * a = a * b := by
      intro b
      induction b using DirectSum.induction_on with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ => rw [add_mul, mul_add, hb₁, hb₂]
      | of q β =>
        have hk := singularCohomology_of_mul_of_koszul (TopCat.of F) ℂ β α
        have hnotodd : ¬ Odd ((2 * d : ℕ) : ℤ) := by
          rw [Int.odd_natCast, Nat.not_odd_iff_even]
          exact even_two_mul d
        rw [ite_eq_right (fun h => hnotodd h.2), one_zsmul] at hk
        exact hk
    rw [Subring.mem_center_iff]
    intro y
    obtain ⟨w, rfl⟩ := (trivialActionLocalizedHom_bijective F (fun _ _ => rfl)).2 y
    rw [embedOrdinaryToLocalized_spec.1 F a]
    rw [← map_mul, ← map_mul]
    congr 1
    induction w using TensorProduct.inductionOn with
    | tmul s b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, ha_comm b]
    | add w₁ w₂ hw₁ hw₂ => rw [add_mul, mul_add, hw₁, hw₂]
  -- Step 4: Cohomological dimension bound on F = ComplexPoint Z[X,I], giving nilpotence for degree > 0.
  have : T2Space F := emb.isEmbedding.t2Space
  have hVanish : ∀ m : ℕ, 2 * TopologicalSpace.dim I.subscheme < m →
      Subsingleton ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) := by
    intro m hm
    have hfinrank : Module.finrank ℝ (Fin (TopologicalSpace.dim I.subscheme) → ℂ) =
        2 * TopologicalSpace.dim I.subscheme := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
    have hZeroHom := TauCeti.isZero_singularHomology_of_lt (Λ := ℂ) (N := ModuleCat.of ℂ ℂ)
      (M := F) (E := Fin (TopologicalSpace.dim I.subscheme) → ℂ) hfinrank hm
    have hSubHom : Subsingleton
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) m).obj
          (ModuleCat.of ℂ ℂ)).obj (TopCat.of F)) :=
      ModuleCat.subsingleton_of_isZero hZeroHom
    have hSubDual : Subsingleton
        (Module.Dual ℂ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) m).obj
          (ModuleCat.of ℂ ℂ)).obj (TopCat.of F))) :=
      ⟨fun f g => LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
    exact (TopCat.singularCohomologyDualEquiv (k := ℂ) (TopCat.of F) m).toEquiv.subsingleton
  have hPosNilp : ∀ (d : ℕ), 0 < d →
      ∀ (α : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      IsNilpotent (DirectSum.of (fun n : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) d α) := by
    intro d hd α
    refine ⟨2 * TopologicalSpace.dim I.subscheme + 1, ?_⟩
    rw [DirectSum.ofPow]
    have hgt : 2 * TopologicalSpace.dim I.subscheme < (2 * TopologicalSpace.dim I.subscheme + 1) • d := by
      rw [smul_eq_mul]
      nlinarith
    have := hVanish _ hgt
    exact (congrArg (DirectSum.of (fun n : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
      ((2 * TopologicalSpace.dim I.subscheme + 1) • d))
      (Subsingleton.elim _ 0)).trans (map_zero _)
  -- Step 5: Assemble the central element and split off i = 0.
  have hch_center : ∀ k : Fin (r + 1),
      embedOrdinaryToLocalized F (ch k) ∈ Subring.center (LocalizedBorelLoopCohomology F ℂ) := by
    intro k
    obtain ⟨α, hα⟩ := hch_deg k
    rw [hα]
    exact hEvenCenter k.1 α
  let chC : Fin (r + 1) → Subring.center (LocalizedBorelLoopCohomology F ℂ) :=
    fun k => ⟨embedOrdinaryToLocalized F (ch k), hch_center k⟩
  let S_center : Subring.center (LocalizedBorelLoopCohomology F ℂ) :=
    ∑ k : Fin (r + 1), chC k * tC ^ (r - k.1)
  have hS_val : (S_center : LocalizedBorelLoopCohomology F ℂ) =
      masterNormalFactorZNeg F r ch c := by
    rw [embedOrdinaryToLocalized_spec.2.1 F r ch c]
    let f : Subring.center (LocalizedBorelLoopCohomology F ℂ) →+*
        LocalizedBorelLoopCohomology F ℂ :=
      (Subring.center (LocalizedBorelLoopCohomology F ℂ)).subtype
    have hsum_f : ∀ (s : Finset (Fin (r + 1))),
        f (∑ k ∈ s, chC k * tC ^ (r - k.1)) =
          ∑ k ∈ s, f (chC k * tC ^ (r - k.1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact f.map_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, f.map_add, ih]
    change f (∑ k : Fin (r + 1), chC k * tC ^ (r - k.1)) = _
    rw [hsum_f]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [f.map_mul, f.map_pow]
    exact congrArg (embedOrdinaryToLocalized F (ch k) * · ^ (r - k.1)) htC_val
  have hchC0 : chC 0 = 1 := by
    apply Subtype.ext
    change embedOrdinaryToLocalized F (ch 0) = 1
    rw [hch0, map_one]
  have hS_split : S_center = tC ^ r +
      ∑ k ∈ Finset.univ.erase (0 : Fin (r + 1)), chC k * tC ^ (r - k.1) := by
    have h := (Finset.add_sum_erase Finset.univ
      (fun k : Fin (r + 1) => chC k * tC ^ (r - k.1))
      (Finset.mem_univ (0 : Fin (r + 1)))).symm
    rw [hchC0, one_mul, Fin.val_zero, Nat.sub_zero] at h
    exact h
  have hTailNilp : IsNilpotent
      (∑ k ∈ Finset.univ.erase (0 : Fin (r + 1)), chC k * tC ^ (r - k.1)) := by
    have hterm : ∀ k ∈ Finset.univ.erase (0 : Fin (r + 1)), IsNilpotent (chC k * tC ^ (r - k.1)) := by
      intro k hk
      have hk0 : 0 < k.1 := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h))
      obtain ⟨α, hα⟩ := hch_deg k
      have hnilOrd : IsNilpotent (ch k) := by
        rw [hα]
        exact hPosNilp (2 * k.1) (by omega) α
      have hnilC : IsNilpotent (chC k) := by
        obtain ⟨n, hn⟩ := hnilOrd
        refine ⟨n, Subtype.ext ?_⟩
        change (embedOrdinaryToLocalized F (ch k)) ^ n = 0
        rw [← map_pow, hn, map_zero]
      exact (hcommCenter (chC k) (tC ^ (r - k.1))).isNilpotent_mul_right hnilC
    have hsum : ∀ (s : Finset (Fin (r + 1))),
        (∀ k ∈ s, IsNilpotent (chC k * tC ^ (r - k.1))) →
        IsNilpotent (∑ k ∈ s, chC k * tC ^ (r - k.1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact IsNilpotent.zero
      | insert a s ha ih =>
        intro hsub
        rw [Finset.sum_insert ha]
        exact (hcommCenter _ _).isNilpotent_add
          (hsub a (Finset.mem_insert_self a s))
          (ih fun k hk => hsub k (Finset.mem_insert_of_mem hk))
    exact hsum _ hterm
  have hS_unit : IsUnit S_center := by
    rw [hS_split]
    exact hTailNilp.isUnit_add_left_of_commute (htC_unit.pow r) (hcommCenter _ _)
  refine ⟨hS_val ▸ S_center.2, ?_⟩
  have hEq : (⟨masterNormalFactorZNeg F r ch c, hS_val ▸ S_center.2⟩ :
      Subring.center (LocalizedBorelLoopCohomology F ℂ)) = S_center :=
    Subtype.ext hS_val.symm
  rw [hEq]
  exact hS_unit

end HodgeAtoms
