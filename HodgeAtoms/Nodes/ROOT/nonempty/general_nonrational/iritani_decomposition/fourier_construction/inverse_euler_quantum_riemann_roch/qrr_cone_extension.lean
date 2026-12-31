module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration
import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension.koszul_degreewise
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api
import TauCeti.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series
import TauCeti.Algebra.Category.ModuleCat.Tower.Topology
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import Mathlib.Algebra.Category.AlgCat.FilteredColimits
public import Mathlib.Algebra.Category.AlgCat.Limits
public import Mathlib.Algebra.Category.AlgCat.Symmetric
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum TensorProduct Topology Filter

namespace HodgeAtoms.QRR

section ConeExtension

variable (F : SmoothProjectiveComplexVariety)
  (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
  {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)

/-- The Novikov degree of `def.qrr_admissible_completion` agrees with the actual
Novikov grading at `F` and its dimension. -/
theorem novikovDegree_eq_ordinaryNovikovDegree :
    novikovDegree F =
      (letI := smoothOfRelativeDimension_dim F
       novikov_ring.actualNovikovGrading F.over (TopologicalSpace.dim F.over.left)) := by
  apply AddMonoidHom.ext
  intro β
  rw [novikovDegree_eq_chosenDimension]
  let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
  haveI : SmoothOfRelativeDimension hd.choose F.structureMap := hd.choose_spec
  have hdim : TopologicalSpace.dim F.over.left = hd.choose :=
    SmoothOfRelativeDimension.dim_eq F.structureMap hd.choose
  have hLet :
      (let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
       letI : SmoothOfRelativeDimension hd.choose F.over.hom := hd.choose_spec
       novikov_ring.actualNovikovGrading F.over hd.choose) β =
      (novikov_ring.actualNovikovGrading F.over hd.choose) β := rfl
  rw [hLet]
  exact Eq.rec
    (motive := fun n _ =>
      ∀ h : SmoothOfRelativeDimension n F.structureMap,
        (@novikov_ring.actualNovikovGrading ℂ inferInstance F.over inferInstance n
          (@SmoothProjectiveComplexVariety.instSmoothOfRelativeDimensionHomSchemeOverOfStructureMap
            F n h)) β =
          (letI := smoothOfRelativeDimension_dim F
           novikov_ring.actualNovikovGrading F.over (TopologicalSpace.dim F.over.left)) β)
    (fun _ => rfl) hdim hd.choose_spec

/-- The `(ℤ × ZMod 2)`-grading on the QRR coefficient ring `A_F`: degree `w` carries parity
`w mod 2`. -/
def qrrRingGrading : ℤ × ZMod 2 → AddSubgroup (variableRing F 𝒜 pos degx) :=
  fun wp =>
    if (wp.1 : ZMod 2) = wp.2 then
      (LinearMap.range
        (degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos)
          wp.1)).toAddSubgroup
    else ⊥

/-- The decomposition map sending an element of `A_F` to its `(ℤ × ZMod 2)`-homogeneous pieces. -/
def qrrRingDecompose :
    variableRing F 𝒜 pos degx →+ ⨁ wp : ℤ × ZMod 2, qrrRingGrading F 𝒜 pos degx wp :=
  let q := polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  letI : ∀ w : ℤ, AddCommGroup ↥((q.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup ℂ
  DirectSum.toAddMonoid fun w =>
    { toFun := fun x =>
        DirectSum.of (fun wp => qrrRingGrading F 𝒜 pos degx wp) (w, (w : ZMod 2))
          ⟨degreewiseCompletionOf q w x, by
            change _ ∈ if (w : ZMod 2) = (w : ZMod 2) then _ else ⊥
            simp only [↓reduceIte]
            exact ⟨x, rfl⟩⟩
      map_zero' := by
        have h0 :
            (⟨degreewiseCompletionOf q w 0, by
              change _ ∈ if (w : ZMod 2) = (w : ZMod 2) then _ else ⊥
              simp only [↓reduceIte]
              exact ⟨0, rfl⟩⟩ : qrrRingGrading F 𝒜 pos degx (w, (w : ZMod 2))) = 0 := by
          ext; exact map_zero _
        rw [h0, map_zero]
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        ext
        exact map_add _ x y }

theorem qrrRingDecompose_left_inv :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (qrrRingGrading F 𝒜 pos degx))
      (qrrRingDecompose F 𝒜 pos degx) := by
  let q := polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  let : ∀ w : ℤ, AddCommGroup ↥((q.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup ℂ
  intro a
  induction a using degreewiseCompletion_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hof w x =>
    change DirectSum.coeAddMonoidHom (qrrRingGrading F 𝒜 pos degx)
      (DirectSum.toAddMonoid _ (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w x)) = _
    rw [DirectSum.toAddMonoid_of]
    exact DirectSum.coeAddMonoidHom_of (qrrRingGrading F 𝒜 pos degx) (w, (w : ZMod 2)) _

theorem qrrRingDecompose_right_inv :
    Function.RightInverse (DirectSum.coeAddMonoidHom (qrrRingGrading F 𝒜 pos degx))
      (qrrRingDecompose F 𝒜 pos degx) := by
  let q := polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  let : ∀ w : ℤ, AddCommGroup ↥((q.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup ℂ
  intro a
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of wp x =>
    rcases wp with ⟨w, p⟩
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases hwp : (w : ZMod 2) = p
    · subst hwp
      have hx : (x : variableRing F 𝒜 pos degx) ∈ LinearMap.range (degreewiseCompletionOf q w) := by
        have h := x.2
        change _ ∈ if (w : ZMod 2) = (w : ZMod 2) then _ else ⊥ at h
        simp only [↓reduceIte] at h
        exact h
      obtain ⟨y, hy⟩ := hx
      rw [← hy]
      change DirectSum.toAddMonoid _ (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w y) = _
      rw [DirectSum.toAddMonoid_of]
      exact congrArg (DirectSum.of (fun wp => qrrRingGrading F 𝒜 pos degx wp) (w, (w : ZMod 2)))
        (Subtype.ext hy)
    · have hx0 : (x : variableRing F 𝒜 pos degx) = 0 := by
        have h := x.2
        change _ ∈ if (w : ZMod 2) = p then _ else ⊥ at h
        simp only [hwp, ↓reduceIte] at h
        exact h
      have hx : x = 0 := Subtype.ext hx0
      rw [hx0, map_zero, hx, map_zero]

theorem qrrRingGrading_one_mem : (1 : variableRing F 𝒜 pos degx) ∈ qrrRingGrading F 𝒜 pos degx 0 := by
  change (1 : variableRing F 𝒜 pos degx) ∈ if ((0 : ℤ) : ZMod 2) = (0 : ZMod 2) then _ else ⊥
  simp only [Int.cast_zero, ↓reduceIte]
  exact ⟨(polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).scalarSequence 1, rfl⟩

theorem qrrRingGrading_mul_mem {i j : ℤ × ZMod 2} {a b : variableRing F 𝒜 pos degx}
    (ha : a ∈ qrrRingGrading F 𝒜 pos degx i) (hb : b ∈ qrrRingGrading F 𝒜 pos degx j) :
    a * b ∈ qrrRingGrading F 𝒜 pos degx (i + j) := by
  rcases i with ⟨u, p⟩
  rcases j with ⟨v, q⟩
  by_cases hup : (u : ZMod 2) = p
  · by_cases hvq : (v : ZMod 2) = q
    · subst hup; subst hvq
      change a ∈ if (u : ZMod 2) = (u : ZMod 2) then _ else ⊥ at ha
      change b ∈ if (v : ZMod 2) = (v : ZMod 2) then _ else ⊥ at hb
      simp only [↓reduceIte] at ha hb
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      change _ ∈ if ((u + v : ℤ) : ZMod 2) = (u : ZMod 2) + (v : ZMod 2) then _ else ⊥
      simp only [Int.cast_add, ↓reduceIte]
      rw [degreewiseCompletionOf_mul]
      exact ⟨_, rfl⟩
    · change b ∈ if (v : ZMod 2) = q then _ else ⊥ at hb
      simp only [hvq, ↓reduceIte] at hb
      have hb0 : b = 0 := hb
      rw [hb0, mul_zero]
      exact zero_mem _
  · change a ∈ if (u : ZMod 2) = p then _ else ⊥ at ha
    simp only [hup, ↓reduceIte] at ha
    have ha0 : a = 0 := ha
    rw [ha0, zero_mul]
    exact zero_mem _

/-- The `(ℤ × ZMod 2)`-graded ring structure on `A_F`. -/
@[instance_reducible]
def qrrRingGraded : GradedRing (qrrRingGrading F 𝒜 pos degx) where
  decompose' := qrrRingDecompose F 𝒜 pos degx
  left_inv := qrrRingDecompose_left_inv F 𝒜 pos degx
  right_inv := qrrRingDecompose_right_inv F 𝒜 pos degx
  one_mem := qrrRingGrading_one_mem F 𝒜 pos degx
  mul_mem _ _ _ _ ha hb := qrrRingGrading_mul_mem F 𝒜 pos degx ha hb


/-- Homogeneous elements of `A_F` satisfy the Koszul supercommutation rule. -/
theorem qrrRing_supercomm {i j : ℤ × ZMod 2} {a b : variableRing F 𝒜 pos degx}
    (ha : a ∈ qrrRingGrading F 𝒜 pos degx i) (hb : b ∈ qrrRingGrading F 𝒜 pos degx j) :
    a * b = if i.2 = 1 ∧ j.2 = 1 then -(b * a) else b * a := by
  rcases i with ⟨u, p⟩
  rcases j with ⟨v, q⟩
  by_cases hup : (u : ZMod 2) = p
  · by_cases hvq : (v : ZMod 2) = q
    · subst hup; subst hvq
      change a ∈ if (u : ZMod 2) = (u : ZMod 2) then _ else ⊥ at ha
      change b ∈ if (v : ZMod 2) = (v : ZMod 2) then _ else ⊥ at hb
      simp only [↓reduceIte] at ha hb
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact qrrRing_degreewise_supercomm F 𝒜 pos degx u v x y
    · change b ∈ if (v : ZMod 2) = q then _ else ⊥ at hb
      simp only [hvq, ↓reduceIte] at hb
      have hb0 : b = 0 := hb
      simp [hb0]
  · change a ∈ if (u : ZMod 2) = p then _ else ⊥ at ha
    simp only [hup, ↓reduceIte] at ha
    have ha0 : a = 0 := ha
    simp [ha0]

/-- The supercommutative ring structure on the QRR coefficient ring `A_F`. -/
@[instance_reducible]
def qrrRingSupercommutative : SupercommutativeRing (variableRing F 𝒜 pos degx) where
  grading := qrrRingGrading F 𝒜 pos degx
  graded := qrrRingGraded F 𝒜 pos degx
  supercomm ha hb := qrrRing_supercomm F 𝒜 pos degx ha hb

/-- The stage-filtration uniformity on `A_F`, whose underlying topology is
`coefficientRingTopology`. -/
@[instance_reducible]
def qrrRingUniformSpace : UniformSpace (variableRing F 𝒜 pos degx) :=
  let q := polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  @UniformSpace.replaceTopology _ (coefficientRingTopology (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos)
    (⨅ n : ℕ, UniformSpace.comap
      (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥)
    (by
      rw [UniformSpace.toTopologicalSpace_iInf]
      simp [UniformSpace.toTopologicalSpace_comap, UniformSpace.toTopologicalSpace_bot,
        coefficientRingTopology, degreewiseCompletionTopology]
      rfl)

theorem qrrRingIsUniformAddGroup :
    @IsUniformAddGroup (variableRing F 𝒜 pos degx) (qrrRingUniformSpace F 𝒜 pos degx) _ := by
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  have hcomp_add : ∀ (a b : variableRing F 𝒜 pos degx) (w : ℤ),
      degreewiseCompletionComponent q (a + b) w =
        degreewiseCompletionComponent q a w + degreewiseCompletionComponent q b w := by
    intro a b w
    rfl
  have hcomp_zero : ∀ w : ℤ,
      degreewiseCompletionComponent q (0 : variableRing F 𝒜 pos degx) w = 0 := by
    intro w
    rfl
  let D : ∀ n : ℕ, variableRing F 𝒜 pos degx →+
      (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := fun n =>
    { toFun := fun x w => (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)
      map_zero' := by
        funext w
        simp [hcomp_zero]
      map_add' := by
        intro x y
        funext w
        simp [hcomp_add] }
  have hI : ∀ n : ℕ, @IsUniformAddGroup (variableRing F 𝒜 pos degx)
      (UniformSpace.comap (D n) ⊥) _ := by
    intro n
    letI : UniformSpace (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⊥
    haveI : DiscreteUniformity (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⟨rfl⟩
    haveI : IsUniformAddGroup (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) :=
      inferInstance
    exact IsUniformAddGroup.comap (D n)
  have hInf := isUniformAddGroup_iInf (us' := fun n : ℕ => UniformSpace.comap (D n) ⊥) hI
  letI : UniformSpace (variableRing F 𝒜 pos degx) := qrrRingUniformSpace F 𝒜 pos degx
  refine ⟨?_⟩
  exact hInf.uniformContinuous_sub

theorem qrrRingIsTopologicalRing :
    @IsTopologicalRing (variableRing F 𝒜 pos degx)
      (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace _ := by
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  have htop : (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace =
      ⨅ n : ℕ, TopologicalSpace.induced
        (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥ := by
    unfold qrrRingUniformSpace
    show coefficientRingTopology (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos = _
    simp only [coefficientRingTopology, degreewiseCompletionTopology]
    rfl
  rw [htop]
  classical
  have hcomp_add : ∀ (a b : variableRing F 𝒜 pos degx) (w : ℤ),
      degreewiseCompletionComponent q (a + b) w =
        degreewiseCompletionComponent q a w + degreewiseCompletionComponent q b w := by
    intro a b w
    rfl
  have hcomp_zero : ∀ w : ℤ,
      degreewiseCompletionComponent q (0 : variableRing F 𝒜 pos degx) w = 0 := by
    intro w
    rfl
  have hcomp_of_self : ∀ (t : ℤ) (z : ((q.quotientTower t).lim)),
      degreewiseCompletionComponent q (degreewiseCompletionOf q t z) t = z := by
    intro t z
    change (DirectSum.of (fun w : ℤ => ↥((q.quotientTower w).lim)) t z) t = z
    exact DFinsupp.single_eq_same
  have hcomp_of_ne : ∀ {s t : ℤ} (h : t ≠ s) (z : ((q.quotientTower s).lim)),
      degreewiseCompletionComponent q (degreewiseCompletionOf q s z) t = 0 := by
    intro s t h z
    change (DirectSum.of (fun w : ℤ => ↥((q.quotientTower w).lim)) s z) t = 0
    exact DFinsupp.single_eq_of_ne h
  have hprodπ : ∀ (n : ℕ) {u v : ℤ} {a a' : ((q.quotientTower u).lim)}
      {b b' : ((q.quotientTower v).lim)},
      (q.quotientTower u).limπ n a = (q.quotientTower u).limπ n a' →
      (q.quotientTower v).limπ n b = (q.quotientTower v).limπ n b' →
      (q.quotientTower (u + v)).limπ n (q.coordinatewiseProduct u v a b) =
        (q.quotientTower (u + v)).limπ n (q.coordinatewiseProduct u v a' b') := by
    intro n u v a a' b b' ha hb
    have key : ∀ (t : ℤ) (z : ((q.quotientTower t).lim)),
        TauCeti.ModuleTower.quotientsObjEquiv _ (q.kernel_antitone t) n
            ((q.quotientTower t).limπ n z) =
          (q.quotientTowerLimEquiv t z).1 n := by
      intro t z
      rw [q.quotientTowerLimEquiv_apply, TauCeti.ModuleTower.limπ_apply]
    apply (TauCeti.ModuleTower.quotientsObjEquiv _ (q.kernel_antitone (u + v)) n).injective
    rw [key, key, q.coordinatewiseProduct_apply, q.coordinatewiseProduct_apply,
      ← key u a, ← key u a', ← key v b, ← key v b', ha, hb]
  have hdecomp : ∀ a : variableRing F 𝒜 pos degx,
      a = ∑ u ∈ (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support,
        degreewiseCompletionOf q u (degreewiseCompletionComponent q a u) := by
    intro a
    have h2 : (∑ u ∈ (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support,
        DFinsupp.single u ((show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a) u)) =
        (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a) :=
      DFinsupp.sum_single
    refine h2.symm.trans ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    rfl
  have hdecompU : ∀ (a : variableRing F 𝒜 pos degx) (U : Finset ℤ),
      (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support ⊆ U →
      a = ∑ u ∈ U, degreewiseCompletionOf q u (degreewiseCompletionComponent q a u) := by
    intro a U hU
    conv_lhs => rw [hdecomp a]
    refine Finset.sum_subset hU ?_
    intro u _ huS
    have h0 : degreewiseCompletionComponent q a u = 0 := by
      change (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a) u = 0
      exact DFinsupp.notMem_support_iff.mp huS
    rw [h0, map_zero]
  have hcomp_sum : ∀ (s : Finset ℤ) (g : ℤ → variableRing F 𝒜 pos degx) (w : ℤ),
      degreewiseCompletionComponent q (∑ u ∈ s, g u) w =
        ∑ u ∈ s, degreewiseCompletionComponent q (g u) w := by
    intro s g w
    induction s using Finset.induction with
    | empty => simp [hcomp_zero]
    | insert u s hu ih =>
      rw [Finset.sum_insert hu, Finset.sum_insert hu, hcomp_add, ih]
  have hformula : ∀ (n : ℕ) (a b : variableRing F 𝒜 pos degx) (U V : Finset ℤ),
      (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support ⊆ U →
      (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from b).support ⊆ V → ∀ w : ℤ,
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q (a * b) w) =
        ∑ u ∈ U, ∑ v ∈ V, (q.quotientTower w).limπ n
          (degreewiseCompletionComponent q
            (degreewiseCompletionOf q u (degreewiseCompletionComponent q a u) *
              degreewiseCompletionOf q v (degreewiseCompletionComponent q b v)) w) := by
    intro n a b U V hU hV w
    conv_lhs => rw [hdecompU a U hU, hdecompU b V hV]
    rw [Finset.sum_mul_sum]
    rw [hcomp_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hcomp_sum, map_sum]
  have hclaim : ∀ (n : ℕ) (x x' y y' : variableRing F 𝒜 pos degx),
      (∀ w : ℤ, (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) =
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x' w)) →
      (∀ w : ℤ, (q.quotientTower w).limπ n (degreewiseCompletionComponent q y w) =
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q y' w)) →
      ∀ w : ℤ, (q.quotientTower w).limπ n (degreewiseCompletionComponent q (x * y) w) =
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q (x' * y') w) := by
    intro n x x' y y' hx hy w
    let U := (show (⨁ t : ℤ, ↥((q.quotientTower t).lim)) from x).support ∪
      (show (⨁ t : ℤ, ↥((q.quotientTower t).lim)) from x').support
    let V := (show (⨁ t : ℤ, ↥((q.quotientTower t).lim)) from y).support ∪
      (show (⨁ t : ℤ, ↥((q.quotientTower t).lim)) from y').support
    rw [hformula n x y U V (Finset.subset_union_left) (Finset.subset_union_left) w,
      hformula n x' y' U V (Finset.subset_union_right) (Finset.subset_union_right) w]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [degreewiseCompletionOf_mul, degreewiseCompletionOf_mul]
    by_cases hw : w = u + v
    · subst hw
      rw [hcomp_of_self, hcomp_of_self]
      exact hprodπ n (hx u) (hy v)
    · rw [hcomp_of_ne hw, hcomp_of_ne hw, map_zero]
  letI : TopologicalSpace (variableRing F 𝒜 pos degx) :=
    ⨅ n : ℕ, TopologicalSpace.induced
      (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥
  refine { toContinuousAdd := ?_, toContinuousMul := ?_, toContinuousNeg := ?_ }
  · apply continuousAdd_iInf
    intro n
    letI : TopologicalSpace (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⊥
    haveI : DiscreteTopology (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⟨rfl⟩
    letI : TopologicalSpace (variableRing F 𝒜 pos degx) := TopologicalSpace.induced
      (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥
    refine ⟨?_⟩
    have hD := @continuous_induced_dom _ _
      (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥
    rw [continuous_induced_rng]
    have heq : (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ∘
        (fun p : variableRing F 𝒜 pos degx × variableRing F 𝒜 pos degx => p.1 + p.2) =
        (fun s : (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) ×
            (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) => s.1 + s.2) ∘
          (fun p : variableRing F 𝒜 pos degx × variableRing F 𝒜 pos degx =>
            ((fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
              (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) p.1,
             (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
              (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) p.2)) := by
      funext p
      funext w
      simp only [Function.comp_apply, Pi.add_apply]
      rw [hcomp_add, map_add]
    rw [heq]
    exact continuous_of_discreteTopology.comp (hD.prodMap hD)
  · apply continuousMul_iInf
    intro n
    letI : TopologicalSpace (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⊥
    haveI : DiscreteTopology (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⟨rfl⟩
    letI : TopologicalSpace (variableRing F 𝒜 pos degx) := TopologicalSpace.induced
      (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥
    refine ⟨?_⟩
    have hD := @continuous_induced_dom _ _
      (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥
    rw [continuous_induced_rng]
    have hloc : IsLocallyConstant
        ((fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ∘
          (fun p : variableRing F 𝒜 pos degx × variableRing F 𝒜 pos degx => p.1 * p.2)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro p
      have hopen : IsOpen {y : variableRing F 𝒜 pos degx × variableRing F 𝒜 pos degx |
          (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
            (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) y.1 =
            (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
              (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) p.1 ∧
          (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
            (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) y.2 =
            (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
              (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) p.2} := by
        have h1 : IsOpen ((fun y : variableRing F 𝒜 pos degx × variableRing F 𝒜 pos degx =>
            (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
              (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) y.1) ⁻¹'
            {(fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
              (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) p.1}) :=
          (isOpen_discrete _).preimage (hD.comp continuous_fst)
        have h2 : IsOpen ((fun y : variableRing F 𝒜 pos degx × variableRing F 𝒜 pos degx =>
            (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
              (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) y.2) ⁻¹'
            {(fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
              (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) p.2}) :=
          (isOpen_discrete _).preimage (hD.comp continuous_snd)
        exact (h1.inter h2)
      filter_upwards [hopen.mem_nhds (show p ∈ _ from ⟨rfl, rfl⟩)] with y hy
      funext w
      exact hclaim n y.1 p.1 y.2 p.2 (fun w' => congrFun hy.1 w') (fun w' => congrFun hy.2 w') w
    exact hloc.continuous
  · apply continuousNeg_iInf
    intro n
    letI : TopologicalSpace (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⊥
    haveI : DiscreteTopology (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⟨rfl⟩
    letI : TopologicalSpace (variableRing F 𝒜 pos degx) := TopologicalSpace.induced
      (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥
    refine ⟨?_⟩
    have hD := @continuous_induced_dom _ _
      (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥
    rw [continuous_induced_rng]
    have hcomp_neg : ∀ (a : variableRing F 𝒜 pos degx) (w : ℤ),
        degreewiseCompletionComponent q (-a) w = -degreewiseCompletionComponent q a w := by
      intro a w
      have h : degreewiseCompletionComponent q a w +
          degreewiseCompletionComponent q (-a) w = 0 := by
        rw [← hcomp_add, add_neg_cancel, hcomp_zero]
      exact eq_neg_of_add_eq_zero_right h
    have heq : (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ∘
        (fun p : variableRing F 𝒜 pos degx => -p) =
        (fun s : (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) => -s) ∘
          (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
            (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) := by
      funext p
      funext w
      simp only [Function.comp_apply, Pi.neg_apply]
      rw [hcomp_neg, map_neg]
    rw [heq]
    exact continuous_of_discreteTopology.comp hD

/-- The stage projection at level `n` vanishes exactly when every degree component
vanishes at level `n`. -/
theorem stageProjection_eq_zero_iff_limπ (n : ℕ) (a : variableRing F 𝒜 pos degx) :
    stageProjection (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
        degx pos n a = 0 ↔
      ∀ w : ℤ, ((polyQuotientData (novikovDegree F)
          (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).limπ n
        (degreewiseCompletionComponent (polyQuotientData (novikovDegree F)
          (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) a w) = 0 := by
  classical
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  have hhom : ∀ (w : ℤ) (x : ((q.quotientTower w).lim)),
      stageProjection (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
          degx pos n (degreewiseCompletionOf q w x) = 0 ↔
        (q.quotientTower w).limπ n x = 0 := by
    intro w x
    change stageProjection (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
          degx pos n
          (degreewiseCompletionOf (polyQuotientData (novikovDegree F)
            (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) w x) = 0 ↔
        ((polyQuotientData (novikovDegree F)
          (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).limπ n x = 0
    obtain ⟨g, hg⟩ := degreewiseCompletion_exists_rep (polyQuotientData (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) n w x
    rw [stageProjection_of (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
      degx pos n w x g hg, Ideal.Quotient.eq_zero_iff_mem]
    have hx : x.val n = TauCeti.ModuleTower.quotientsπ _ ((polyQuotientData (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).kernel_antitone w) n g := by
      apply (TauCeti.ModuleTower.quotientsObjEquiv _ ((polyQuotientData (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).kernel_antitone w) n).injective
      rw [hg, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    rw [TauCeti.ModuleTower.limπ_apply, hx]
    exact Iff.trans (by simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        Submodule.coe_subtype])
      (TauCeti.ModuleTower.quotientsπ_eq_zero_iff _ _).symm
  have hdecomp : a = ∑ w ∈ (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support,
      degreewiseCompletionOf q w (degreewiseCompletionComponent q a w) := by
    have h2 : (∑ u ∈ (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support,
        DFinsupp.single u ((show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a) u)) =
        (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a) :=
      DFinsupp.sum_single
    refine h2.symm.trans ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    rfl
  have hmem : ∀ w : ℤ, stageProjection (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
        (degreewiseCompletionOf q w (degreewiseCompletionComponent q a w)) ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading (novikovDegree F) degx).piece
        (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) w :=
    fun w => stageProjection_mem (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n w _
  have hInt : DirectSum.IsInternal (TauCeti.GradedAlgebra.quotientPiece
      (polyGrading (novikovDegree F) degx).piece
      (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)) := by
    letI := polyGradedAlgebra degx (novikovDegree F)
    exact TauCeti.GradedAlgebra.isInternal_quotientPiece _ _
      (filtration_isHomogeneous (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (novikovDegree F) n)
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt
  constructor
  · intro ha w
    rw [hdecomp, map_sum] at ha
    by_cases hw : w ∈ (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support
    · have hdistrib : (DirectSum.component ℂ ℤ _ w) (e.symm
            (∑ u ∈ (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support,
              stageProjection (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
                degx pos n (degreewiseCompletionOf q u (degreewiseCompletionComponent q a u)))) =
          ∑ u ∈ (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support,
            (DirectSum.component ℂ ℤ _ w) (e.symm (stageProjection (novikovDegree F)
              (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
              (degreewiseCompletionOf q u (degreewiseCompletionComponent q a u)))) :=
        map_sum (DirectSum.component ℂ ℤ _ w ∘ₗ e.symm.toLinearMap) _ _
      have hsum0 : (∑ u ∈ (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support,
            (DirectSum.component ℂ ℤ _ w) (e.symm (stageProjection (novikovDegree F)
              (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
              (degreewiseCompletionOf q u (degreewiseCompletionComponent q a u))))) = 0 := by
        rw [← hdistrib, ha]
        change (DirectSum.component ℂ ℤ _ w) (e.symm.toLinearMap 0) = 0
        rw [show e.symm.toLinearMap 0 = 0 from e.symm.map_zero]
        exact DFinsupp.zero_apply w
      have hsingle : (∑ u ∈ (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a).support,
            (DirectSum.component ℂ ℤ _ w) (e.symm (stageProjection (novikovDegree F)
              (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
              (degreewiseCompletionOf q u (degreewiseCompletionComponent q a u))))) =
          (DirectSum.component ℂ ℤ _ w) (e.symm (stageProjection (novikovDegree F)
            (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
            (degreewiseCompletionOf q w (degreewiseCompletionComponent q a w)))) :=
        Finset.sum_eq_single w (fun u _ hu =>
          DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem_ne hInt hu (hmem u))
          (fun hw' => absurd hw hw')
      rw [hsingle] at hsum0
      have hterm0 : (⟨stageProjection (novikovDegree F)
            (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
            (degreewiseCompletionOf q w (degreewiseCompletionComponent q a w)), hmem w⟩ :
          ↥(TauCeti.GradedAlgebra.quotientPiece (polyGrading (novikovDegree F) degx).piece
            (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) w)) = 0 := by
        rw [← DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem hInt (hmem w)]
        exact hsum0
      have hterm : stageProjection (novikovDegree F)
            (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
            (degreewiseCompletionOf q w (degreewiseCompletionComponent q a w)) = 0 :=
        Subtype.ext_iff.mp hterm0
      exact (hhom w _).mp hterm
    · have hc0 : degreewiseCompletionComponent q a w = 0 := by
        change (show (⨁ w : ℤ, ↥((q.quotientTower w).lim)) from a) w = 0
        exact DFinsupp.notMem_support_iff.mp hw
      rw [hc0, map_zero]
  · intro hlim
    rw [hdecomp, map_sum]
    exact Finset.sum_eq_zero fun w _ => (hhom w _).mpr (hlim w)

/-- The stage filtration on the QRR coefficient ring `A_F`: stage `0` is the whole ring
`⊤`, and stage `n + 1` is the kernel of the stage projection
`stageProjection (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n` to `P / I_(n+1)`. This filtration
is decreasing and separated, but it is not multiplicative and `A_F` is not complete as a whole
for it: `A_F` is the direct sum of its homogeneous pieces, and only each piece is complete. -/
def qrrRingFiltration : ℕ → Ideal (variableRing F 𝒜 pos degx) := fun n =>
  match n with
  | 0 => ⊤
  | n + 1 => RingHom.ker
      (stageProjection (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n).toRingHom

/-- Degreewise completeness and separatedness of the stage filtration on `A_F`: every
`(ℤ × ZMod 2)`-homogeneous piece of `A_F` is complete in the stage topology of
`qrrRingUniformSpace`, and the stage filtration `qrrRingFiltration` (stage `0` equal to `⊤`,
stage `n + 1` the kernel of the projection to `P / I_(n+1)`) is decreasing and separated
(only `0` lies in every stage). No whole-ring completeness and no multiplicativity
`F^i · F^j ⊆ F^(i+j)` is asserted: both fail for `A_F` with this filtration. -/
theorem qrrRing_completeSeparated :
    letI := qrrRingSupercommutative F 𝒜 pos degx
    letI := qrrRingUniformSpace F 𝒜 pos degx
    (∀ w : ℤ × ZMod 2, IsComplete
        (SupercommutativeRing.grading (A := variableRing F 𝒜 pos degx) w :
          Set (variableRing F 𝒜 pos degx))) ∧
      Antitone (qrrRingFiltration F 𝒜 pos degx) ∧
      qrrRingFiltration F 𝒜 pos degx 0 = ⊤ ∧
      ∀ a : variableRing F 𝒜 pos degx,
        (∀ n, a ∈ qrrRingFiltration F 𝒜 pos degx n) → a = 0 := by
  letI := qrrRingSupercommutative F 𝒜 pos degx
  letI := qrrRingUniformSpace F 𝒜 pos degx
  haveI : IsUniformAddGroup (variableRing F 𝒜 pos degx) :=
    qrrRingIsUniformAddGroup F 𝒜 pos degx
  classical
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  have htop : (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace =
      ⨅ n : ℕ, TopologicalSpace.induced
        (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥ := by
    unfold qrrRingUniformSpace
    show coefficientRingTopology (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos = _
    simp only [coefficientRingTopology, degreewiseCompletionTopology]
    rfl
  have hnhds0 : 𝓝 (0 : variableRing F 𝒜 pos degx) =
      ⨅ n : ℕ, 𝓟 ((fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⁻¹' {0}) := by
    have h0 : 𝓝 (0 : variableRing F 𝒜 pos degx) =
        @nhds _ (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace 0 := rfl
    rw [h0, htop, nhds_iInf]
    refine iInf_congr fun n => ?_
    letI : TopologicalSpace (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⊥
    rw [nhds_induced]
    haveI : DiscreteTopology (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⟨rfl⟩
    have hD0 : (fun w : ℤ => (q.quotientTower w).limπ n
        (degreewiseCompletionComponent q (0 : variableRing F 𝒜 pos degx) w)) = 0 := by
      funext w
      show (q.quotientTower w).limπ n (degreewiseCompletionComponent q 0 w) = 0
      have hc0 : degreewiseCompletionComponent q (0 : variableRing F 𝒜 pos degx) w = 0 := rfl
      rw [hc0]
      exact LinearMap.map_zero _
    rw [hD0, nhds_discrete, Filter.comap_pure]
  have hmem_fil : ∀ (n : ℕ) (x : variableRing F 𝒜 pos degx),
      x ∈ qrrRingFiltration F 𝒜 pos degx (n + 1) ↔
        stageProjection (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
          degx pos n x = 0 :=
    fun n x => Iff.rfl
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro wp
    rcases wp with ⟨w, p⟩
    by_cases hpar : (w : ZMod 2) = p
    · subst hpar
      have hset : ((SupercommutativeRing.grading (A := variableRing F 𝒜 pos degx)
          (w, (w : ZMod 2))) : Set (variableRing F 𝒜 pos degx)) =
          Set.range (degreewiseCompletionOf q w) := by
        ext a
        show a ∈ qrrRingGrading F 𝒜 pos degx (w, (w : ZMod 2)) ↔
          a ∈ Set.range (degreewiseCompletionOf q w)
        change a ∈ (if (w : ZMod 2) = (w : ZMod 2) then
          (LinearMap.range (degreewiseCompletionOf q w)).toAddSubgroup else ⊥) ↔ _
        simp only [↓reduceIte]
        exact Iff.rfl
      rw [hset]
      have hnhds_e : Filter.comap (degreewiseCompletionOf q w)
            (𝓝 (0 : variableRing F 𝒜 pos degx)) =
          𝓝 (0 : ((q.quotientTower w).lim)) := by
        have hker : ∀ n : ℕ, Filter.comap (degreewiseCompletionOf q w)
            (𝓟 ((fun (x : variableRing F 𝒜 pos degx) (u : ℤ) =>
              (q.quotientTower u).limπ n (degreewiseCompletionComponent q x u)) ⁻¹' {0})) =
            𝓟 ((LinearMap.ker ((q.quotientTower w).limπ n)) :
              Set ((q.quotientTower w).lim)) := by
          intro n
          rw [Filter.comap_principal]
          congr 1
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, LinearMap.mem_ker]
          have hcomp_self : degreewiseCompletionComponent q
              (degreewiseCompletionOf q w x) w = x := by
            change (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w x) w = x
            exact DFinsupp.single_eq_same
          have hcomp_ne : ∀ {u : ℤ}, u ≠ w →
              degreewiseCompletionComponent q (degreewiseCompletionOf q w x) u = 0 := by
            intro u hu
            change (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w x) u = 0
            exact DFinsupp.single_eq_of_ne hu
          constructor
          · intro h
            have hw := congrFun h w
            simp only [Pi.zero_apply] at hw
            rwa [hcomp_self] at hw
          · intro h
            funext u
            by_cases hu : u = w
            · subst hu
              rw [hcomp_self]
              exact h
            · simp only [hcomp_ne hu, Pi.zero_apply, LinearMap.map_zero]
        rw [hnhds0, Filter.comap_iInf, iInf_congr hker]
        apply le_antisymm
        · intro t ht
          obtain ⟨N, -, hsub⟩ :=
            (TauCeti.ModuleTower.hasBasis_nhds_zero (q.quotientTower w)).mem_iff.mp ht
          exact Filter.mem_iInf_of_mem N
            (Filter.mem_of_superset (Filter.mem_principal_self _) hsub)
        · apply le_iInf
          intro n
          exact Filter.le_principal_iff.mpr
            ((TauCeti.ModuleTower.hasBasis_nhds_zero (q.quotientTower w)).mem_of_mem trivial)
      have hInd : IsUniformInducing (degreewiseCompletionOf q w :
          ((q.quotientTower w).lim) → variableRing F 𝒜 pos degx) := by
        refine ⟨?_⟩
        rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap]
        have hfun : (fun p : (variableRing F 𝒜 pos degx) × (variableRing F 𝒜 pos degx) =>
              p.2 - p.1) ∘
            (fun p : ((q.quotientTower w).lim) × ((q.quotientTower w).lim) =>
              ((degreewiseCompletionOf q w) p.1, (degreewiseCompletionOf q w) p.2)) =
            (degreewiseCompletionOf q w) ∘
              (fun p : ((q.quotientTower w).lim) × ((q.quotientTower w).lim) => p.2 - p.1) := by
          funext p
          simp [map_sub]
        rw [hfun, ← Filter.comap_comap, hnhds_e]
      exact (completeSpace_iff_isComplete_range hInd).mp inferInstance
    · have hset0 : ((SupercommutativeRing.grading (A := variableRing F 𝒜 pos degx)
          (w, p)) : Set (variableRing F 𝒜 pos degx)) = {0} := by
        ext a
        show a ∈ qrrRingGrading F 𝒜 pos degx (w, p) ↔ a ∈ ({0} : Set _)
        change a ∈ (if (w : ZMod 2) = p then
          (LinearMap.range (degreewiseCompletionOf q w)).toAddSubgroup else ⊥) ↔ _
        rw [if_neg hpar]
        simp
      rw [hset0]
      intro f _ hf_le
      rw [Filter.le_principal_iff] at hf_le
      exact ⟨0, rfl, le_trans (Filter.le_pure_iff.mpr hf_le) (pure_le_nhds 0)⟩
  · intro a b hab x hx
    rcases a with _ | n
    · exact Submodule.mem_top
    · obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      have hx0 : stageProjection (novikovDegree F)
          (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m x = 0 :=
        (hmem_fil m x).mp hx
      have hlim := (stageProjection_eq_zero_iff_limπ F 𝒜 pos degx m x).mp hx0
      have hle : n ≤ m := by omega
      have hlimn : ∀ w : ℤ, ((polyQuotientData (novikovDegree F)
            (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).limπ n
          (degreewiseCompletionComponent q x w) = 0 := by
        intro w
        have htrans : ((q.quotientTower w).transitionOfLE hle)
            (((q.quotientTower w).limπ m) (degreewiseCompletionComponent q x w)) =
            ((q.quotientTower w).limπ n) (degreewiseCompletionComponent q x w) := by
          rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.limπ_apply,
            TauCeti.ModuleTower.transitionOfLE_coe_lim]
        rw [← htrans, hlim w]
        exact map_zero _
      exact (hmem_fil n x).mpr
        ((stageProjection_eq_zero_iff_limπ F 𝒜 pos degx n x).mpr hlimn)
  · intro a ha
    refine DFinsupp.ext fun w => ?_
    have hcomp0 : degreewiseCompletionComponent q a w = 0 := by
      apply TauCeti.ModuleTower.lim_ext
      intro n
      rw [LinearMap.map_zero]
      have hstage : stageProjection (novikovDegree F)
          (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n a = 0 :=
        (hmem_fil n a).mp (ha (n + 1))
      exact (stageProjection_eq_zero_iff_limπ F 𝒜 pos degx n a).mp hstage w
    exact hcomp0

theorem qrrRing_topologyConditions :
    letI := qrrRingSupercommutative F 𝒜 pos degx
    letI := qrrRingUniformSpace F 𝒜 pos degx
    ((∀ w : ℤ × ZMod 2, IsComplete
        (SupercommutativeRing.grading (A := variableRing F 𝒜 pos degx) w :
          Set (variableRing F 𝒜 pos degx))) ∧
      (∀ U ∈ nhds (0 : variableRing F 𝒜 pos degx), ∃ n,
        ((qrrRingFiltration F 𝒜 pos degx n) : Set (variableRing F 𝒜 pos degx)) ⊆ U)) := by
  letI := qrrRingSupercommutative F 𝒜 pos degx
  letI := qrrRingUniformSpace F 𝒜 pos degx
  classical
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  have htop : (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace =
      ⨅ n : ℕ, TopologicalSpace.induced
        (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥ := by
    unfold qrrRingUniformSpace
    show coefficientRingTopology (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos = _
    simp only [coefficientRingTopology, degreewiseCompletionTopology]
    rfl
  have hnhds0 : 𝓝 (0 : variableRing F 𝒜 pos degx) =
      ⨅ n : ℕ, 𝓟 ((fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⁻¹' {0}) := by
    have h0 : 𝓝 (0 : variableRing F 𝒜 pos degx) =
        @nhds _ (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace 0 := rfl
    rw [h0, htop, nhds_iInf]
    refine iInf_congr fun n => ?_
    letI : TopologicalSpace (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⊥
    rw [nhds_induced]
    haveI : DiscreteTopology (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⟨rfl⟩
    have hD0 : (fun w : ℤ => (q.quotientTower w).limπ n
        (degreewiseCompletionComponent q (0 : variableRing F 𝒜 pos degx) w)) = 0 := by
      funext w
      show (q.quotientTower w).limπ n (degreewiseCompletionComponent q 0 w) = 0
      have hc0 : degreewiseCompletionComponent q (0 : variableRing F 𝒜 pos degx) w = 0 := rfl
      rw [hc0]
      exact LinearMap.map_zero _
    rw [hD0, nhds_discrete, Filter.comap_pure]
  have hbasis : (𝓝 (0 : variableRing F 𝒜 pos degx)).HasBasis (fun S : Set ℕ => S.Finite)
      (fun S => ⋂ n ∈ S, (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⁻¹' {0}) := by
    rw [hnhds0]
    exact Filter.hasBasis_iInf_principal_finite _
  refine ⟨(qrrRing_completeSeparated F 𝒜 pos degx).1, ?_⟩
  intro U hU
  obtain ⟨S, hSfin, hsub⟩ := hbasis.mem_iff.mp hU
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ∈ S, n ≤ N := by
    obtain ⟨N, hN⟩ := hSfin.bddAbove
    exact ⟨N, fun n hn => hN hn⟩
  refine ⟨N + 1, fun x hx => hsub ?_⟩
  have hx0 : stageProjection (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos N x = 0 := hx
  have hlim := (stageProjection_eq_zero_iff_limπ F 𝒜 pos degx N x).mp hx0
  simp only [Set.mem_iInter]
  intro n hn
  show (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) x = 0
  funext w
  show ((q.quotientTower w).limπ n) (degreewiseCompletionComponent q x w) = 0
  have hle : n ≤ N := hN n hn
  have htrans : ((q.quotientTower w).transitionOfLE hle)
      (((q.quotientTower w).limπ N) (degreewiseCompletionComponent q x w)) =
      ((q.quotientTower w).limπ n) (degreewiseCompletionComponent q x w) := by
    rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.limπ_apply,
      TauCeti.ModuleTower.transitionOfLE_coe_lim]
  rw [← htrans, hlim w]
  exact map_zero _

instance qrrRingT2Space :
    @T2Space _ (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace := by
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  have htop : (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace =
      ⨅ n : ℕ, TopologicalSpace.induced
        (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥ := by
    unfold qrrRingUniformSpace
    show coefficientRingTopology (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos = _
    simp only [coefficientRingTopology, degreewiseCompletionTopology]
    rfl
  rw [htop]
  letI : TopologicalSpace (variableRing F 𝒜 pos degx) :=
    ⨅ n : ℕ, TopologicalSpace.induced
      (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥
  letI : ∀ n : ℕ, TopologicalSpace
      (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := fun _ => ⊥
  letI : ∀ n : ℕ, DiscreteTopology
      (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := fun _ => ⟨rfl⟩
  refine T2Space.of_injective_continuous
    (f := fun (x : variableRing F 𝒜 pos degx) (n : ℕ) (w : ℤ) =>
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ?_ ?_
  · intro x y hxy
    apply DFinsupp.ext
    intro w
    apply TauCeti.ModuleTower.lim_ext
    intro n
    exact congrFun (congrFun hxy n) w
  · apply continuous_pi
    intro n
    exact continuous_iInf_dom (i := n) continuous_induced_dom

/-- The finite-stage truncation of the degree-`w` component of a Novikov series `r ∈ R` in `P_w`. -/
def qrrNovikovTruncPoly
    (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) (w : ℤ) (n : ℕ) :
    (polyGrading (novikovDegree F) degx).piece w :=
  open scoped Classical in
  ⟨∑ d ∈ (r.val.finite_lt (n + 1 : ℝ)).toFinset.filter (fun d => novikovDegree F d = w),
      r.val.coeff d • polyMonomial _ degx 0 d,
    Submodule.sum_mem _ fun d hd => by
      have hdw : novikovDegree F d = w := (Finset.mem_filter.mp hd).2
      have hm := polyMonomial_mem degx (novikovDegree F) 0 d
      rw [Nat.cast_zero, mul_zero, zero_add, hdw] at hm
      exact Submodule.smul_mem _ _ hm⟩

/-- The finite-stage truncations of a Novikov series are compatible across the quotient tower. -/
theorem qrrNovikovTruncPoly_compatible
    (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) (w : ℤ) :
    (fun n =>
      TauCeti.ModuleTower.quotientsπ
        (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
          ((polyGrading (novikovDegree F) degx).piece w).subtype)
        ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).kernel_antitone w) n
        (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n)) ∈
      ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).lim := by
  -- Consecutive stages: φₙ(πₙ₊₁(truncₙ₊₁)) = πₙ(truncₙ₊₁), so it is enough that
  -- truncₙ₊₁ - truncₙ lies in Iₙ₊₁ ∩ P_w. The difference is the sum of Q^d with
  -- n + 1 ≤ energy(d) < n + 2, and each such Q^d generates Iₙ₊₁.
  set q := polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  set piece := (polyGrading (novikovDegree F) degx).piece w
  set Jker : ℕ → Submodule ℂ piece := fun m =>
    ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
      piece.subtype
  set tower := q.quotientTower w
  set fam : tower.Product := fun n =>
    TauCeti.ModuleTower.quotientsπ Jker (q.kernel_antitone w) n
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n)
  refine (TauCeti.ModuleTower.mem_lim (F := tower) (x := fam)).mpr ?_
  intro n
  refine Eq.trans
      (TauCeti.ModuleTower.transition_quotientsπ Jker (q.kernel_antitone w) n
        (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w (n + 1))) ?_
  refine sub_eq_zero.mp ?_
  refine (LinearMap.map_sub
      (TauCeti.ModuleTower.quotientsπ Jker (q.kernel_antitone w) n)
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w (n + 1))
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n)).symm.trans ?_
  refine (TauCeti.ModuleTower.quotientsπ_eq_zero_iff (J := Jker) (hJ := q.kernel_antitone w)
      (n := n) (x := qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w (n + 1) -
        qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n)).mpr ?_
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
  rw [LinearMap.map_sub, Submodule.coe_subtype]
  dsimp only [qrrNovikovTruncPoly]
  classical
  set s0 : Finset (effectiveNumericalCurveClasses F.over.hom) :=
    (r.val.finite_lt (n + 1 : ℝ)).toFinset.filter (fun d => novikovDegree F d = w)
  set s1 : Finset (effectiveNumericalCurveClasses F.over.hom) :=
    (r.val.finite_lt (↑(n + 1) + 1)).toFinset.filter (fun d => novikovDegree F d = w)
  have hsub : s0 ⊆ s1 := by
    intro d hd
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hd ⊢
    obtain ⟨⟨hcoeff, hlt⟩, hdeg⟩ := hd
    refine ⟨⟨hcoeff, lt_trans hlt ?_⟩, hdeg⟩
    rw [Nat.cast_succ]
    exact lt_add_one ((n : ℝ) + 1)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Submodule.sum_mem
      (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) ?_
  intro d hd
  have hd1 : d ∈ s1 := (Finset.mem_sdiff.mp hd).1
  have hd0 : d ∉ s0 := (Finset.mem_sdiff.mp hd).2
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hd1
  obtain ⟨⟨hcoeff, _hlt⟩, hdeg⟩ := hd1
  have hle : ↑(n + 1) ≤ energyOnEffectiveNumericalClasses F.over.hom 𝒜 d := by
    rw [Nat.cast_succ]
    refine not_lt.mp ?_
    intro hlt
    exact hd0 (by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨hcoeff, hlt⟩, hdeg⟩)
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_left _ _ ?_
  exact TwoSidedIdeal.subset_span (Or.inr (Or.inl ⟨d, hle, rfl⟩))

/-- The degree-`w` component in `A_F` of a Novikov series `r ∈ R`. -/
def qrrNovikovExtensionPiece
    (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) (w : ℤ) :
    ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).lim :=
  ⟨fun n =>
    TauCeti.ModuleTower.quotientsπ
      (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
        ((polyGrading (novikovDegree F) degx).piece w).subtype)
      ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).kernel_antitone w) n
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n),
    qrrNovikovTruncPoly_compatible F 𝒜 h𝒜 pos degx r w⟩

/-- The underlying map of the canonical extension from the graded Novikov ring of `F` to `A_F`. -/
def qrrNovikovExtensionFun
    (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) :
    variableRing F 𝒜 pos degx :=
  open scoped Classical in
  have hfin : (novikovDegree F '' r.val.support).Finite := by
    rw [novikovDegree_eq_ordinaryNovikovDegree F]
    exact r.2
  ∑ w ∈ hfin.toFinset,
    degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) w
      (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r w)

theorem qrrNovikovExtensionFun_map_mul
    (r s : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) :
    qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx (r * s) =
      qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r * qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx s := by
  classical
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  let RingEl := ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)
  have henergy_nonneg : ∀ d : effectiveNumericalCurveClasses F.over.hom,
      0 ≤ energyOnEffectiveNumericalClasses F.over.hom 𝒜 d :=
    (ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜).1
  have hfin (t : RingEl) : (novikovDegree F '' t.val.support).Finite := by
    rw [novikovDegree_eq_ordinaryNovikovDegree F]
    exact t.2
  have hval (t : RingEl) (w : ℤ) (n : ℕ) :
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n).1 =
        ∑ d ∈ (t.val.finite_lt (n + 1 : ℝ)).toFinset.filter (fun d => novikovDegree F d = w),
          t.val.coeff d • polyMonomial _ degx 0 d := rfl
  have hcoord (t : RingEl) (w : ℤ) (n : ℕ) :
      TauCeti.ModuleTower.limπ (F := q.quotientTower w) n
          (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w) =
        TauCeti.ModuleTower.quotientsπ
          (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece w).subtype)
          (q.kernel_antitone w) n
          (qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n) := by
    rw [TauCeti.ModuleTower.limπ_apply]
    unfold qrrNovikovExtensionPiece
    rfl
  have hpiece0 (t : RingEl) (w : ℤ) (hw : w ∉ (hfin t).toFinset) :
      qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w = 0 := by
    apply TauCeti.ModuleTower.lim_ext
    intro n
    rw [LinearMap.map_zero, hcoord t w n]
    have htr : qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_zero, hval t w n]
      refine Finset.sum_eq_zero ?_
      intro d hd
      exfalso
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred] at hd
      apply hw
      rw [Set.Finite.mem_toFinset, Set.mem_image]
      refine ⟨d, ?_, hd.2⟩
      rw [TauCeti.NovikovSeries.mem_support]
      exact hd.1.1
    rw [htr, LinearMap.map_zero]; rfl
  have hzero (t : RingEl) (w : ℤ) (hw : w ∉ (hfin t).toFinset) :
      degreewiseCompletionOf q w (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w) = 0 := by
    rw [hpiece0 t w hw, LinearMap.map_zero]
  have hsum (t : RingEl) :
      qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx t =
        ∑ w ∈ (hfin t).toFinset,
          degreewiseCompletionOf q w (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w) := by
    unfold qrrNovikovExtensionFun
    dsimp only
  -- Level formula for the coordinatewise product of the two pieces.
  have hprod (u v : ℤ) (n : ℕ) :
      TauCeti.ModuleTower.limπ (F := q.quotientTower (u + v)) n
          (q.coordinatewiseProduct u v (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r u)
            (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s v)) =
        TauCeti.ModuleTower.quotientsπ
          (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece (u + v)).subtype)
          (q.kernel_antitone (u + v)) n
          ⟨(qrrNovikovTruncPoly F 𝒜 h𝒜 degx r u n).1 *
              (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s v n).1,
            poly_mul_mem (novikovDegree F) degx u v _ _⟩ := by
    apply (TauCeti.ModuleTower.quotientsObjEquiv _ (q.kernel_antitone (u + v)) n).injective
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    have hr : (q.quotientTowerLimEquiv u (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r u)).1 n =
        Submodule.Quotient.mk (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r u n) := by
      rw [QuotientComponentProductData.quotientTowerLimEquiv_apply,
        ← TauCeti.ModuleTower.limπ_apply, hcoord r u n,
        TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    have hs : (q.quotientTowerLimEquiv v (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s v)).1 n =
        Submodule.Quotient.mk (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s v n) := by
      rw [QuotientComponentProductData.quotientTowerLimEquiv_apply,
        ← TauCeti.ModuleTower.limπ_apply, hcoord s v n,
        TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    have hL : TauCeti.ModuleTower.quotientsObjEquiv _ (q.kernel_antitone (u + v)) n
          (TauCeti.ModuleTower.limπ (F := q.quotientTower (u + v)) n
            (q.coordinatewiseProduct u v (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r u)
              (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s v))) =
        (q.quotientTowerLimEquiv (u + v)
          (q.coordinatewiseProduct u v (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r u)
            (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s v))).1 n := by
      rw [QuotientComponentProductData.quotientTowerLimEquiv_apply,
        TauCeti.ModuleTower.limπ_apply]
    rw [hL, QuotientComponentProductData.coordinatewiseProduct_apply, hr, hs, q.product_mk]
  have hprodW (u v w : ℤ) (h : u + v = w) (n : ℕ) :
      TauCeti.ModuleTower.limπ (F := q.quotientTower w) n
          (cast (congrArg (fun d => ↥((q.quotientTower d).lim)) h)
            (q.coordinatewiseProduct u v (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r u)
              (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s v))) =
        TauCeti.ModuleTower.quotientsπ
          (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece w).subtype)
          (q.kernel_antitone w) n
          ⟨(qrrNovikovTruncPoly F 𝒜 h𝒜 degx r u n).1 *
              (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s v n).1,
            by rw [← h]; exact poly_mul_mem (novikovDegree F) degx u v _ _⟩ := by
    subst h
    exact hprod u v n
  have hofcast (u v w : ℤ) (h : u + v = w) (x : ↥((q.quotientTower (u + v)).lim)) :
      degreewiseCompletionOf q (u + v) x =
        degreewiseCompletionOf q w
          (cast (congrArg (fun d => ↥((q.quotientTower d).lim)) h) x) := by
    subst h
    rfl
  -- Expansion of the product of truncations into curve pairs, in the polynomial ring.
  have hexpand (w : ℤ) (n : ℕ) :
      (∑ p ∈ ((hfin r).toFinset ×ˢ (hfin s).toFinset).filter (fun p => p.1 + p.2 = w),
        (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r p.1 n).1 *
          (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s p.2 n).1) =
      ∑ p ∈ (((r.val.finite_lt (n + 1 : ℝ)).toFinset ×ˢ
            (s.val.finite_lt (n + 1 : ℝ)).toFinset).filter
          (fun p => novikovDegree F (p.1 + p.2) = w)),
        (r.val.coeff p.1 * s.val.coeff p.2) • polyMonomial _ degx 0 (p.1 + p.2) := by
    set D := (r.val.finite_lt (n + 1 : ℝ)).toFinset with hDdef
    set E := (s.val.finite_lt (n + 1 : ℝ)).toFinset with hEdef
    set PairDeg := (D ×ˢ E).filter (fun p => novikovDegree F (p.1 + p.2) = w) with hPairDegDef
    set fiberDeg := ((hfin r).toFinset ×ˢ (hfin s).toFinset).filter
      (fun p => p.1 + p.2 = w) with hfiberDegDef
    have hprod_expand (u v : ℤ) :
        (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r u n).1 *
            (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s v n).1 =
          ∑ p ∈ (D.filter (fun d => novikovDegree F d = u)) ×ˢ
              (E.filter (fun d => novikovDegree F d = v)),
            (r.val.coeff p.1 * s.val.coeff p.2) • polyMonomial _ degx 0 (p.1 + p.2) := by
      rw [hval r u n, hval s v n, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [smul_mul_smul_comm, polyMonomial_mul degx 0 0 p.1 p.2]
    have hmaps : ∀ p ∈ PairDeg, (novikovDegree F p.1, novikovDegree F p.2) ∈ fiberDeg := by
      intro p hp
      rw [hPairDegDef, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hpD, hpE⟩, hpdeg⟩ := hp
      rw [hfiberDegDef, Finset.mem_filter, Finset.mem_product]
      have hdmem : novikovDegree F p.1 ∈ (hfin r).toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_image]
        refine ⟨p.1, TauCeti.NovikovSeries.mem_support.mpr ?_, rfl⟩
        rw [hDdef, Set.Finite.mem_toFinset] at hpD
        exact hpD.1
      have hemem : novikovDegree F p.2 ∈ (hfin s).toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_image]
        refine ⟨p.2, TauCeti.NovikovSeries.mem_support.mpr ?_, rfl⟩
        rw [hEdef, Set.Finite.mem_toFinset] at hpE
        exact hpE.1
      refine ⟨⟨hdmem, hemem⟩, ?_⟩
      rw [← map_add]
      exact hpdeg
    have hfilter_eq (u v : ℤ) (huv : u + v = w) :
        PairDeg.filter (fun p => (novikovDegree F p.1, novikovDegree F p.2) = (u, v)) =
          (D.filter (fun d => novikovDegree F d = u)) ×ˢ
            (E.filter (fun d => novikovDegree F d = v)) := by
      ext p
      simp only [hPairDegDef, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hpD, hpE⟩, -⟩, hp1, hp2⟩
        exact ⟨⟨hpD, hp1⟩, ⟨hpE, hp2⟩⟩
      · rintro ⟨⟨hpD, hp1⟩, ⟨hpE, hp2⟩⟩
        refine ⟨⟨⟨hpD, hpE⟩, ?_⟩, hp1, hp2⟩
        rw [map_add, hp1, hp2]
        exact huv
    calc (∑ p ∈ fiberDeg, (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r p.1 n).1 *
            (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s p.2 n).1)
        = ∑ p ∈ fiberDeg, ∑ q ∈ (D.filter (fun d => novikovDegree F d = p.1)) ×ˢ
            (E.filter (fun d => novikovDegree F d = p.2)),
            (r.val.coeff q.1 * s.val.coeff q.2) • polyMonomial _ degx 0 (q.1 + q.2) :=
          Finset.sum_congr rfl fun p _ => hprod_expand p.1 p.2
      _ = ∑ p ∈ fiberDeg, ∑ q ∈ PairDeg.filter
            (fun q => (novikovDegree F q.1, novikovDegree F q.2) = p),
            (r.val.coeff q.1 * s.val.coeff q.2) • polyMonomial _ degx 0 (q.1 + q.2) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          rw [hfiberDegDef, Finset.mem_filter] at hp
          obtain ⟨u, v⟩ := p
          rw [hfilter_eq u v hp.2]
      _ = ∑ p ∈ PairDeg, (r.val.coeff p.1 * s.val.coeff p.2) •
            polyMonomial _ degx 0 (p.1 + p.2) :=
          Finset.sum_fiberwise_of_maps_to hmaps _
  -- The low-energy pair sum is the truncation of the product, in the polynomial ring.
  have hlow (w : ℤ) (n : ℕ) :
      (∑ p ∈ ((((r.val.finite_lt (n + 1 : ℝ)).toFinset ×ˢ
              (s.val.finite_lt (n + 1 : ℝ)).toFinset).filter
            (fun p => novikovDegree F (p.1 + p.2) = w)).filter
          (fun p => energyOnEffectiveNumericalClasses F.over.hom 𝒜 (p.1 + p.2) < (n + 1 : ℝ))),
        (r.val.coeff p.1 * s.val.coeff p.2) • polyMonomial _ degx 0 (p.1 + p.2)) =
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx (r * s) w n).1 := by
    set D := (r.val.finite_lt (n + 1 : ℝ)).toFinset with hDdef
    set E := (s.val.finite_lt (n + 1 : ℝ)).toFinset with hEdef
    set PairDeg := (D ×ˢ E).filter (fun p => novikovDegree F (p.1 + p.2) = w) with hPairDegDef
    set PairLow := PairDeg.filter (fun p =>
      energyOnEffectiveNumericalClasses F.over.hom 𝒜 (p.1 + p.2) < (n + 1 : ℝ)) with hPairLowDef
    set Tlow := PairLow.image (fun p => p.1 + p.2) with hTlowDef
    set Srs := ((r * s).val.finite_lt (n + 1 : ℝ)).toFinset.filter
      (fun d => novikovDegree F d = w) with hSrsDef
    have henergy_add (a b : effectiveNumericalCurveClasses F.over.hom) :
        energyOnEffectiveNumericalClasses F.over.hom 𝒜 (a + b) =
          energyOnEffectiveNumericalClasses F.over.hom 𝒜 a +
            energyOnEffectiveNumericalClasses F.over.hom 𝒜 b := map_add _ _ _
    have hmemPairLow (p : effectiveNumericalCurveClasses F.over.hom ×
          effectiveNumericalCurveClasses F.over.hom) :
        p ∈ PairLow ↔ (r.val.coeff p.1 ≠ 0 ∧ energyOnEffectiveNumericalClasses F.over.hom 𝒜 p.1 < (n + 1 : ℝ)) ∧
          (s.val.coeff p.2 ≠ 0 ∧ energyOnEffectiveNumericalClasses F.over.hom 𝒜 p.2 < (n + 1 : ℝ)) ∧
          novikovDegree F (p.1 + p.2) = w ∧
          energyOnEffectiveNumericalClasses F.over.hom 𝒜 (p.1 + p.2) < (n + 1 : ℝ) := by
      simp only [hPairLowDef, hPairDegDef, Finset.mem_filter, Finset.mem_product,
        hDdef, hEdef, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      tauto
    have hfiber (t : effectiveNumericalCurveClasses F.over.hom)
        (htdeg : novikovDegree F t = w)
        (htenergy : energyOnEffectiveNumericalClasses F.over.hom 𝒜 t < (n + 1 : ℝ)) :
        PairLow.filter (fun p => p.1 + p.2 = t) =
          (TauCeti.NovikovSeries.finite_setOf_add_eq r.val s.val t).toFinset := by
      ext p
      rw [Finset.mem_filter, hmemPairLow p, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨h1, h2, -, -⟩, hsum⟩
        exact ⟨hsum, h1.1, h2.1⟩
      · rintro ⟨hsum, h1, h2⟩
        have he1 : energyOnEffectiveNumericalClasses F.over.hom 𝒜 p.1 < (n + 1 : ℝ) := by
          rw [← hsum, henergy_add] at htenergy
          have := henergy_nonneg p.2
          linarith
        have he2 : energyOnEffectiveNumericalClasses F.over.hom 𝒜 p.2 < (n + 1 : ℝ) := by
          rw [← hsum, henergy_add] at htenergy
          have := henergy_nonneg p.1
          linarith
        refine ⟨⟨⟨h1, he1⟩, ⟨h2, he2⟩, ?_, ?_⟩, hsum⟩
        · rw [hsum]; exact htdeg
        · rw [hsum]; exact htenergy
    have htTlow (t : effectiveNumericalCurveClasses F.over.hom) (ht : t ∈ Tlow) :
        novikovDegree F t = w ∧
          energyOnEffectiveNumericalClasses F.over.hom 𝒜 t < (n + 1 : ℝ) := by
      rw [hTlowDef, Finset.mem_image] at ht
      obtain ⟨p, hp, rfl⟩ := ht
      rw [hmemPairLow p] at hp
      exact ⟨hp.2.2.1, hp.2.2.2⟩
    have hstep1 : (∑ p ∈ PairLow, (r.val.coeff p.1 * s.val.coeff p.2) •
          polyMonomial _ degx 0 (p.1 + p.2)) =
        ∑ t ∈ Tlow, ((r * s).val.coeff t) • polyMonomial _ degx 0 t := by
      calc (∑ p ∈ PairLow, (r.val.coeff p.1 * s.val.coeff p.2) •
              polyMonomial _ degx 0 (p.1 + p.2))
          = ∑ t ∈ Tlow, ∑ p ∈ PairLow.filter (fun p => p.1 + p.2 = t),
              (r.val.coeff p.1 * s.val.coeff p.2) • polyMonomial _ degx 0 (p.1 + p.2) := by
            refine Eq.symm ?_
            refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
            rw [hTlowDef, Finset.mem_image]
            exact ⟨p, hp, rfl⟩
        _ = ∑ t ∈ Tlow, ((r * s).val.coeff t) • polyMonomial _ degx 0 t := by
            refine Finset.sum_congr rfl ?_
            intro t ht
            obtain ⟨htdeg, htenergy⟩ := htTlow t ht
            rw [hfiber t htdeg htenergy]
            have hcoeff : (r * s).val.coeff t =
                ∑ p ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq r.val s.val t).toFinset,
                  r.val.coeff p.1 * s.val.coeff p.2 := by
              rw [Subalgebra.coe_mul]
              exact TauCeti.NovikovSeries.coeff_mul r.val s.val t
            rw [hcoeff, Finset.sum_smul]
            refine Finset.sum_congr rfl ?_
            intro p hp
            rw [Set.Finite.mem_toFinset] at hp
            rw [hp.1]
    have hSrsTlow : Srs ⊆ Tlow := by
      intro t ht
      rw [hSrsDef, Finset.mem_filter, Set.Finite.mem_toFinset] at ht
      obtain ⟨⟨hcoeff_ne, htenergy⟩, htdeg⟩ := ht
      have hcoeff : (r * s).val.coeff t =
          ∑ p ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq r.val s.val t).toFinset,
            r.val.coeff p.1 * s.val.coeff p.2 := by
        rw [Subalgebra.coe_mul]
        exact TauCeti.NovikovSeries.coeff_mul r.val s.val t
      have hex : ∃ p ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq r.val s.val t).toFinset,
          r.val.coeff p.1 * s.val.coeff p.2 ≠ 0 := by
        by_contra hcon
        apply hcoeff_ne
        rw [hcoeff]
        refine Finset.sum_eq_zero ?_
        intro p hp
        by_contra hne
        exact hcon ⟨p, hp, hne⟩
      obtain ⟨p, hp, hprod_ne⟩ := hex
      rw [Set.Finite.mem_toFinset] at hp
      obtain ⟨hpsum, hp1, hp2⟩ := hp
      rw [hTlowDef, Finset.mem_image]
      refine ⟨p, ?_, hpsum⟩
      rw [hmemPairLow p]
      have he1 : energyOnEffectiveNumericalClasses F.over.hom 𝒜 p.1 < (n + 1 : ℝ) := by
        rw [← hpsum, henergy_add] at htenergy
        have := henergy_nonneg p.2
        linarith
      have he2 : energyOnEffectiveNumericalClasses F.over.hom 𝒜 p.2 < (n + 1 : ℝ) := by
        rw [← hpsum, henergy_add] at htenergy
        have := henergy_nonneg p.1
        linarith
      refine ⟨⟨hp1, he1⟩, ⟨hp2, he2⟩, ?_, ?_⟩
      · rw [hpsum]; exact htdeg
      · rw [hpsum]; exact htenergy
    have hzero_terms : ∀ t ∈ Tlow, t ∉ Srs →
        ((r * s).val.coeff t) • polyMonomial _ degx 0 t = 0 := by
      intro t ht htS
      obtain ⟨htdeg, htenergy⟩ := htTlow t ht
      have hcoeff0 : (r * s).val.coeff t = 0 := by
        by_contra hne
        apply htS
        rw [hSrsDef, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨⟨hne, htenergy⟩, htdeg⟩
      rw [hcoeff0, zero_smul]
    calc (∑ p ∈ PairLow, (r.val.coeff p.1 * s.val.coeff p.2) •
            polyMonomial _ degx 0 (p.1 + p.2))
        = ∑ t ∈ Tlow, ((r * s).val.coeff t) • polyMonomial _ degx 0 t := hstep1
      _ = ∑ t ∈ Srs, ((r * s).val.coeff t) • polyMonomial _ degx 0 t :=
          (Finset.sum_subset hSrsTlow hzero_terms).symm
      _ = (qrrNovikovTruncPoly F 𝒜 h𝒜 degx (r * s) w n).1 := by
          rw [hval (r * s) w n]
  -- The difference between the truncation of the product and the full pair sum lies in the filtration.
  have hcong (w : ℤ) (n : ℕ) :
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx (r * s) w n).1 -
        (∑ p ∈ (((r.val.finite_lt (n + 1 : ℝ)).toFinset ×ˢ
              (s.val.finite_lt (n + 1 : ℝ)).toFinset).filter
            (fun p => novikovDegree F (p.1 + p.2) = w)),
          (r.val.coeff p.1 * s.val.coeff p.2) • polyMonomial _ degx 0 (p.1 + p.2)) ∈
        filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n := by
    set D := (r.val.finite_lt (n + 1 : ℝ)).toFinset with hDdef
    set E := (s.val.finite_lt (n + 1 : ℝ)).toFinset with hEdef
    set PairDeg := (D ×ˢ E).filter (fun p => novikovDegree F (p.1 + p.2) = w) with hPairDegDef
    set PairLow := PairDeg.filter (fun p =>
      energyOnEffectiveNumericalClasses F.over.hom 𝒜 (p.1 + p.2) < (n + 1 : ℝ)) with hPairLowDef
    have hsub : PairLow ⊆ PairDeg := Finset.filter_subset _ _
    have hsumdeg := Finset.sum_sdiff (s₁ := PairLow) (s₂ := PairDeg) hsub
      (f := fun p => (r.val.coeff p.1 * s.val.coeff p.2) • polyMonomial _ degx 0 (p.1 + p.2))
    have houtside : (∑ p ∈ PairDeg \ PairLow, (r.val.coeff p.1 * s.val.coeff p.2) •
          polyMonomial _ degx 0 (p.1 + p.2)) ∈
        filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n := by
      refine Submodule.sum_mem _ ?_
      intro p hp
      rw [Finset.mem_sdiff] at hp
      obtain ⟨hpDeg, hpLow⟩ := hp
      have hnotlow : ¬ energyOnEffectiveNumericalClasses F.over.hom 𝒜 (p.1 + p.2) < (n + 1 : ℝ) := by
        intro hlt
        apply hpLow
        rw [hPairLowDef, Finset.mem_filter]
        exact ⟨hpDeg, hlt⟩
      have hle : ((n + 1 : ℕ) : ℝ) ≤
          energyOnEffectiveNumericalClasses F.over.hom 𝒜 (p.1 + p.2) := by
        rw [Nat.cast_succ]
        exact not_lt.mp hnotlow
      rw [Algebra.smul_def]
      refine Ideal.mul_mem_left _ _ ?_
      exact TwoSidedIdeal.subset_span (Or.inr (Or.inl ⟨p.1 + p.2, hle, rfl⟩))
    have hdiff : (qrrNovikovTruncPoly F 𝒜 h𝒜 degx (r * s) w n).1 -
          (∑ p ∈ PairDeg, (r.val.coeff p.1 * s.val.coeff p.2) •
            polyMonomial _ degx 0 (p.1 + p.2)) =
        -(∑ p ∈ PairDeg \ PairLow, (r.val.coeff p.1 * s.val.coeff p.2) •
            polyMonomial _ degx 0 (p.1 + p.2)) := by
      rw [← hlow w n, ← hsumdeg]
      abel
    rw [hdiff]
    exact neg_mem houtside
  -- Equality of the level-`n` quotient representatives at degree `w`.
  have hlevel (w : ℤ) (n : ℕ) :
      TauCeti.ModuleTower.limπ (F := q.quotientTower w) n
          (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx (r * s) w) =
        ∑ p ∈ ((hfin r).toFinset ×ˢ (hfin s).toFinset).filter (fun p => p.1 + p.2 = w),
          (if h : p.1 + p.2 = w then
            TauCeti.ModuleTower.quotientsπ
              (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
                ((polyGrading (novikovDegree F) degx).piece w).subtype)
              (q.kernel_antitone w) n
              ⟨(qrrNovikovTruncPoly F 𝒜 h𝒜 degx r p.1 n).1 *
                  (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s p.2 n).1,
                by rw [← h]; exact poly_mul_mem (novikovDegree F) degx p.1 p.2 _ _⟩
          else 0) := by
    rw [hcoord (r * s) w n]
    apply (TauCeti.ModuleTower.quotientsObjEquiv _ (q.kernel_antitone w) n).injective
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, map_sum]
    calc Submodule.Quotient.mk (qrrNovikovTruncPoly F 𝒜 h𝒜 degx (r * s) w n)
        = Submodule.Quotient.mk (∑ p ∈ ((hfin r).toFinset ×ˢ (hfin s).toFinset).filter
              (fun p => p.1 + p.2 = w),
            (if h : p.1 + p.2 = w then
              (⟨(qrrNovikovTruncPoly F 𝒜 h𝒜 degx r p.1 n).1 *
                  (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s p.2 n).1,
                by rw [← h]; exact poly_mul_mem (novikovDegree F) degx p.1 p.2 _ _⟩ :
                (polyGrading (novikovDegree F) degx).piece w)
            else 0)) := by
          rw [Submodule.Quotient.eq]
          refine (q.kernel_iff w n _).mpr ?_
          simp only [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum]
          have hvalsum : (∑ p ∈ ((hfin r).toFinset ×ˢ (hfin s).toFinset).filter
                (fun p => p.1 + p.2 = w),
              ↑(if h : p.1 + p.2 = w then
                (⟨(qrrNovikovTruncPoly F 𝒜 h𝒜 degx r p.1 n).1 *
                    (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s p.2 n).1,
                  by rw [← h]; exact poly_mul_mem (novikovDegree F) degx p.1 p.2 _ _⟩ :
                  (polyGrading (novikovDegree F) degx).piece w)
              else 0)) =
              ∑ p ∈ ((hfin r).toFinset ×ˢ (hfin s).toFinset).filter (fun p => p.1 + p.2 = w),
                (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r p.1 n).1 *
                  (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s p.2 n).1 := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            rw [Finset.mem_filter] at hp
            rw [dif_pos hp.2]
          rw [hvalsum, hexpand w n]
          exact hcong w n
      _ = ∑ p ∈ ((hfin r).toFinset ×ˢ (hfin s).toFinset).filter (fun p => p.1 + p.2 = w),
            Submodule.Quotient.mk (if h : p.1 + p.2 = w then
              (⟨(qrrNovikovTruncPoly F 𝒜 h𝒜 degx r p.1 n).1 *
                  (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s p.2 n).1,
                by rw [← h]; exact poly_mul_mem (novikovDegree F) degx p.1 p.2 _ _⟩ :
                (polyGrading (novikovDegree F) degx).piece w)
            else 0) :=
          map_sum (Submodule.mkQ _) _ _
      _ = ∑ p ∈ ((hfin r).toFinset ×ˢ (hfin s).toFinset).filter (fun p => p.1 + p.2 = w),
            TauCeti.ModuleTower.quotientsObjEquiv _ (q.kernel_antitone w) n
              (if h : p.1 + p.2 = w then
                TauCeti.ModuleTower.quotientsπ
                  (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
                    ((polyGrading (novikovDegree F) degx).piece w).subtype)
                  (q.kernel_antitone w) n
                  ⟨(qrrNovikovTruncPoly F 𝒜 h𝒜 degx r p.1 n).1 *
                      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx s p.2 n).1,
                    by rw [← h]; exact poly_mul_mem (novikovDegree F) degx p.1 p.2 _ _⟩
              else 0) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [dif_pos hp.2, dif_pos hp.2, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  -- Equality of the degree-`w` pieces of the product.
  have hpiece (w : ℤ) :
      qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx (r * s) w =
        ∑ p ∈ ((hfin r).toFinset ×ˢ (hfin s).toFinset).filter (fun p => p.1 + p.2 = w),
          (if h : p.1 + p.2 = w then
            cast (congrArg (fun d => ↥((q.quotientTower d).lim)) h)
              (q.coordinatewiseProduct p.1 p.2 (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r p.1)
                (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s p.2))
          else 0) := by
    apply TauCeti.ModuleTower.lim_ext
    intro n
    rw [hlevel w n, map_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [dif_pos hp.2, dif_pos hp.2]
    exact (hprodW p.1 p.2 w hp.2 n).symm
  -- Assembly over the finitely many degrees.
  set A := (hfin r).toFinset with hAdef
  set B := (hfin s).toFinset with hBdef
  set W := (A ×ˢ B).image (fun p => p.1 + p.2) with hWdef
  have hW_rs : (hfin (r * s)).toFinset ⊆ W := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_image] at hw
    obtain ⟨t, ht_supp, rfl⟩ := hw
    have hcoeff_ne : (r * s).val.coeff t ≠ 0 := by
      rwa [TauCeti.NovikovSeries.mem_support] at ht_supp
    have hcoeff : (r * s).val.coeff t =
        ∑ p ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq r.val s.val t).toFinset,
          r.val.coeff p.1 * s.val.coeff p.2 := by
      rw [Subalgebra.coe_mul]
      exact TauCeti.NovikovSeries.coeff_mul r.val s.val t
    have hex : ∃ p ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq r.val s.val t).toFinset,
        r.val.coeff p.1 * s.val.coeff p.2 ≠ 0 := by
      by_contra hcon
      apply hcoeff_ne
      rw [hcoeff]
      refine Finset.sum_eq_zero ?_
      intro p hp
      by_contra hne
      exact hcon ⟨p, hp, hne⟩
    obtain ⟨p, hp, hprod_ne⟩ := hex
    rw [Set.Finite.mem_toFinset] at hp
    obtain ⟨hpsum, hp1, hp2⟩ := hp
    have hdmem : novikovDegree F p.1 ∈ A := by
      rw [hAdef, Set.Finite.mem_toFinset, Set.mem_image]
      exact ⟨p.1, TauCeti.NovikovSeries.mem_support.mpr hp1, rfl⟩
    have hemem : novikovDegree F p.2 ∈ B := by
      rw [hBdef, Set.Finite.mem_toFinset, Set.mem_image]
      exact ⟨p.2, TauCeti.NovikovSeries.mem_support.mpr hp2, rfl⟩
    rw [hWdef, Finset.mem_image]
    refine ⟨(novikovDegree F p.1, novikovDegree F p.2),
      Finset.mem_product.mpr ⟨hdmem, hemem⟩, ?_⟩
    rw [← map_add, hpsum]
  have hLHS : qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx (r * s) =
      ∑ w ∈ W, degreewiseCompletionOf q w
        (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx (r * s) w) := by
    rw [hsum (r * s)]
    exact Finset.sum_subset hW_rs (fun w _ hwnot => hzero (r * s) w hwnot)
  have hRHS : qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r *
        qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx s =
      ∑ w ∈ W, degreewiseCompletionOf q w
        (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx (r * s) w) := by
    have hmapsW : ∀ p ∈ A ×ˢ B, p.1 + p.2 ∈ W := by
      intro p hp
      rw [hWdef, Finset.mem_image]
      exact ⟨p, hp, rfl⟩
    calc qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r *
            qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx s
        = (∑ u ∈ A, degreewiseCompletionOf q u (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r u)) *
            (∑ v ∈ B, degreewiseCompletionOf q v (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s v)) := by
          rw [hsum r, hsum s]
      _ = ∑ p ∈ A ×ˢ B, degreewiseCompletionOf q (p.1 + p.2)
            (q.coordinatewiseProduct p.1 p.2 (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r p.1)
              (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s p.2)) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl ?_
          intro p _
          exact degreewiseCompletionOf_mul q p.1 p.2 _ _
      _ = ∑ w ∈ W, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 + p.2 = w),
            degreewiseCompletionOf q (p.1 + p.2)
              (q.coordinatewiseProduct p.1 p.2 (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r p.1)
                (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s p.2)) :=
          (Finset.sum_fiberwise_of_maps_to hmapsW _).symm
      _ = ∑ w ∈ W, degreewiseCompletionOf q w
            (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx (r * s) w) := by
          refine Finset.sum_congr rfl ?_
          intro w _
          calc (∑ p ∈ (A ×ˢ B).filter (fun p => p.1 + p.2 = w),
                degreewiseCompletionOf q (p.1 + p.2)
                  (q.coordinatewiseProduct p.1 p.2 (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r p.1)
                    (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s p.2)))
              = ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 + p.2 = w),
                  degreewiseCompletionOf q w
                    (if h : p.1 + p.2 = w then
                      cast (congrArg (fun d => ↥((q.quotientTower d).lim)) h)
                        (q.coordinatewiseProduct p.1 p.2 (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r p.1)
                          (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s p.2))
                    else 0) := by
                refine Finset.sum_congr rfl ?_
                intro p hp
                rw [Finset.mem_filter] at hp
                rw [dif_pos hp.2]
                exact hofcast p.1 p.2 w hp.2 _
            _ = degreewiseCompletionOf q w
                  (∑ p ∈ (A ×ˢ B).filter (fun p => p.1 + p.2 = w),
                    (if h : p.1 + p.2 = w then
                      cast (congrArg (fun d => ↥((q.quotientTower d).lim)) h)
                        (q.coordinatewiseProduct p.1 p.2 (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r p.1)
                          (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s p.2))
                    else 0)) :=
                (map_sum (degreewiseCompletionOf q w) _ _).symm
            _ = degreewiseCompletionOf q w
                  (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx (r * s) w) := by
                congr 1
                exact (hpiece w).symm
  rw [hLHS, hRHS]

theorem qrrNovikovExtensionFun_map_zero :
    qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx 0 = 0 := by
  have hempty : ∀ hfin : (novikovDegree F ''
      (0 : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)).val.support).Finite,
      hfin.toFinset = ∅ := by
    intro hfin
    ext w
    simp only [Finset.notMem_empty, iff_false, Set.Finite.mem_toFinset]
    rintro ⟨d, hd, -⟩
    have hval : (0 : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)).val = 0 := by
      simp
    rw [hval, TauCeti.NovikovSeries.support_zero] at hd
    exact hd
  unfold qrrNovikovExtensionFun
  dsimp only
  rw [hempty]
  exact Finset.sum_empty

theorem qrrNovikovExtensionFun_map_add
    (r s : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) :
    qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx (r + s) =
      qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r + qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx s := by
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  let RingEl := ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)
  have hfin (t : RingEl) : (novikovDegree F '' t.val.support).Finite := by
    rw [novikovDegree_eq_ordinaryNovikovDegree F]
    exact t.2
  have hval (t : RingEl) (w : ℤ) (n : ℕ) :
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n).1 =
        ∑ d ∈ (t.val.finite_lt (n + 1 : ℝ)).toFinset.filter (fun d => novikovDegree F d = w),
          t.val.coeff d • polyMonomial _ degx 0 d := rfl
  have hcoord (t : RingEl) (w : ℤ) (n : ℕ) :
      TauCeti.ModuleTower.limπ (F := q.quotientTower w) n
          (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w) =
        TauCeti.ModuleTower.quotientsπ
          (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece w).subtype)
          (q.kernel_antitone w) n
          (qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n) := by
    rw [TauCeti.ModuleTower.limπ_apply]
    unfold qrrNovikovExtensionPiece
    rfl
  have htrunc (w : ℤ) (n : ℕ) :
      qrrNovikovTruncPoly F 𝒜 h𝒜 degx (r + s) w n =
        qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n +
          qrrNovikovTruncPoly F 𝒜 h𝒜 degx s w n := by
    haveI : DecidableEq (effectiveNumericalCurveClasses F.over.hom) :=
      fun a b => Classical.propDecidable (a = b)
    apply Subtype.ext
    rw [Submodule.coe_add, hval (r + s) w n, hval r w n, hval s w n]
    set tR := (r.val.finite_lt (n + 1 : ℝ)).toFinset.filter (fun d => novikovDegree F d = w)
    set tS := (s.val.finite_lt (n + 1 : ℝ)).toFinset.filter (fun d => novikovDegree F d = w)
    set tRS := ((r + s).val.finite_lt (n + 1 : ℝ)).toFinset.filter
      (fun d => novikovDegree F d = w)
    set u := tR ∪ tS with hu
    have htRu : tR ⊆ u := Finset.subset_union_left
    have htSu : tS ⊆ u := Finset.subset_union_right
    have hcoeff0 (d : effectiveNumericalCurveClasses F.over.hom) (hd : d ∈ u) (hnot : d ∉ tR) :
        r.val.coeff d = 0 := by
      by_contra hne
      apply hnot
      have hdS : d ∈ tS := by
        rw [hu, Finset.mem_union] at hd
        rcases hd with hdR | hdS
        · exact absurd hdR hnot
        · exact hdS
      simp only [tS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred] at hdS
      simp only [tR, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred]
      exact ⟨⟨hne, hdS.1.2⟩, hdS.2⟩
    have hcoeff0s (d : effectiveNumericalCurveClasses F.over.hom) (hd : d ∈ u) (hnot : d ∉ tS) :
        s.val.coeff d = 0 := by
      by_contra hne
      apply hnot
      have hdR : d ∈ tR := by
        rw [hu, Finset.mem_union] at hd
        rcases hd with hdR | hdS
        · exact hdR
        · exact absurd hdS hnot
      simp only [tR, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred] at hdR
      simp only [tS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred]
      exact ⟨⟨hne, hdR.1.2⟩, hdR.2⟩
    have hsub : tRS ⊆ u := by
      intro d hd
      rw [hu, Finset.mem_union]
      simp only [tRS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred] at hd
      rw [Subalgebra.coe_add, TauCeti.NovikovSeries.coeff_add] at hd
      have hne : r.val.coeff d ≠ 0 ∨ s.val.coeff d ≠ 0 := by
        by_contra h
        push_neg at h
        apply hd.1.1
        rw [h.1, h.2, add_zero]
      rcases hne with hr | hs
      · left
        simp only [tR, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred]
        exact ⟨⟨hr, hd.1.2⟩, hd.2⟩
      · right
        simp only [tS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred]
        exact ⟨⟨hs, hd.1.2⟩, hd.2⟩
    have hcoeffRS (d : effectiveNumericalCurveClasses F.over.hom) (hd : d ∈ u) (hnot : d ∉ tRS) :
        (r + s).val.coeff d = 0 := by
      by_contra hne
      apply hnot
      rw [hu, Finset.mem_union] at hd
      rcases hd with hdR | hdS
      · simp only [tR, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred] at hdR
        simp only [tRS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred]
        exact ⟨⟨hne, hdR.1.2⟩, hdR.2⟩
      · simp only [tS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred] at hdS
        simp only [tRS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred]
        exact ⟨⟨hne, hdS.1.2⟩, hdS.2⟩
    rw [Finset.sum_subset hsub (fun d hd hnot => by rw [hcoeffRS d hd hnot, zero_smul]),
      Finset.sum_subset htRu (fun d hd hnot => by rw [hcoeff0 d hd hnot, zero_smul]),
      Finset.sum_subset htSu (fun d hd hnot => by rw [hcoeff0s d hd hnot, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [Subalgebra.coe_add, TauCeti.NovikovSeries.coeff_add]
    exact add_smul _ _ _
  have hpiece (w : ℤ) :
      qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx (r + s) w =
        qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r w +
          qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx s w := by
    apply TauCeti.ModuleTower.lim_ext
    intro n
    rw [LinearMap.map_add, hcoord (r + s) w n, hcoord r w n, hcoord s w n, htrunc w n,
      LinearMap.map_add]; rfl
  have hzero (t : RingEl) (w : ℤ) (hw : w ∉ (hfin t).toFinset) :
      degreewiseCompletionOf q w (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w) = 0 := by
    have hpiece0 : qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w = 0 := by
      apply TauCeti.ModuleTower.lim_ext
      intro n
      rw [LinearMap.map_zero, hcoord t w n]
      have htr : qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_zero, hval t w n]
        refine Finset.sum_eq_zero ?_
        intro d hd
        exfalso
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred] at hd
        apply hw
        rw [Set.Finite.mem_toFinset, Set.mem_image]
        refine ⟨d, ?_, hd.2⟩
        rw [TauCeti.NovikovSeries.mem_support]
        exact hd.1.1
      rw [htr, LinearMap.map_zero]; rfl
    rw [hpiece0, LinearMap.map_zero]
  have hsum (t : RingEl) :
      qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx t =
        ∑ w ∈ (hfin t).toFinset,
          degreewiseCompletionOf q w (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w) := by
    unfold qrrNovikovExtensionFun
    dsimp only
  let idx (t : RingEl) := (hfin t).toFinset
  let U := idx r ∪ idx s
  have hUr : idx r ⊆ U := by
    dsimp only [U]
    exact Finset.subset_union_left
  have hUs : idx s ⊆ U := by
    dsimp only [U]
    exact Finset.subset_union_right
  have hUrs : idx (r + s) ⊆ U := by
    intro w hw
    dsimp only [U, idx] at hw ⊢
    rw [Set.Finite.mem_toFinset, Set.mem_image] at hw
    rcases hw with ⟨d, hd, rfl⟩
    have hdunion : d ∈ r.val.support ∪ s.val.support :=
      TauCeti.NovikovSeries.support_add_subset r.val s.val (by
        rw [← Subalgebra.coe_add]
        exact hd)
    rw [Set.mem_union] at hdunion
    rw [Finset.mem_union]
    rcases hdunion with hdR | hdS
    · left
      rw [Set.Finite.mem_toFinset, Set.mem_image]
      exact ⟨d, hdR, rfl⟩
    · right
      rw [Set.Finite.mem_toFinset, Set.mem_image]
      exact ⟨d, hdS, rfl⟩
  rw [hsum (r + s), hsum r, hsum s,
    Finset.sum_subset hUrs (fun w _ hnot => hzero (r + s) w hnot),
    Finset.sum_subset hUr (fun w _ hnot => hzero r w hnot),
    Finset.sum_subset hUs (fun w _ hnot => hzero s w hnot),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [hpiece w]
  exact LinearMap.map_add (degreewiseCompletionOf q w) _ _

theorem qrrNovikovExtensionFun_commutes (c : ℂ) :
    qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx (algebraMap ℂ _ c) = algebraMap ℂ _ c := by
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero]
    exact qrrNovikovExtensionFun_map_zero F 𝒜 h𝒜 pos degx
  classical
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  set r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜) :=
    algebraMap ℂ _ c with hrdef
  have hrval : r.val = TauCeti.NovikovSeries.single 0 c := by
    rw [hrdef, Subalgebra.coe_algebraMap, TauCeti.NovikovSeries.algebraMap_self_apply]
  have hcoeff (d : effectiveNumericalCurveClasses F.over.hom) :
      r.val.coeff d = if d = 0 then c else 0 := by
    rw [hrval]
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl]
      exact TauCeti.NovikovSeries.coeff_single_same 0 c
    · rw [if_neg hd]
      exact TauCeti.NovikovSeries.coeff_single_of_ne hd c
  have hfinr : (novikovDegree F '' r.val.support).Finite := by
    rw [novikovDegree_eq_ordinaryNovikovDegree F]
    exact r.2
  have hval (w : ℤ) (n : ℕ) :
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n).1 =
        ∑ d ∈ (r.val.finite_lt (n + 1 : ℝ)).toFinset.filter (fun d => novikovDegree F d = w),
          r.val.coeff d • polyMonomial _ degx 0 d := rfl
  have hcoord (w : ℤ) (n : ℕ) :
      TauCeti.ModuleTower.limπ (F := q.quotientTower w) n
          (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r w) =
        TauCeti.ModuleTower.quotientsπ
          (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece w).subtype)
          (q.kernel_antitone w) n
          (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n) := by
    rw [TauCeti.ModuleTower.limπ_apply]
    unfold qrrNovikovExtensionPiece
    rfl
  have hmono : polyMonomial (effectiveNumericalCurveClasses F.over.hom) degx 0 0 = 1 := by
    show AddMonoidAlgebra.single (0 : ℕ × effectiveNumericalCurveClasses F.over.hom) (1 : ℂ) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ degx) = 1
    rw [← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
  let g0 : (polyGrading (novikovDegree F) degx).piece 0 :=
    ⟨algebraMap ℂ _ c, poly_algebraMap_mem (novikovDegree F) degx c⟩
  have htrunc0 (n : ℕ) : qrrNovikovTruncPoly F 𝒜 h𝒜 degx r 0 n = g0 := by
    apply Subtype.ext
    rw [hval 0 n]
    refine (Finset.sum_eq_single (0 : effectiveNumericalCurveClasses F.over.hom) ?_ ?_).trans ?_
    · intro d _ hd0
      rw [hcoeff d, if_neg hd0, zero_smul]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hcoeff 0, if_pos rfl]
        exact hc
      · have henergy : energyOnEffectiveNumericalClasses F.over.hom 𝒜 0 = 0 := map_zero _
        rw [henergy]
        exact_mod_cast Nat.succ_pos n
      · exact map_zero _
    · show r.val.coeff 0 •
          polyMonomial (effectiveNumericalCurveClasses F.over.hom) degx 0 0 =
        algebraMap ℂ _ c
      rw [hcoeff 0, if_pos rfl, hmono, Algebra.algebraMap_eq_smul_one]
  have htrunc_ne (w : ℤ) (hw : w ≠ 0) (n : ℕ) :
      qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, hval w n]
    refine Finset.sum_eq_zero ?_
    intro d hd
    rw [Finset.mem_filter] at hd
    by_cases hd0 : d = 0
    · subst hd0
      exfalso
      apply hw
      have hd2 := hd.2
      rw [map_zero] at hd2
      exact hd2.symm
    · rw [hcoeff d, if_neg hd0, zero_smul]
  have hpiece0 : qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r 0 =
      TauCeti.ModuleTower.toLimQuotients
        (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
          ((polyGrading (novikovDegree F) degx).piece 0).subtype)
        (q.kernel_antitone 0) g0 := by
    apply Subtype.ext
    funext n
    rw [← TauCeti.ModuleTower.limπ_apply, hcoord 0 n, htrunc0 n,
      TauCeti.ModuleTower.coe_toLimQuotients_apply]
  have hpiece_ne (w : ℤ) (hw : w ≠ 0) :
      qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r w = 0 := by
    apply TauCeti.ModuleTower.lim_ext
    intro n
    rw [LinearMap.map_zero, hcoord w n, htrunc_ne w hw n, LinearMap.map_zero]
    rfl
  have hmain : degreewiseCompletionOf q 0
        (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r 0) = algebraMap ℂ _ c := by
    rw [hpiece0]
    have hof : degreewiseCompletionOf q 0
          (TauCeti.ModuleTower.toLimQuotients
            (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
              ((polyGrading (novikovDegree F) degx).piece 0).subtype)
            (q.kernel_antitone 0) g0) =
        DirectSum.of (fun i => ↥((q.quotientTower i).lim)) 0
          (TauCeti.ModuleTower.toLimQuotients
            (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
              ((polyGrading (novikovDegree F) degx).piece 0).subtype)
            (q.kernel_antitone 0) g0) :=
      DirectSum.lof_eq_of ℂ ℤ _ 0 _
    rw [hof, ← degreewiseCompletionCanonicalMap_of_mem q 0 g0]
    show degreewiseCompletionCanonicalMap q (algebraMap ℂ _ c) = algebraMap ℂ _ c
    exact (degreewiseCompletionCanonicalMap q).commutes c
  have hsum : qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r =
      ∑ w ∈ hfinr.toFinset,
        degreewiseCompletionOf q w (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r w) := by
    unfold qrrNovikovExtensionFun
    dsimp only
  rw [hsum]
  refine (Finset.sum_eq_single 0 ?_ ?_).trans hmain
  · intro w _ hw
    rw [hpiece_ne w hw, LinearMap.map_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Set.Finite.mem_toFinset, Set.mem_image]
    refine ⟨0, ?_, map_zero _⟩
    rw [TauCeti.NovikovSeries.mem_support, hcoeff 0, if_pos rfl]
    exact hc

theorem qrrNovikovExtensionFun_map_one :
    qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx 1 = 1 := by
  have h := qrrNovikovExtensionFun_commutes F 𝒜 h𝒜 pos degx 1
  simp only [map_one] at h
  exact h

/-- The canonical `ℂ`-algebra homomorphism from the graded Novikov ring of `F` to `A_F`. -/
def qrrNovikovExtensionAlgHom :
    ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜) →ₐ[ℂ]
      variableRing F 𝒜 pos degx where
  toFun := qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx
  map_one' := qrrNovikovExtensionFun_map_one F 𝒜 h𝒜 pos degx
  map_mul' := qrrNovikovExtensionFun_map_mul F 𝒜 h𝒜 pos degx
  map_zero' := qrrNovikovExtensionFun_map_zero F 𝒜 h𝒜 pos degx
  map_add' := qrrNovikovExtensionFun_map_add F 𝒜 h𝒜 pos degx
  commutes' := qrrNovikovExtensionFun_commutes F 𝒜 h𝒜 pos degx

/-- The canonical `ℂ`-algebra extension `qrrNovikovExtensionAlgHom` is continuous from the
graded Novikov ring of `F` in the period (energy-filtration) topology of
`TauCeti.NovikovSeries`, restricted to the ring, to `A_F` in the stage-filtration topology
of `qrrRingUniformSpace`. -/
theorem qrrNovikovExtension_continuous :
    @Continuous _ _
      (@instTopologicalSpaceSubtype _
        (fun x => x ∈ novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)
        (TauCeti.NovikovSeries.instTopologicalSpace :
          TopologicalSpace (TauCeti.NovikovSeries ℂ
            (effectiveNumericalCurveClasses F.over.hom)
            (energyOnEffectiveNumericalClasses F.over.hom 𝒜))))
      (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace
      (qrrNovikovExtensionAlgHom F 𝒜 h𝒜 pos degx) := by
  classical
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  let RingEl := ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)
  have htop : (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace =
      ⨅ n : ℕ, TopologicalSpace.induced
        (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥ := by
    unfold qrrRingUniformSpace
    show coefficientRingTopology (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos = _
    simp only [coefficientRingTopology, degreewiseCompletionTopology]
    rfl
  have hfin (t : RingEl) : (novikovDegree F '' t.val.support).Finite := by
    rw [novikovDegree_eq_ordinaryNovikovDegree F]
    exact t.2
  have hval (t : RingEl) (w : ℤ) (n : ℕ) :
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n).1 =
        ∑ d ∈ (t.val.finite_lt (n + 1 : ℝ)).toFinset.filter (fun d => novikovDegree F d = w),
          t.val.coeff d • polyMonomial _ degx 0 d := rfl
  have hcoord (t : RingEl) (w : ℤ) (n : ℕ) :
      TauCeti.ModuleTower.limπ (F := q.quotientTower w) n
          (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w) =
        TauCeti.ModuleTower.quotientsπ
          (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece w).subtype)
          (q.kernel_antitone w) n
          (qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n) := by
    rw [TauCeti.ModuleTower.limπ_apply]
    unfold qrrNovikovExtensionPiece
    rfl
  have hpiece0 (t : RingEl) (w : ℤ) (hw : w ∉ (hfin t).toFinset) :
      qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w = 0 := by
    apply TauCeti.ModuleTower.lim_ext
    intro n
    rw [LinearMap.map_zero, hcoord t w n]
    have htr : qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_zero, hval t w n]
      refine Finset.sum_eq_zero ?_
      intro d hd
      exfalso
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred] at hd
      apply hw
      rw [Set.Finite.mem_toFinset, Set.mem_image]
      refine ⟨d, ?_, hd.2⟩
      rw [TauCeti.NovikovSeries.mem_support]
      exact hd.1.1
    rw [htr, LinearMap.map_zero]; rfl
  have hcomp (t : RingEl) (w : ℤ) :
      degreewiseCompletionComponent q (qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx t) w =
        qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w := by
    have hsumt : qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx t =
        ∑ u ∈ (hfin t).toFinset,
          degreewiseCompletionOf q u (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t u) := by
      unfold qrrNovikovExtensionFun
      dsimp only
    have hzero_term : ∀ u : ℤ, u ≠ w →
        DirectSum.component ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) w
          (degreewiseCompletionOf q u (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t u)) = 0 := by
      intro u huw
      show (DirectSum.component ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) w ∘ₗ
        DirectSum.lof ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) u)
        (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t u) = 0
      rw [DirectSum.component_comp_lof, dif_neg huw]
      rfl
    have hmain_term :
        DirectSum.component ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) w
          (degreewiseCompletionOf q w (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w)) =
        qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w := by
      show (DirectSum.component ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) w ∘ₗ
        DirectSum.lof ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) w)
        (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w) =
        qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w
      rw [DirectSum.component_comp_lof_same]
      rfl
    rw [hsumt]
    show DirectSum.component ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) w
      (∑ u ∈ (hfin t).toFinset,
        degreewiseCompletionOf q u (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t u)) = _
    have hsumcomp : DirectSum.component ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) w
        (∑ u ∈ (hfin t).toFinset,
          degreewiseCompletionOf q u (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t u)) =
        ∑ u ∈ (hfin t).toFinset,
          DirectSum.component ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) w
            (degreewiseCompletionOf q u (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t u)) :=
      map_sum _ _ _
    rw [hsumcomp]
    by_cases hw : w ∈ (hfin t).toFinset
    · calc (∑ u ∈ (hfin t).toFinset,
            DirectSum.component ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) w
              (degreewiseCompletionOf q u (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t u)))
          = DirectSum.component ℂ ℤ (fun u => ↥((q.quotientTower u).lim)) w
              (degreewiseCompletionOf q w (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w)) :=
            Finset.sum_eq_single w (fun u _ huw => hzero_term u huw)
              (fun hwnot => absurd hw hwnot)
        _ = qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx t w := hmain_term
    · rw [hpiece0 t w hw]
      refine Finset.sum_eq_zero ?_
      intro u hu
      exact hzero_term u (fun h => hw (h.symm ▸ hu))
  have hcoordmap (t : RingEl) (w : ℤ) (n : ℕ) :
      (q.quotientTower w).limπ n
          (degreewiseCompletionComponent q (qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx t) w) =
        TauCeti.ModuleTower.quotientsπ
          (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece w).subtype)
          (q.kernel_antitone w) n
          (qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n) := by
    rw [hcomp t w]
    exact hcoord t w n
  have htrunc_eq (t s : RingEl) (n : ℕ) (w : ℤ)
      (hr : ∀ d, energyOnEffectiveNumericalClasses F.over.hom 𝒜 d < (n + 1 : ℝ) →
        t.val.coeff d = s.val.coeff d) :
      qrrNovikovTruncPoly F 𝒜 h𝒜 degx t w n = qrrNovikovTruncPoly F 𝒜 h𝒜 degx s w n := by
    apply Subtype.ext
    rw [hval t w n, hval s w n]
    have hset : (t.val.finite_lt (n + 1 : ℝ)).toFinset.filter
          (fun d => novikovDegree F d = w) =
        (s.val.finite_lt (n + 1 : ℝ)).toFinset.filter
          (fun d => novikovDegree F d = w) := by
      ext d
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      by_cases hlt : energyOnEffectiveNumericalClasses F.over.hom 𝒜 d < (n + 1 : ℝ)
      · rw [hr d hlt]
      · constructor
        · intro h
          exact absurd h.1.2 hlt
        · intro h
          exact absurd h.1.2 hlt
    rw [hset]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hlt : energyOnEffectiveNumericalClasses F.over.hom 𝒜 d < (n + 1 : ℝ) := by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hd
      exact hd.1.2
    rw [hr d hlt]
  rw [htop, continuous_iInf_rng]
  intro n
  rw [continuous_induced_rng]
  letI : TopologicalSpace (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op n))) := ⊥
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro r0
  have hev : ∀ᶠ r in nhds r0, ∀ d,
      energyOnEffectiveNumericalClasses F.over.hom 𝒜 d < (n + 1 : ℝ) →
        r.val.coeff d = r0.val.coeff d := by
    have htend : Filter.Tendsto (fun r : RingEl => r.val) (nhds r0) (nhds r0.val) :=
      continuous_subtype_val.tendsto r0
    exact TauCeti.NovikovSeries.tendsto_nhds_iff.1 htend (n + 1 : ℝ)
  filter_upwards [hev] with r hr
  funext w
  show (q.quotientTower w).limπ n
      (degreewiseCompletionComponent q (qrrNovikovExtensionAlgHom F 𝒜 h𝒜 pos degx r) w) =
    (q.quotientTower w).limπ n
      (degreewiseCompletionComponent q (qrrNovikovExtensionAlgHom F 𝒜 h𝒜 pos degx r0) w)
  have hfunr : (qrrNovikovExtensionAlgHom F 𝒜 h𝒜 pos degx) r =
      qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r := rfl
  have hfunr0 : (qrrNovikovExtensionAlgHom F 𝒜 h𝒜 pos degx) r0 =
      qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r0 := rfl
  rw [hfunr, hfunr0, hcoordmap r w n, hcoordmap r0 w n,
    htrunc_eq r r0 n w hr]

/-- The continuous `ℂ`-algebra extension from the graded Novikov ring of `F` to `A_F`. -/
def qrrNovikovExtension :
    letI := qrrRingUniformSpace F 𝒜 pos degx
    ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜) →A[ℂ]
      variableRing F 𝒜 pos degx :=
  letI := qrrRingUniformSpace F 𝒜 pos degx
  { toAlgHom := qrrNovikovExtensionAlgHom F 𝒜 h𝒜 pos degx
    cont := qrrNovikovExtension_continuous F 𝒜 h𝒜 pos degx }

theorem qrrNovikovExtension_grading :
    letI := smoothOfRelativeDimension_dim F
    letI := qrrRingSupercommutative F 𝒜 pos degx
    letI := qrrRingUniformSpace F 𝒜 pos degx
    ∀ (w : ℤ) (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)),
      (∀ d, r.val.coeff d ≠ 0 →
        novikov_ring.actualNovikovGrading F.over (TopologicalSpace.dim F.over.left) d = w) →
      qrrNovikovExtension F 𝒜 h𝒜 pos degx r ∈
        SupercommutativeRing.grading (A := variableRing F 𝒜 pos degx) (w, 0) := by
  intro w r hr
  classical
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left) F.over.hom :=
    smoothOfRelativeDimension_dim F
  have hdeg : ∀ d : effectiveNumericalCurveClasses F.over.hom,
      novikovDegree F d =
        novikov_ring.actualNovikovGrading F.over (TopologicalSpace.dim F.over.left) d :=
    fun d => congrFun (congrArg DFunLike.coe (novikovDegree_eq_ordinaryNovikovDegree F)) d
  have hcoeff_deg : ∀ d : effectiveNumericalCurveClasses F.over.hom,
      r.val.coeff d ≠ 0 → novikovDegree F d = w := by
    intro d hd
    rw [hdeg d]
    exact hr d hd
  have hval : ∀ (v : ℤ) (n : ℕ),
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r v n).1 =
        ∑ d ∈ (r.val.finite_lt (n + 1 : ℝ)).toFinset.filter (fun d => novikovDegree F d = v),
          r.val.coeff d • polyMonomial _ degx 0 d := fun v n => rfl
  have hcoord : ∀ (v : ℤ) (n : ℕ),
      TauCeti.ModuleTower.limπ (F := q.quotientTower v) n
          (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r v) =
        TauCeti.ModuleTower.quotientsπ
          (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece v).subtype)
          (q.kernel_antitone v) n
          (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r v n) := by
    intro v n
    rw [TauCeti.ModuleTower.limπ_apply]
    unfold qrrNovikovExtensionPiece
    rfl
  have htrunc0 : ∀ (v : ℤ) (n : ℕ),
      (∀ d : effectiveNumericalCurveClasses F.over.hom, novikovDegree F d = v →
        r.val.coeff d = 0) →
      qrrNovikovTruncPoly F 𝒜 h𝒜 degx r v n = 0 := by
    intro v n hv
    apply Subtype.ext
    rw [Submodule.coe_zero, hval v n]
    refine Finset.sum_eq_zero ?_
    intro d hd
    simp only [Finset.mem_filter] at hd
    rw [hv d hd.2, zero_smul]
  have hpiece0 : ∀ v : ℤ, v ≠ w → qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r v = 0 := by
    intro v hv
    apply TauCeti.ModuleTower.lim_ext
    intro n
    rw [LinearMap.map_zero, hcoord v n,
      htrunc0 v n (fun d hd => by
        by_contra hc
        exact hv (hd.symm.trans (hcoeff_deg d hc))), LinearMap.map_zero]
    rfl
  have hfin : (novikovDegree F '' r.val.support).Finite := by
    rw [novikovDegree_eq_ordinaryNovikovDegree F]
    exact r.2
  have hsum : qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r =
      ∑ v ∈ hfin.toFinset,
        degreewiseCompletionOf q v (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r v) := by
    unfold qrrNovikovExtensionFun
    dsimp only
  have hfun : qrrNovikovExtension F 𝒜 h𝒜 pos degx r =
      qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r := rfl
  rw [hfun, hsum]
  change (∑ v ∈ hfin.toFinset,
      degreewiseCompletionOf q v (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r v)) ∈
    qrrRingGrading F 𝒜 pos degx (w, 0)
  refine sum_mem fun v _ => ?_
  by_cases hv : v = w
  · subst hv
    by_cases hpar : (v : ZMod 2) = 0
    · change degreewiseCompletionOf q v (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r v) ∈
        if (v : ZMod 2) = (0 : ZMod 2) then _ else ⊥
      simp only [hpar, ↓reduceIte]
      exact ⟨qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r v, rfl⟩
    · have hpiecew : qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r v = 0 := by
        apply TauCeti.ModuleTower.lim_ext
        intro n
        rw [LinearMap.map_zero, hcoord v n,
          htrunc0 v n (fun d hd => by
            by_contra hc
            have hev := actualNovikovGrading_even F.over (TopologicalSpace.dim F.over.left) d
            rw [hr d hc] at hev
            obtain ⟨t, ht⟩ := hev
            apply hpar
            have hw2 : v = 2 * t := by rw [ht]; ring
            rw [hw2]
            push_cast
            simp [show (2 : ZMod 2) = 0 from rfl]), LinearMap.map_zero]
        rfl
      rw [hpiecew, LinearMap.map_zero]
      exact zero_mem _
  · rw [hpiece0 v hv, LinearMap.map_zero]
    exact zero_mem _

/-- The quotient piece of degree `u` at stage `n` maps linearly into the `n`-th object of the
degree-`u` quotient tower. -/
def qrrQuotientPieceToTower (n : ℕ) (u : ℤ) :
    TauCeti.GradedAlgebra.quotientPiece (polyGrading (novikovDegree F) degx).piece
      (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) u →ₗ[ℂ]
      ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower u).obj
        (Opposite.op n) :=
  let q := polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  let degΓ := novikovDegree F
  let ω := energyOnEffectiveNumericalClasses F.over.hom 𝒜
  let hmem : ∀ x : TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
      (filtration ω degx pos n) u,
      ∃ y ∈ (polyGrading degΓ degx).piece u,
        Ideal.Quotient.mk (filtration ω degx pos n) y = x.1 := fun x =>
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff (𝒜 := (polyGrading degΓ degx).piece)
      (I := filtration ω degx pos n)).mp x.2
  let mkA := Ideal.Quotient.mkₐ ℂ (filtration ω degx pos n)
  (TauCeti.ModuleTower.quotientsObjEquiv _ (q.kernel_antitone u) n).symm.toLinearMap.comp
    { toFun := fun x =>
        Submodule.Quotient.mk ⟨(hmem x).choose, (hmem x).choose_spec.1⟩
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        change ((hmem (x + y)).choose - ((hmem x).choose + (hmem y).choose)) ∈
          filtration ω degx pos n
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change mkA ((hmem (x + y)).choose - ((hmem x).choose + (hmem y).choose)) = 0
        rw [map_sub, map_add]
        exact sub_eq_zero.mpr ((hmem (x + y)).choose_spec.2.trans
          (congrArg₂ (· + ·) (hmem x).choose_spec.2.symm (hmem y).choose_spec.2.symm))
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        change ((hmem (c • x)).choose - c • (hmem x).choose) ∈ filtration ω degx pos n
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change mkA ((hmem (c • x)).choose - c • (hmem x).choose) = 0
        rw [map_sub, map_smul]
        exact sub_eq_zero.mpr ((hmem (c • x)).choose_spec.2.trans
          (congrArg (c • ·) (hmem x).choose_spec.2.symm)) }

/-- Projection of an element of stage `n` of `A_F` onto its degree-`u` quotient piece. -/
def qrrStageDegreeProj (n : ℕ) (u : ℤ) :
    Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n →ₗ[ℂ]
      ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower u).obj
        (Opposite.op n) :=
  let degΓ := novikovDegree F
  let ω := energyOnEffectiveNumericalClasses F.over.hom 𝒜
  let hInt : DirectSum.IsInternal (TauCeti.GradedAlgebra.quotientPiece
      (polyGrading degΓ degx).piece (filtration ω degx pos n)) :=
    letI := polyGradedAlgebra degx degΓ
    TauCeti.GradedAlgebra.isInternal_quotientPiece (polyGrading degΓ degx).piece
      (filtration ω degx pos n) (filtration_isHomogeneous ω degx pos degΓ n)
  let e : Stage ω degx pos n ≃ₗ[ℂ]
      ⨁ v : ℤ, TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) v :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt).symm
  (qrrQuotientPieceToTower F 𝒜 pos degx n u).comp
    ((DirectSum.component ℂ ℤ _ u).comp e.toLinearMap)

/-- Homogeneous case of `qrrLoopCoeff_finiteSupport`: for a loop of total degree `w`, only
the degree `w - degree i - 2k` can occur. -/
theorem qrrLoopCoeff_finiteSupport_homogeneous {L : ℕ}
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (degree : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (degree i))
    (w : ℤ) (y : ∀ n, LoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (⨁ i, cohomologyPart F i) n)
    (hy : y ∈ loopDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (cohomologyPart F) w)
    (k : ℤ) (i : Fin L) :
    ({u : ℤ | ∃ n : ℕ, qrrStageDegreeProj F 𝒜 pos degx n u
      ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
        (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (y n)) i) ≠ 0} ⊆
      {w - (degree i : ℤ) - 2 * k}) ∧
    {u : ℤ | ∃ n : ℕ, qrrStageDegreeProj F 𝒜 pos degx n u
      ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
        (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (y n)) i) ≠ 0}.Finite := by
  have hφ' : ∀ j : Fin L, ∃ a : cohomologyPart F (degree j),
      φ j = DirectSum.of (cohomologyPart F) (degree j) a := by
    intro j
    have hj := hφ j
    rw [DirectSum.summand_def] at hj
    obtain ⟨a, ha⟩ := hj
    exact ⟨a, by rw [← ha, DirectSum.lof_eq_of]⟩
  have hrepr0 : ∀ (m : ℕ) (v : cohomologyPart F m), degree i ≠ m →
      φ.repr (DirectSum.of (cohomologyPart F) m v) i = 0 := by
    classical
    intro m v hi
    set c := φ.repr (DirectSum.of (cohomologyPart F) m v)
    let π : CohomologyRing F →ₗ[ℂ] CohomologyRing F :=
      DirectSum.lof ℂ ℕ (cohomologyPart F) (degree i) ∘ₗ
        DirectSum.component ℂ ℕ (cohomologyPart F) (degree i)
    have hπof : ∀ (n : ℕ) (a : cohomologyPart F n),
        π (DirectSum.of (cohomologyPart F) n a) =
          if n = degree i then DirectSum.of (cohomologyPart F) n a else 0 := by
      intro n a
      by_cases h : n = degree i
      · subst h
        simp only [π, LinearMap.comp_apply, if_true, ← DirectSum.lof_eq_of ℂ,
          DirectSum.component.lof_self]
      · simp [π, h, ← DirectSum.lof_eq_of ℂ, DirectSum.component.of]
    have hπφ : ∀ j : Fin L, π (φ j) = if degree j = degree i then φ j else 0 := by
      intro j
      obtain ⟨a, ha⟩ := hφ' j
      rw [ha, hπof]
    have hπx : π (DirectSum.of (cohomologyPart F) m v) = 0 := by
      rw [hπof, if_neg (Ne.symm hi)]
    have hsum : π (DirectSum.of (cohomologyPart F) m v) =
        ∑ j, c j • (if degree j = degree i then φ j else 0) := by
      conv_lhs => rw [← φ.sum_repr (DirectSum.of (cohomologyPart F) m v)]
      simp only [map_sum, map_smul, hπφ, c]
    have h0 := congrArg (fun y => φ.repr y i) (hsum.symm.trans hπx)
    simp only [map_sum, map_smul, map_zero, apply_ite, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one] at h0
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i (fun j _ hj => by
      split_ifs <;> simp [Finsupp.single_apply, hj]) (by simp)] at h0
    simpa using h0
  have hproj0 : ∀ (n : ℕ) (u U0 : ℤ)
      (c : Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n),
      u ≠ U0 → c ∈ TauCeti.GradedAlgebra.quotientPiece
        (polyGrading (novikovDegree F) degx).piece
        (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) U0 →
      qrrStageDegreeProj F 𝒜 pos degx n u c = 0 := by
    intro n u U0 c hu hc
    have hInt : DirectSum.IsInternal (TauCeti.GradedAlgebra.quotientPiece
        (polyGrading (novikovDegree F) degx).piece
        (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)) := by
      letI := polyGradedAlgebra degx (novikovDegree F)
      exact TauCeti.GradedAlgebra.isInternal_quotientPiece _ _
        (filtration_isHomogeneous (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
          (novikovDegree F) n)
    have hproj_eq : ∀ y : Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n,
        qrrStageDegreeProj F 𝒜 pos degx n u y =
          qrrQuotientPieceToTower F 𝒜 pos degx n u
            (DirectSum.component ℂ ℤ _ u
              ((LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt).symm y)) := by
      intro y
      rfl
    have he : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt)
        (DirectSum.of _ U0 ⟨c, hc⟩) = c :=
      DirectSum.coeLinearMap_of (A := fun v => TauCeti.GradedAlgebra.quotientPiece
        (polyGrading (novikovDegree F) degx).piece
        (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) v) U0 ⟨c, hc⟩
    have he' : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt).symm c =
        DirectSum.of _ U0 ⟨c, hc⟩ :=
      (congrArg (⇑(LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt).symm) he).symm.trans
        (LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt)
          (DirectSum.of _ U0 ⟨c, hc⟩))
    rw [hproj_eq, he']
    have hcomp : DirectSum.component ℂ ℤ
        (fun v => ↥(TauCeti.GradedAlgebra.quotientPiece
          (polyGrading (novikovDegree F) degx).piece
          (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) v))
        u (DirectSum.of _ U0 ⟨c, hc⟩) = 0 :=
      DFinsupp.single_eq_of_ne hu
    rw [hcomp, map_zero]
  have hstage : ∀ (n : ℕ) (w : ℤ),
      loopStageDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
          (cohomologyPart F) n w =
        (gradedTensorDegreePiece (V := cohomologyPart F)
          (laurentDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) w).comap
          (TensorProduct.comm ℂ
            (LaurentSeries (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n))
            (⨁ i, cohomologyPart F i)).toLinearMap := by
    intro n w
    rfl
  have hgt : ∀ (n : ℕ) (w : ℤ),
      gradedTensorDegreePiece (V := cohomologyPart F)
          (laurentDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) w =
        ⨆ m : ℕ, LinearMap.range (TensorProduct.map (DirectSum.lof ℂ ℕ (cohomologyPart F) m)
          (laurentDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
            (w - (m : ℤ))).subtype) := by
    intro n w
    rfl
  have hymem : ∀ n, y n ∈ loopStageDegree (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (cohomologyPart F) n w :=
    ((mem_loopDegree_iff (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
      degx pos (cohomologyPart F) w y).mp hy).2
  have hvan : ∀ (n : ℕ) (u : ℤ), u ≠ w - (degree i : ℤ) - 2 * k →
      qrrStageDegreeProj F 𝒜 pos degx n u
        ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
          (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (y n)) i) = 0 := by
    intro n u hu
    have hkey : ∀ s ∈ gradedTensorDegreePiece (V := cohomologyPart F)
          (laurentDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) w,
        qrrStageDegreeProj F 𝒜 pos degx n u
          ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
            (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k
              ((TensorProduct.comm ℂ
                (LaurentSeries (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n))
                (⨁ i, cohomologyPart F i)).symm s)) i) = 0 := by
      intro s hs
      rw [hgt n w] at hs
      refine Submodule.iSup_induction
        (motive := fun s => qrrStageDegreeProj F 𝒜 pos degx n u
          ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
            (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k
              ((TensorProduct.comm ℂ
                (LaurentSeries (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n))
                (⨁ i, cohomologyPart F i)).symm s)) i) = 0)
        _ hs (fun m s hs => ?_) ?_ (fun a b ha hb => ?_)
      · obtain ⟨t, rfl⟩ := hs
        induction t using TensorProduct.induction_on with
        | zero =>
          rw [map_zero (TensorProduct.map (DirectSum.lof ℂ ℕ (cohomologyPart F) m)
              (laurentDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
                degx pos n (w - (m : ℤ))).subtype),
            LinearEquiv.map_zero,
            map_zero (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k),
            map_zero ((φ.baseChange
              (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr),
            Finsupp.zero_apply,
            map_zero (qrrStageDegreeProj F 𝒜 pos degx n u)]
        | add a b ha hb =>
          rw [map_add (TensorProduct.map (DirectSum.lof ℂ ℕ (cohomologyPart F) m)
              (laurentDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
                degx pos n (w - (m : ℤ))).subtype),
            LinearEquiv.map_add,
            map_add (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k),
            map_add ((φ.baseChange
              (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr),
            Finsupp.add_apply,
            map_add (qrrStageDegreeProj F 𝒜 pos degx n u),
            ha, hb, add_zero]
        | tmul v f =>
          obtain ⟨g, hg⟩ := f
          have hcomp1 : (TensorProduct.comm ℂ
                (LaurentSeries (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n))
                (⨁ i, cohomologyPart F i)).symm
              (TensorProduct.map (DirectSum.lof ℂ ℕ (cohomologyPart F) m)
                (laurentDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
                  degx pos n (w - (m : ℤ))).subtype (v ⊗ₜ[ℂ] ⟨g, hg⟩))
              = g ⊗ₜ[ℂ] (DirectSum.lof ℂ ℕ (cohomologyPart F) m v) := by
            simp [TensorProduct.map_tmul]
          rw [hcomp1, loopCoeff_tmul, Module.Basis.baseChange_repr_tmul]
          by_cases hm : degree i = m
          · subst hm
            have hc : g.coeff k ∈ TauCeti.GradedAlgebra.quotientPiece
                (polyGrading (novikovDegree F) degx).piece
                (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)
                (w - (degree i : ℤ) - 2 * k) := hg k
            rw [map_smul, hproj0 n u (w - (degree i : ℤ) - 2 * k) (g.coeff k) hu hc, smul_zero]
          · have hr0 : φ.repr (DirectSum.lof ℂ ℕ (cohomologyPart F) m v) i = 0 := by
              rw [DirectSum.lof_eq_of]
              exact hrepr0 m v hm
            rw [hr0, zero_smul, map_zero]
      · rw [LinearEquiv.map_zero,
          map_zero (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k),
          map_zero ((φ.baseChange
            (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr),
          Finsupp.zero_apply,
          map_zero (qrrStageDegreeProj F 𝒜 pos degx n u)]
      · rw [LinearEquiv.map_add,
          map_add (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k),
          map_add ((φ.baseChange
            (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr),
          Finsupp.add_apply,
          map_add (qrrStageDegreeProj F 𝒜 pos degx n u),
          ha, hb, add_zero]
    have hcomm : (TensorProduct.comm ℂ
          (LaurentSeries (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n))
          (⨁ i, cohomologyPart F i)).toLinearMap (y n) ∈
        gradedTensorDegreePiece (V := cohomologyPart F)
          (laurentDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) w := by
      have h := hymem n
      rw [hstage n w] at h
      exact Submodule.mem_comap.mp h
    have hfin := hkey _ hcomm
    simpa using hfin
  have hsub : ∀ u : ℤ, (∃ n : ℕ, qrrStageDegreeProj F 𝒜 pos degx n u
        ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
          (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (y n)) i) ≠ 0) →
      u ∈ ({w - (degree i : ℤ) - 2 * k} : Set ℤ) := by
    intro u hu
    obtain ⟨n, hn⟩ := hu
    by_cases huU : u = w - (degree i : ℤ) - 2 * k
    · rw [huU]
      exact Set.mem_singleton _
    · exact absurd (hvan n u huU) hn
  exact ⟨fun u hu => hsub u hu,
    (Set.finite_singleton (w - (degree i : ℤ) - 2 * k)).subset (fun u hu => hsub u hu)⟩

/-- The finite set of degrees `u` at which the `(k, i)`-coefficient of a loop `h ∈ H_F` can be
nonzero. -/
theorem qrrLoopCoeff_finiteSupport {L : ℕ}
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (degree : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (degree i))
    (h : variableLoop F 𝒜 pos degx) (k : ℤ) (i : Fin L) :
    {u : ℤ | ∃ n : ℕ,
      qrrStageDegreeProj F 𝒜 pos degx n u
        ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
          (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (h.1 n)) i) ≠ 0}.Finite := by
  have hzero : {u : ℤ | ∃ n : ℕ, qrrStageDegreeProj F 𝒜 pos degx n u
      ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
        (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k
          ((0 : ∀ n, LoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
            (⨁ i, cohomologyPart F i) n) n)) i) ≠ 0}.Finite := by
    apply Set.Finite.subset Set.finite_empty
    intro u hu
    obtain ⟨n, hn⟩ := hu
    exfalso
    apply hn
    rw [Pi.zero_apply,
      map_zero (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k),
      map_zero ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr),
      Finsupp.zero_apply,
      map_zero (qrrStageDegreeProj F 𝒜 pos degx n u)]
  have hadd : ∀ (x y : ∀ n, LoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (⨁ i, cohomologyPart F i) n),
      {u : ℤ | ∃ n : ℕ, qrrStageDegreeProj F 𝒜 pos degx n u
        ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
          (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (x n)) i) ≠ 0}.Finite →
      {u : ℤ | ∃ n : ℕ, qrrStageDegreeProj F 𝒜 pos degx n u
        ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
          (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (y n)) i) ≠ 0}.Finite →
      {u : ℤ | ∃ n : ℕ, qrrStageDegreeProj F 𝒜 pos degx n u
        ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
          (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k ((x + y) n)) i) ≠ 0}.Finite := by
    intro x y hx hy
    apply Set.Finite.subset (hx.union hy)
    intro u hu
    obtain ⟨n, hn⟩ := hu
    have hsum : qrrStageDegreeProj F 𝒜 pos degx n u
          ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
            (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k ((x + y) n)) i)
        = qrrStageDegreeProj F 𝒜 pos degx n u
            ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
              (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (x n)) i)
          + qrrStageDegreeProj F 𝒜 pos degx n u
            ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
              (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (y n)) i) := by
      simp only [Pi.add_apply, map_add, Finsupp.add_apply]
    rw [hsum] at hn
    by_cases hx0 : qrrStageDegreeProj F 𝒜 pos degx n u
        ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
          (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (x n)) i) = 0
    · exact Or.inr ⟨n, fun hy0 => hn (by rw [hx0, hy0, add_zero])⟩
    · exact Or.inl ⟨n, hx0⟩
  have hmem : h.1 ∈ ⨆ w : ℤ, loopDegree (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (cohomologyPart F) w := h.2
  exact Submodule.iSup_induction
    (motive := fun y => {u : ℤ | ∃ n : ℕ, qrrStageDegreeProj F 𝒜 pos degx n u
      ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
        (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (y n)) i) ≠ 0}.Finite)
    (fun w => loopDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (cohomologyPart F) w) hmem (fun w y hy => (qrrLoopCoeff_finiteSupport_homogeneous F 𝒜 pos degx φ degree hφ w y hy k i).2) hzero hadd

/-- `qrrQuotientPieceToTower` is given by any representative in the graded piece. -/
theorem qrrQuotientPieceToTower_eq_quotientsPi (m : ℕ) (u : ℤ)
    (x : TauCeti.GradedAlgebra.quotientPiece
      (polyGrading (novikovDegree F) degx).piece
      (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m) u)
    (p : Poly (effectiveNumericalCurveClasses F.over.hom) degx)
    (hp : p ∈ (polyGrading (novikovDegree F) degx).piece u)
    (hrep : Ideal.Quotient.mk
      (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m) p = x.1) :
    qrrQuotientPieceToTower F 𝒜 pos degx m u x =
      TauCeti.ModuleTower.quotientsπ
        (fun n => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n).restrictScalars ℂ).comap
          ((polyGrading (novikovDegree F) degx).piece u).subtype)
        ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).kernel_antitone u) m
        ⟨p, hp⟩ := by
  have hspec := (TauCeti.GradedAlgebra.mem_quotientPiece_iff
    (polyGrading (novikovDegree F) degx).piece
    (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m)).mp x.2
  have hc := hspec.choose_spec
  apply (TauCeti.ModuleTower.quotientsObjEquiv _ _ m).injective
  rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  have h1 : (TauCeti.ModuleTower.quotientsObjEquiv _ _ m)
      (qrrQuotientPieceToTower F 𝒜 pos degx m u x)
      = Submodule.Quotient.mk ⟨hspec.choose, hc.1⟩ := by
    unfold qrrQuotientPieceToTower
    exact LinearEquiv.apply_symm_apply _ _
  rw [h1, Submodule.Quotient.eq]
  have hmemfil : hspec.choose - p ∈
      filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m :=
    Ideal.Quotient.eq.mp (hc.2.trans hrep.symm)
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, map_sub, Submodule.coe_subtype]
  exact hmemfil

/-- The degree-`u` stage projection commutes with the stage transition: projecting an
element of stage `n + 1` and then passing to level `n` of the degree-`u` quotient tower
is the projection of its image in stage `n`. -/
theorem qrrStageDegreeProj_transition (n : ℕ) (u : ℤ)
    (y : Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1)) :
    ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower u).transition n
        (qrrStageDegreeProj F 𝒜 pos degx (n + 1) u y)
      = qrrStageDegreeProj F 𝒜 pos degx n u
          (stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n y) := by
  have hInt : ∀ m : ℕ, DirectSum.IsInternal (TauCeti.GradedAlgebra.quotientPiece
      (polyGrading (novikovDegree F) degx).piece
      (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m)) := by
    intro m
    letI := polyGradedAlgebra degx (novikovDegree F)
    exact TauCeti.GradedAlgebra.isInternal_quotientPiece _ _
      (filtration_isHomogeneous (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (novikovDegree F) m)
  have hproj_eq : ∀ (m : ℕ) (y : Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m),
      qrrStageDegreeProj F 𝒜 pos degx m u y =
        qrrQuotientPieceToTower F 𝒜 pos degx m u
          (DirectSum.component ℂ ℤ _ u
            ((LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt m)).symm y)) := by
    intro m y
    rfl
  have key : ∀ z : ⨁ v : ℤ, TauCeti.GradedAlgebra.quotientPiece
      (polyGrading (novikovDegree F) degx).piece
      (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1)) v,
      ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower u).transition n
          (qrrStageDegreeProj F 𝒜 pos degx (n + 1) u
            ((LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1))) z))
        = qrrStageDegreeProj F 𝒜 pos degx n u
            (stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
              ((LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1))) z)) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero =>
      have hz : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1))) 0 = 0 :=
        LinearEquiv.map_zero (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1)))
      rw [hz,
        map_zero (qrrStageDegreeProj F 𝒜 pos degx (n + 1) u),
        map_zero (stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n),
        map_zero (qrrStageDegreeProj F 𝒜 pos degx n u),
        map_zero (((polyQuotientData (novikovDegree F)
          (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower u).transition n)]
    | add a b ha hb =>
      have hadd : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1))) (a + b) =
          (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1))) a +
            (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1))) b :=
        LinearEquiv.map_add (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1))) a b
      rw [hadd,
        map_add (qrrStageDegreeProj F 𝒜 pos degx (n + 1) u),
        map_add (((polyQuotientData (novikovDegree F)
          (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower u).transition n),
        map_add (stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n),
        map_add (qrrStageDegreeProj F 𝒜 pos degx n u),
        ha, hb]
    | of v x =>
      obtain ⟨p, hp, hpmk⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff
        (polyGrading (novikovDegree F) degx).piece
        (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1))).mp x.2
      have hstage : stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n x.1 =
          Ideal.Quotient.mk (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) p := by
        rw [← hpmk]
        simp [stageTransition]
      have he1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1)))
          (DirectSum.of _ v x) = x.1 :=
        DirectSum.coeLinearMap_of (A := fun v => TauCeti.GradedAlgebra.quotientPiece
          (polyGrading (novikovDegree F) degx).piece
          (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1)) v) v x
      have he1' : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1))).symm x.1 =
          DirectSum.of _ v x := by
        rw [← he1]
        exact LinearEquiv.apply_symm_apply _ _
      by_cases hvu : v = u
      · subst v
        let x' : TauCeti.GradedAlgebra.quotientPiece
            (polyGrading (novikovDegree F) degx).piece
            (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) u :=
          ⟨stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n x.1, by
            rw [hstage]
            exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨p, hp, rfl⟩⟩
        have he2 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt n))
            (DirectSum.of _ u x') =
            stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n x.1 :=
          DirectSum.coeLinearMap_of (A := fun v => TauCeti.GradedAlgebra.quotientPiece
            (polyGrading (novikovDegree F) degx).piece
            (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) v) u x'
        have he2' : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt n)).symm
            (stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n x.1) =
            DirectSum.of _ u x' := by
          rw [← he2]
          exact LinearEquiv.apply_symm_apply _ _
        rw [he1, hproj_eq, hproj_eq, he1', he2']
        have hcomp : DirectSum.component ℂ ℤ
            (fun v => ↥(TauCeti.GradedAlgebra.quotientPiece
              (polyGrading (novikovDegree F) degx).piece
              (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1)) v))
            u (DirectSum.of _ u x) = x :=
          DFinsupp.single_eq_same
        have hcomp' : DirectSum.component ℂ ℤ
            (fun v => ↥(TauCeti.GradedAlgebra.quotientPiece
              (polyGrading (novikovDegree F) degx).piece
              (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) v))
            u (DirectSum.of _ u x') = x' :=
          DFinsupp.single_eq_same
        rw [hcomp, hcomp', qrrQuotientPieceToTower_eq_quotientsPi F 𝒜 pos degx (n + 1) u x p hp hpmk]
        refine Eq.trans (TauCeti.ModuleTower.transition_quotientsπ
          (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece u).subtype)
          ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).kernel_antitone u) n ⟨p, hp⟩) ?_
        exact (qrrQuotientPieceToTower_eq_quotientsPi F 𝒜 pos degx n u x' p hp hstage.symm).symm
      · let x' : TauCeti.GradedAlgebra.quotientPiece
            (polyGrading (novikovDegree F) degx).piece
            (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) v :=
          ⟨stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n x.1, by
            rw [hstage]
            exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨p, hp, rfl⟩⟩
        have he2 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt n))
            (DirectSum.of _ v x') =
            stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n x.1 :=
          DirectSum.coeLinearMap_of (A := fun v => TauCeti.GradedAlgebra.quotientPiece
            (polyGrading (novikovDegree F) degx).piece
            (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) v) v x'
        have he2' : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt n)).symm
            (stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n x.1) =
            DirectSum.of _ v x' := by
          rw [← he2]
          exact LinearEquiv.apply_symm_apply _ _
        rw [he1, hproj_eq, hproj_eq, he1', he2']
        have hcomp : DirectSum.component ℂ ℤ
            (fun v => ↥(TauCeti.GradedAlgebra.quotientPiece
              (polyGrading (novikovDegree F) degx).piece
              (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1)) v))
            u (DirectSum.of _ v x) = 0 :=
          DFinsupp.single_eq_of_ne (Ne.symm hvu)
        have hcomp' : DirectSum.component ℂ ℤ
            (fun v => ↥(TauCeti.GradedAlgebra.quotientPiece
              (polyGrading (novikovDegree F) degx).piece
              (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) v))
            u (DirectSum.of _ v x') = 0 :=
          DFinsupp.single_eq_of_ne (Ne.symm hvu)
        rw [hcomp, hcomp',
          map_zero (qrrQuotientPieceToTower F 𝒜 pos degx (n + 1) u),
          map_zero (qrrQuotientPieceToTower F 𝒜 pos degx n u),
          map_zero (((polyQuotientData (novikovDegree F)
            (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower u).transition n)]
  have hy := key ((LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hInt (n + 1))).symm y)
  simpa using hy


/-- The degree-`u` projections of the `(k, i)`-coefficient of a loop `h ∈ H_F` are compatible across
stages. -/
theorem qrrLoopCoeff_compatible {L : ℕ}
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (degree : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (degree i))
    (h : variableLoop F 𝒜 pos degx) (k : ℤ) (i : Fin L) (u : ℤ) :
    (fun n => qrrStageDegreeProj F 𝒜 pos degx n u
      ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
        (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (h.1 n)) i)) ∈
      ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower u).lim := by
  have hlim : ∀ n : ℕ, loopTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (⨁ i, cohomologyPart F i) n (h.1 (n + 1)) = h.1 n := by
    have hmem : h.1 ∈ ⨆ w : ℤ, loopDegree (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (cohomologyPart F) w := h.2
    have hle : (⨆ w : ℤ, loopDegree (novikovDegree F)
          (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (cohomologyPart F) w) ≤
        loopLimit (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
          (⨁ i, cohomologyPart F i) := by
      refine iSup_le fun w => ?_
      intro y hy
      rw [mem_loopLimit_iff]
      exact ((mem_loopDegree_iff (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
        degx pos (cohomologyPart F) w y).mp hy).1
    have hh : h.1 ∈ loopLimit (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (⨁ i, cohomologyPart F i) := hle hmem
    exact (mem_loopLimit_iff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (⨁ i, cohomologyPart F i) h.1).mp hh
  have hcoeff : ∀ n : ℕ, TensorProduct.map
        (stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n).toLinearMap
        LinearMap.id
        (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1) k (h.1 (n + 1)))
      = loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (h.1 n) := by
    intro n
    rw [← hlim n]
    exact loopCoeff_loopTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k
      (h.1 (n + 1))
  have hrepr : ∀ n : ℕ, stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
        ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1))).repr
          (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1) k (h.1 (n + 1))) i)
      = (φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
          (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (h.1 n)) i := by
    intro n
    have hb := Module.Basis.map_baseChange_repr φ
      (stageTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n).toLinearMap
      (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1) k (h.1 (n + 1))) i
    rw [hcoeff n] at hb
    exact hb
  refine (TauCeti.ModuleTower.mem_lim _).mpr fun n => ?_
  show ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower u).transition n
        (qrrStageDegreeProj F 𝒜 pos degx (n + 1) u
          ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1))).repr
            (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (n + 1) k (h.1 (n + 1))) i))
      = qrrStageDegreeProj F 𝒜 pos degx n u
          ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
            (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (h.1 n)) i)
  rw [qrrStageDegreeProj_transition, hrepr n]


/-- The coefficient family `(k, i) ↦ c_{k,i} ∈ A_F` of a loop `h = ∑ c_{k,i} z^k φ_i ∈ H_F` in a
homogeneous basis `φ` of `H^*(F)`. -/
def qrrLoopCoeffFamily {L : ℕ}
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (degree : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (degree i))
    (h : variableLoop F 𝒜 pos degx) (k : ℤ) (i : Fin L) : variableRing F 𝒜 pos degx :=
  open scoped Classical in
  ∑ u ∈ (qrrLoopCoeff_finiteSupport F 𝒜 pos degx φ degree hφ h k i).toFinset,
    degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) u
      ⟨fun n => qrrStageDegreeProj F 𝒜 pos degx n u
          ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
            (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (h.1 n)) i),
        qrrLoopCoeff_compatible F 𝒜 pos degx φ degree hφ h k i u⟩

end ConeExtension

end HodgeAtoms.QRR
