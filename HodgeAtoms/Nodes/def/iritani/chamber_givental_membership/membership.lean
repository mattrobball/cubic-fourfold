module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.api
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.coordinates
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.lattice
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.cone
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.convolution
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.convergence
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.filtration
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.admissible
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weight_energy
import Mathlib.Tactic
public noncomputable section
open scoped Classical DirectSum
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
namespace HodgeAtoms

set_option quotPrecheck false in
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- A coefficient of an element of the chamber ring vanishes on some step of the filtration. -/
theorem chamberBulkCoefficient_eventually_zero {J : Type} [LinearOrder J]
    (e : J ≃ {a : ℕ // 0 < a}) (d : J → ℕ) {M : Type} [AddCommMonoid M] {deg : M →+ ℤ}
    {wt : M →+ ℝ}
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) M deg wt (d ∘ e.symm))
    {G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)}
    {P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)}
    {F : ℕ → Ideal (coneBulkCompletedAlgebra data)}
    (hG : IsActualConeBulkStructure data AlgEquiv.refl G P F) (c : M) (m : J →₀ ℕ) :
    ∃ n, ∀ x ∈ F n, chamberBulkCoefficient e d data x c m = 0 := by
  classical
  refine ⟨coneBulkCoefficientLevel wt c
    ((Finsupp.domCongr e m).subtypeDomain (fun a => Even ((d ∘ e.symm) a)),
      (Finsupp.domCongr e m).support.subtype (fun a => Odd ((d ∘ e.symm) a))), fun x hx => ?_⟩
  rw [chamberBulkCoefficient_def]
  split
  · rfl
  · have hh : coneBulkCoefficient data c _ x = 0 :=
      coneBulkCoefficient_eq_zero_of_mem_filtration data AlgEquiv.refl G P F hG c _ x hx
    rw [hh, mul_zero]

/-- On a chamber, the ordinary solution value at a primary factor and a regular factor with
constant terms `0` and `1` gives the chamber membership of the scaled value. -/
theorem chamber_membership_of_solution (Y : SmoothProjectiveComplexVariety)
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
    (C : AddSubmonoid Λ) (curveDegree : Λ →+ ℤ)
    (e : J ≃ {a : ℕ // 0 < a}) (d : J → ℕ)
    (k : effectiveNumericalCurveClasses Y.structureMap → Λ)
    (hk : ∀ a, k a ∈ C) (j : N₁[Y.over] →+ Λ) (hj : Function.Injective j)
    (hex : ∀ a, k a = j a.val)
    (hd : letI := smoothOfRelativeDimension_dim Y
      ∀ a, curveDegree (k a) =
        novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a)
    (heven : ∀ c : C, Even (curveDegree c.val))
    (hexists : ∃ w : Λ →+ ℝ, (∀ l ∈ C, l ≠ 0 → 0 < w l) ∧
      w ∈ @interior _ (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
        {f | ∀ c : C, 0 ≤ f c.val})
    (hfin : ∀ w : Λ →+ ℝ, w ∈ @interior _ (TopologicalSpace.induced
      (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance) {f | ∀ c : C, 0 ≤ f c.val} →
      ∀ B : ℝ, {c : C | w c.val < B}.Finite)
    (θ : J → ℤ) (hθ : θ = fun i => 2 - (d i : ℤ))
    (Q : FourierChartFactors (ComplexPoint Y.over) Λ J C curveDegree θ)
    (hp : Q.primary 0 0 = 0) (hr : Q.regular 0 0 = 1)
    {out : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (hsol : OrdinaryFourierSolutionValue Y θ k (fun _ => 1)
      Q.primary Q.regular out) :
    ChamberGiventalMembership Y C curveDegree e d k Q.primary Q.regular
      (fun l m n => out l m (n-1)) := by
  subst θ
  obtain ⟨hm,hz,ha,hi,hb⟩ := chamber_exponent_properties Y C k hk j hj hex
  refine (chamberGiventalMembership_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨hm,hz,ha,hi,hd,hexists,?_,?_⟩
  · intro w _ hw B
    let f := fun a => (⟨k a,hk a⟩ : C)
    have hf : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
    exact ((hfin w hw (B+1)).preimage hf.injOn).subset fun a h =>
      show w (k a) < B + 1 from lt_of_le_of_lt h (lt_add_one B)
  intro weight hpos hw hweight deg wt data A q coeff H hH N inst φ degree cls hcls
    one hunit hone g u hu ht hsep G P F he hG htop hF
  letI := smoothOfRelativeDimension_dim Y
  have hpositive : ∀ c, c ≠ 0 → 0 < wt c :=
    fun c h => hpos c.val c.property (fun h0 => h (Subtype.ext h0))
  have hfinite : ∀ B : ℝ, {c | wt c < B}.Finite := hfin weight hw
  letI := (nonempty_hasAntidiagonal_of_weight wt hpositive hfinite).some
  have hA := finite_decompositions_prod C (⊤ : AddSubmonoid (J →₀ ℕ))
    (finite_decompositions_of_energy C wt hpositive hfinite)
    (fun m _ => finite_decompositions_finsupp m)
  obtain ⟨ψ,_,hψ⟩ := exists_chamberSeries e d C hA data
  have hread (x : A) (l : Λ) (m : J →₀ ℕ) : (ψ x).coeff (l,m) = coeff x l m := by
    by_cases hl : l ∈ C
    · exact (hψ x ⟨l,hl⟩ m).trans (by dsimp only [coeff]; rw [dite_eq_left hl])
    exact ((ψ x).coeff_eq_zero _ fun h => hl ((familyTwist_mem_K _ _ _ _).mp h.1).1).trans
      (by dsimp only [coeff]; rw [dite_eq_right hl])
  have ho := isOpen_actualConeBulk_filtration data htop G P F hG
  let Ψ : A →ₐ[ℂ] TwistSeries (familyTwist (fun i => 2 - (d i : ℤ)) (C.prod ⊤) hA) :=
    { ψ with
      commutes' := by
        intro z
        change ψ (algebraMap ℂ A z) = _
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        refine TwistSeries.ext_of_mem fun s hs _ => ?_
        obtain ⟨l, m⟩ := s
        have hl : l ∈ C := ((familyTwist_mem_K _ _ _ _).mp hs).1
        rw [TwistSeries.coeff_smul, ← map_one ψ]
        refine (hψ (z • 1) ⟨l, hl⟩ m).trans ?_
        refine Eq.trans ?_ (congrArg (z * ·) (hψ 1 ⟨l, hl⟩ m).symm)
        simp only [chamberBulkCoefficient_def, map_smul, smul_eq_mul]
        split
        · rw [mul_zero]
        · ring }
  have ht : ∀ s, ∀ᶠ x in nhds (0 : A), (Ψ x).coeff s = 0 := by
    rintro ⟨l, m⟩
    by_cases hl : l ∈ C
    · obtain ⟨n, hn⟩ := chamberBulkCoefficient_eventually_zero e d data hG ⟨l, hl⟩ m
      exact Filter.mem_of_superset ((ho n).mem_nhds (F n).zero_mem) fun x hx =>
        (hψ x ⟨l, hl⟩ m).trans (hn x hx)
    · exact Filter.Eventually.of_forall fun x =>
        (ψ x).coeff_eq_zero _ fun h => hl ((familyTwist_mem_K _ _ _ _).mp h.1).1
  have hφ : ∀ i r, r ≠ degree i → (φ i) r = 0 := by
    intro i r hn
    rw [hcls, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hn]
  obtain ⟨x,v,hx,hv,hvf,hτ,hv'⟩ :=
    chamber_chart_coordinates C curveDegree wt e d data hG hpositive hfinite hF.2
      heven φ degree hφ one hone Q hp hr
  obtain ⟨t,ht',hbound⟩ := hb weight hw H
  obtain ⟨κ,⟨hc,hgrade,hcoeff⟩,huniq⟩ :=
    chamber_geometric_novikov_map C curveDegree wt e d data hG hpositive hfinite hF.2
      Y (TopologicalSpace.dim Y.over.left) H hH k hk hz ha hi hd t ht' hbound
  let R := ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) H hH)
  let K : R →A[ℂ] A := ⟨κ,hc⟩
  have hg : ∀ w (r : R), (∀ a, r.val.coeff a ≠ 0 →
      novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a = w) →
      K r ∈ g.grading (w,0) := by
    intro w r ha'
    rw [← he]
    exact hgrade w r ha'
  have hK (r : R) l m : (ψ (K r)).coeff (l,m) =
      if m = 0 then ∑ᶠ a, if k a = l then r.val.coeff a else 0 else 0 := by
    by_cases hl : l ∈ C
    · exact (hψ (κ r) ⟨l,hl⟩ m).trans (hcoeff r ⟨l,hl⟩ m)
    have hn : ∀ a, k a ≠ l := fun a h => hl (h ▸ hk a)
    simp [hread,coeff,hl,hn]
  have hadm := chamber_admissible data G P F he hG htop hF.1 hF.2
  obtain ⟨point,hrd,hcone⟩ := chamber_solution_cone Y H hH φ degree cls hcls one hunit hone
    (fun i => 2 - (d i : ℤ)) k C curveDegree hA hk hz hi Q hp hsol hadm F hF Ψ ht
    x v (fun i l m => (hread _ _ _).trans (hx i l m))
    (fun n i l m => (hread _ _ _).trans (hv n i l m)) K hc hg hK
    (by
      have hgr := hτ.2.2.1
      refine ⟨⟨hτ.1.1,{(2,0)},?_⟩,hτ.2.1,?_,hτ.2.2.2⟩
      · intro n i
        simp only [Finset.mem_singleton, iSup_iSup_eq_left, ← he]
        exact hgr n i
      · intro n i
        rw [← he]
        exact hgr n i)
    (by
      have hgr := hv'.2.2.1
      refine ⟨⟨hv'.1.1,{(0,0)},?_⟩,hv'.2.1,?_,fun n i => by
        have h1 := hv'.2.2.2 n i
        rw [Pi.sub_apply, Pi.sub_apply]
        convert h1⟩
      · intro n i
        simp only [Finset.mem_singleton, iSup_iSup_eq_left, ← he]
        exact hgr n i
      · intro n i
        rw [← he]
        exact hgr n i)
  refine ⟨x,v,point,hx,hv,hvf,fun n i l m => (hread _ _ _).symm.trans (hrd n i l m),
    ⟨K,hc,hg,fun r c m => (hread _ _ _).symm.trans (hK r c.val m)⟩,?_⟩
  intro K' hc' hg' hK'
  have hEq : K'.toAlgHom = κ := by
    refine huniq _ ⟨hc',?_,?_⟩
    · intro w r h
      have H' := hg' w r h
      rw [← he] at H'
      exact H'
    · intro r c m
      exact (dite_eq_left c.property).symm.trans (hK' r c m)
  have hEq' : K' = K := by ext r; exact DFunLike.congr_fun hEq r
  subst K'
  exact hcone
end HodgeAtoms
