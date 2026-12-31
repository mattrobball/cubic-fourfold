module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_givental_cone_ruling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.graph_point_family_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_cone_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.hessian_solution_coefficient
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_value_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ.api
import Mathlib.Tactic

public noncomputable section
open scoped Classical DirectSum
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
namespace HodgeAtoms

theorem chamber_solution_cone
    (Y : SmoothProjectiveComplexVariety) (H : InvertibleSheaf Y.scheme) (hH : IsAmple Y.scheme H)
  {N : ℕ} [NeZero N]
  (φ : Module.Basis (Fin N) ℂ (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j))
  (degree : Fin N → ℕ) (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
  (hcls : ∀ i, φ i =
    DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
  (unitIndex : Fin N) (hunit : degree unitIndex = 0)
  (hone : φ unitIndex = (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))

    {L J : Type} [AddCommGroup L] [LinearOrder J] (θ : J → ℤ)
    (k : effectiveNumericalCurveClasses Y.structureMap → L)
    (C : AddSubmonoid L) (deg : L →+ ℤ)
    (hA : ∀ x ∈ C.prod ⊤, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ C.prod ⊤ ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hm : ∀ a, k a ∈ C) (hz : k 0 = 0) (hi : Function.Injective k)
    (Q : FourierChartFactors (ComplexPoint Y.over) L J C deg θ)
    (hp : Q.primary 0 0 = 0)
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y θ k (fun _ => 1) Q.primary Q.regular out)
    {A : Type} [Ring A] [Algebra ℂ A] [g : SupercommutativeRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [T2Space A]
    (hadm : letI : GradedRing g.grading := g.graded
      (∀ U ∈ nhds (0 : A), ∃ I : Ideal A, I.IsTwoSided ∧ I.IsHomogeneous g.grading ∧
        IsOpen (I : Set A) ∧ (I : Set A) ⊆ U) ∧
      (∀ w, IsComplete (g.grading w : Set A)) ∧
      (∀ c : ℂ, algebraMap ℂ A c ∈ g.grading (0,0)) ∧
      (∀ w x, x ∈ g.grading (w,1) → x * x = 0))
    (fil : ℕ → Ideal A)
    (hTop : (∀ w, IsComplete (g.grading w : Set A)) ∧
      (∀ U ∈ nhds (0 : A), ∃ n, (fil n : Set A) ⊆ U))
    (ψ : A →ₐ[ℂ] TwistSeries (familyTwist θ (C.prod ⊤) hA))
    (ht : ∀ s, ∀ᶠ x in nhds (0 : A), (ψ x).coeff s = 0)
    (x : Fin N → A) (w : ℕ → Fin N → A)
    (hx : ∀ i l m, (ψ (x i)).coeff (l,m) = φ.repr (Q.primary l m) i)
    (hv : ∀ n i l m, (ψ (w n i)).coeff (l,m) = φ.repr ((Q.regular l m).coeff n) i)
    (κ : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) H hH) →A[ℂ] A)
    (hc : Continuous κ)
    (hk : ∀ w r, (∀ a, r.val.coeff a ≠ 0 →
      novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a = w) →
        κ r ∈ g.grading (w,0))
    (hκ : ∀ r l m, (ψ (κ r)).coeff (l,m) =
      if m = 0 then ∑ᶠ d, if k d = l then r.val.coeff d else 0 else 0) :
    let grading := g.grading
    let ι := Fin N
    let Loop := ℤ → ι → A
    let signDegree (a : ι) : ZMod 2 := degree a
    let unit : Loop := fun n a => if n = 0 ∧ a = unitIndex then 1 else 0
    let ofWeight (w : ℤ × ZMod 2) (v : Loop) : Prop :=
      ∀ n a, v n a ∈ grading (w.1 - degree a - 2 * n, w.2 - signDegree a)
    let completed (v : Loop) : Prop :=
      (∀ U ∈ nhds (0 : A), {j : ℤ × ι | v j.1 j.2 ∉ U}.Finite) ∧
      (∃ W : Finset (ℤ × ZMod 2), ∀ n a, v n a ∈
        ⨆ w ∈ W, grading (w.1 - degree a - 2 * n, w.2 - signDegree a))
    let small : Loop → Prop := fun v => ∀ n a, IsTopologicallyNilpotent (v n a)
    let pos : Loop → Loop := fun v n a => if n < 0 then 0 else v n a
    let τ : Loop := fun n i => if n = 0 then x i else 0
    let v : Loop := fun n i => if n < 0 then 0 else w n.toNat i
    (completed τ ∧ pos τ = τ ∧ ofWeight (2,0) τ ∧ small τ) →
    (completed v ∧ pos v = v ∧ ofWeight (0,0) v ∧ small (v - unit)) →
    ∃ point : Loop,
      (∀ n i l m, (ψ (point n i)).coeff (l,m) = φ.repr (out l m (n-1)) i) ∧
      point ∈ (actualGenusZeroGiventalCone Y H hH φ degree cls hcls unitIndex hunit hone).2
        A fil hTop κ hc hk := by
  intro grading ι Loop signDegree unit ofWeight completed small pos τ v hτ hv'
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    smoothOfRelativeDimension_dim Y
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
    smoothOfRelativeDimension_dim Y
  let _ : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.over.hom)
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
    (Y.over.left ↘ Spec (.of ℂ)) := smoothOfRelativeDimension_dim Y
  let R := ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) H hH)
  let _ : IsUniformAddGroup R :=
    (novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) H hH).toSubring.toAddSubgroup.isUniformAddGroup
  let _ : IsTopologicalRing R :=
    (novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) H hH).toSubring.instIsTopologicalRing
  obtain ⟨G, F, gR, dual, B, cor, hG, hF, hgR, hin, hdual, hess, hrul⟩ :=
    ordinaryGiventalConeRuling Y (TopologicalSpace.dim Y.over.left) H hH φ unitIndex hone degree
      (fun i => ⟨cls i, hcls i⟩)
  let _ : SupercommutativeRing R := gR
  have hd := ordinaryRulingOnFormalGerm_dual unitIndex degree _ dual F hrul
  have hat : OrdinaryRulingAtCoefficients unitIndex degree (TopologicalSpace.dim Y.over.left) dual
      (fun m => κ (F m)) := by
    refine ((ordinaryRulingOnFormalGerm_iff unitIndex degree _ dual F).mp hrul).2 A hadm κ ?_
    rintro ⟨w, p⟩ r hr'
    have hc := (hgR (w, p) r).mp hr'
    by_cases hp : p = 0
    · subst p
      exact hk w r fun a ha => congrArg Prod.fst (hc a ha)
    have hz : r = 0 := by
      apply Subtype.ext
      apply TauCeti.NovikovSeries.ext
      intro a
      rw [show (0 : R).val = 0 from rfl, TauCeti.NovikovSeries.coeff_zero]
      exact Classical.byContradiction fun h => hp (congrArg Prod.snd (hc a h)).symm
    rw [hz, map_zero]
    exact (g.grading _).zero_mem
  have hS : ∀ t a P n c, φ.repr (basisSolution Y B cor φ degree t (a, P) (n + 1)) c =
      ∑ c', dual (Pi.single c' 1) c * (-1 : ℂ) ^ (n + degree c') *
        coordinateLeftDerivative (fun j : ℕ ×ₗ Fin N => (degree (ofLex j).2 : ℤ)) (toLex (0, t))
          (coordinateLeftDerivative (fun j : ℕ ×ₗ Fin N => (degree (ofLex j).2 : ℤ))
            (toLex (n, c')) fun m => (F m).val.coeff a) (P.mapDomain fun i => toLex (0, i)) := by
    intro t a P n c
    rw [basisSolution_def]
    exact fundamentalSolution_repr_eq_hessian φ degree _ B cor dual hdual hd.1 hd.2
      (fun m d => (F m).val.coeff d) hess a P t c n
  have hsupp : ∀ l m, (l, m) ∉ C.prod ⊤ → Q.primary l m = 0 ∧ Q.regular l m = 0 :=
    fun l m h' => Q.support l m (Or.inl fun hl => h' ⟨hl, trivial⟩)
  let cf (a : effectiveNumericalCurveClasses Y.structureMap) : R →+ ℂ :=
    { toFun := fun r => r.val.coeff a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hext : ∀ (r : R) s, (ψ (κ r)).coeff s =
      ∑ᶠ a, cf a r * (novikovSeries θ (C.prod ⊤) hA k (fun _ => (1 : ℂ)) a).coeff s := by
    rintro r ⟨l, m⟩
    have hterm : ∀ a, (novikovSeries θ (C.prod ⊤) hA k (fun _ => (1 : ℂ)) a).coeff (l, m) =
        if k a = l ∧ m = 0 then 1 else 0 := by
      intro a
      rw [novikovSeries_def, familySeries_coeff]
      by_cases h1 : k a = l ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := h1
        rw [ite_eq_left ⟨(familyTwist_mem_K _ _ _ _).mpr ⟨hm a, trivial⟩,
          (familyTwist_good _ _ _ _).mpr fun j _ => Nat.zero_le _⟩,
          ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]
      · rw [ite_eq_right h1, ite_eq_right (c := (l, m) = (k a, 0)) fun h2 =>
          h1 ⟨(congrArg Prod.fst h2).symm, congrArg Prod.snd h2⟩, ite_self]
    rw [hκ]
    by_cases h0 : m = 0
    · rw [ite_eq_left h0]
      refine finsum_congr fun a => ?_
      rw [hterm]
      by_cases h1 : k a = l
      · rw [ite_eq_left h1, ite_eq_left ⟨h1, h0⟩, mul_one]; rfl
      · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 h2.1, mul_zero]
    · rw [ite_eq_right h0]
      refine (finsum_eq_zero_of_forall_eq_zero fun a => ?_).symm
      rw [hterm, ite_eq_right fun h2 => h0 h2.2, mul_zero]
  have hread : ∀ (y : A) (f : L × (J →₀ ℕ) → ℂ) (_ : ∀ s, (ψ y).coeff s = f s),
      ψ y = TwistSeries.ofFun (familyTwist θ (C.prod ⊤) hA) f := by
    intro y f hf
    refine TwistSeries.ext_of_mem fun s hs hs' => ?_
    rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨hs, hs'⟩]
    exact hf s
  have hvn : ∀ (n : ℕ) a, v (n : ℤ) a = w n a := fun n a => by
    change (if (n : ℤ) < 0 then 0 else w (n : ℤ).toNat a) = _
    rw [ite_eq_right (not_lt.mpr (Int.natCast_nonneg n)), Int.toNat_natCast]
  obtain ⟨pt, hpt, -, -, -, hval⟩ := exists_graphPoint_familyValue θ (C.prod ⊤) hA ψ ht k
    (fun _ => (1 : ℂ)) hz rfl (fun a => ⟨hm a, trivial⟩)
    (fun l => Set.Subsingleton.finite fun a ha b hb => hi (ha.trans hb.symm))
    cf (κ : R →+ A) hext unitIndex degree (TopologicalSpace.dim Y.over.left) dual F hat φ
    (basisSolution Y B cor φ degree)
    (fun t a P c => (basisSolution_repr_zero Y B cor φ degree t a P c).trans (by congr)) hS
    (fun s => Q.primary s.1 s.2) (fun s => Q.regular s.1 s.2) hp x w
    (fun i => hread _ _ fun s => hx i s.1 s.2) (fun n i => hread _ _ fun s => hv n i s.1 s.2)
    (fun a => by simpa [τ, signDegree] using hτ.2.2.1 0 a)
    (fun a => by simpa [τ] using hτ.2.2.2 0 a)
    (fun n a => by
      have h1 := hv'.2.2.1 (n : ℤ) a
      rw [hvn] at h1
      simpa [signDegree] using h1)
    (fun n a => by
      have h1 : IsTopologicallyNilpotent (v (n : ℤ) a - unit (n : ℤ) a) := hv'.2.2.2 (n : ℤ) a
      rw [hvn] at h1
      simpa [unit] using h1)
    (fun U hU => by
      refine ((hv'.1.1 U hU).preimage (f := fun j : ℕ × Fin N => ((j.1 : ℤ), j.2)) ?_).subset ?_
      · rintro ⟨a, b⟩ - ⟨c, d⟩ - h'
        simpa using h'
      · intro j hj
        exact fun h1 => hj ((hvn j.1 j.2) ▸ h1))
  refine ⟨pt, fun n i l m => (hval n i (l, m)).trans (congrArg (fun y => φ.repr y i) ?_), ?_⟩
  · exact (OrdinaryFourierSolutionValue.eq_familyValue Y B cor hin φ degree
      (fun i => ⟨cls i, hcls i⟩) θ k _ (C.prod ⊤) hA (fun a => ⟨hm a, trivial⟩)
      (fun l m h' => (hsupp l m h').1) (fun l m h' => (hsupp l m h').2) h l m (n - 1)).symm
  · exact mem_ordinaryCone_of_formalGermGraph Y H hH φ degree cls hcls G F dual B cor hG hF
      hin hdual unitIndex hunit hone A fil hTop κ hc hk pt hpt

end HodgeAtoms
