module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.blowup_pair_injective
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.interior_dual_energy_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_numerical_detecting_family_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import Mathlib.Tactic

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms
set_option quotPrecheck false
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

theorem finite_chamber_sublevel {Λ ι : Type} [AddCommGroup Λ] [Finite ι]
    (C : AddSubmonoid Λ) (w : Λ →+ ℝ)
    (hw : w ∈ @interior _ (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ))
      inferInstance) {f | ∀ c : C, 0 ≤ f c.val})
    (p : ι → Λ →+ ℤ) (hp : Function.Injective (fun x i => p i x)) (B : ℝ) :
    {c : C | w c.val < B}.Finite := by
  have upper (q : Λ →+ ℤ) : ∃ n : ℤ, ∀ c : C, w c.val < B → q c.val ≤ n := by
    obtain ⟨t,ht,h⟩ := exists_energy_bound_of_mem_interior_dual C w hw
      (AddMonoidHom.id Λ) Function.injective_id ((Int.castAddHom ℝ).comp q)
    exact ⟨⌊B / t⌋, fun c hc => Int.le_floor.mpr ((le_div_iff₀' ht).mpr
      ((h c.val c.property).trans hc.le))⟩
  choose u hu using fun i => upper (p i)
  choose v hv using fun i => upper (-p i)
  have hf : {f : ι → ℤ | ∀ i, f i ∈ Set.Icc (-(v i)) (u i)}.Finite :=
    Set.Finite.pi' fun i => Set.finite_Icc _ _
  have hi : Function.Injective (fun (c : C) i => p i c.val) :=
    fun _ _ h => Subtype.ext (hp h)
  refine (hf.preimage hi.injOn).subset fun c hc i => ⟨?_,hu i c hc⟩
  have h : -p i c.val ≤ v i := hv i c hc
  change -(v i) ≤ p i c.val
  omega

theorem finite_curve_chamber_sublevel {K : Type} [Field K]
    (X : Over (Spec (CommRingCat.of K))) [IsProper X.hom]
    (A : InvertibleSheaf X.left) (hA : IsAmple X.left A)
    {ι : Type} [Finite ι] (C : AddSubmonoid (N₁[X] × (ι → ℤ)))
    (w : (N₁[X] × (ι → ℤ)) →+ ℝ)
    (hw : w ∈ @interior _ (TopologicalSpace.induced (fun f : (N₁[X] × (ι → ℤ)) →+ ℝ =>
      (f : _ → ℝ)) inferInstance) {f | ∀ c : C, 0 ≤ f c.val}) (B : ℝ) :
    {c : C | w c.val < B}.Finite := by
  obtain ⟨b,M,hM⟩ := BlowupCoefficientRings.exists_finite_numerical_detecting_family_general X.hom A hA
  let φ : N₁[X] →+ (Fin b → ℤ) :=
    { toFun := fun x i => degreeOnNumericalQuotient X.hom (M i) x
      map_zero' := by funext i; simp
      map_add' := by intro x y; funext i; simp }
  have hi : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun x hx => ?_
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      refine (QuotientAddGroup.eq_zero_iff z).2 (AddSubgroup.mem_iInf.2 fun L => ?_)
      exact AddMonoidHom.mem_ker.2 (hM z (fun i => congrFun hx i) L)
  let p : Fin b ⊕ ι → (N₁[X] × (ι → ℤ)) →+ ℤ
    | .inl i => { toFun := fun x => φ x.1 i
                  map_zero' := by simp
                  map_add' := by intros; simp }
    | .inr i => { toFun := fun x => x.2 i
                  map_zero' := rfl
                  map_add' := by intros; rfl }
  refine finite_chamber_sublevel C w hw p ?_ B
  exact fun x y h => Prod.ext (hi (funext fun i => congrFun h (.inl i)))
    (funext fun i => congrFun h (.inr i))

theorem chamber_exponent_properties (Y : SmoothProjectiveComplexVariety)
    {Λ : Type} [AddCommGroup Λ] (C : AddSubmonoid Λ)
    (k : effectiveNumericalCurveClasses Y.structureMap → Λ)
    (hk : ∀ a, k a ∈ C) (j : N₁[Y.over] →+ Λ) (hj : Function.Injective j)
    (he : ∀ a, k a = j a.val) :
    Set.range k ⊆ (C : Set Λ) ∧ k 0 = 0 ∧ (∀ a b, k (a+b) = k a + k b) ∧
    Function.Injective k ∧
    ∀ (w : Λ →+ ℝ), w ∈ @interior _ (TopologicalSpace.induced
      (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance) {f | ∀ c : C, 0 ≤ f c.val} →
    ∀ A : InvertibleSheaf Y.scheme, ∃ t : ℝ, 0 < t ∧ ∀ a,
      t * energyOnEffectiveNumericalClasses Y.structureMap A a ≤ w (k a) := by
  refine ⟨by rintro _ ⟨a,rfl⟩; exact hk a, (he 0).trans (map_zero j), ?_, ?_, ?_⟩
  · intro a b
    rw [he, he a, he b]
    exact map_add j a.val b.val
  · exact fun a b h => Subtype.ext (hj ((he a).symm.trans (h.trans (he b))))
  · intro w hw A
    obtain ⟨t,ht,h⟩ := exists_energy_bound_of_mem_interior_dual C w hw j hj
      ((Int.castAddHom ℝ).comp (degreeOnNumericalQuotient Y.structureMap A))
    refine ⟨t,ht,fun a => ?_⟩
    rw [he]
    exact h a.val ((he a) ▸ hk a)

/-- A homomorphism and a degree combine to one homomorphism into the extended lattice. -/
theorem exists_boundary_embedding {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (push : M →+ N) (E : M →+ ℤ) :
    ∃ j : M →+ N × (Fin 3 → ℤ), ∀ x, j x = (push x, ![0, -E x, E x]) := by
  refine ⟨{ toFun := fun x => (push x, ![0, -E x, E x]), map_zero' := ?_, map_add' := ?_ },
    fun _ => rfl⟩
  · refine Prod.ext (map_zero push) (funext fun i => ?_)
    fin_cases i <;> simp
  · intro x y
    refine Prod.ext (map_add push x y) (funext fun i => ?_)
    fin_cases i <;> simp [add_comm]

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

theorem masterFourierNovikovExponents_embeddings :
    let Y := smoothCenterBlowupVariety X I r hr codimension
    let ex := masterFourierNovikovExponents X I r hr codimension g
    (∃ j : N₁[X.over] →+ N₁[X.over] × (Fin 3 → ℤ), Function.Injective j ∧ ∀ a, ex.1 a = j a.val) ∧
    (∃ j : N₁[Y.over] →+ N₁[X.over] × (Fin 3 → ℤ), Function.Injective j ∧ ∀ a, ex.2.1 a = j a.val) := by
  let : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let : IsProper (Bl[X.over,I]).hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let push := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom)
  let E := degreeOnNumericalQuotient (Bl[X.over,I]).hom g.ordinaryCartier.toInvertibleSheaf.dual
  obtain ⟨j, hj⟩ := exists_boundary_embedding push E
  refine ⟨⟨(AddMonoidHom.id _).prod 0, fun _ _ h => congrArg Prod.fst h,
    masterFourierNovikovExponents_fst_apply X I r hr codimension g⟩, j, ?_,
    fun a => (masterFourierNovikovExponents_blowup_apply X I r hr codimension g a).trans (hj _).symm⟩
  intro a b h
  replace h := (hj a).symm.trans (h.trans (hj b))
  apply blowupPushforwardExceptionalDegree_injective X I r hr codimension g
  have hf := congrArg Prod.fst h
  have hs := congrFun (congrArg Prod.snd h) 2
  exact Prod.ext hf hs

theorem chamber_origin_boundary {Λ : Type} [AddCommGroup Λ] (Q C : AddSubmonoid Λ)
    (a b : Λ) (hC : C = Q ⊔ AddSubmonoid.closure {a} ⊔ AddSubmonoid.closure {b})
    (w : Λ →+ ℝ) (hw : ∀ x ∈ C, x ≠ 0 → 0 < w x) :
    ∀ x ∈ (Q : Set Λ) ∪ ({a,b} : Set Λ), x ≠ 0 → (0 : Λ) - x ∉ C := by
  have ha : a ∈ C := by
    rw [hC]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl))
  have hb : b ∈ C := by
    rw [hC]
    exact AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)
  have hQ : Q ≤ C := by rw [hC]; exact le_sup_left.trans le_sup_left
  intro x hx hn h
  have hm : x ∈ C := by
    rcases hx with h | h | h
    · exact hQ h
    · exact (show x = a from h).symm ▸ ha
    · exact (show x = b from h).symm ▸ hb
  rw [zero_sub] at h
  have hp := hw (-x) h (neg_ne_zero.mpr hn)
  rw [map_neg] at hp
  exact (not_lt.mpr (hw x hm hn).le) (neg_pos.mp hp)

end HodgeAtoms
