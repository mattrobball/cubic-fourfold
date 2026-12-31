module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_moving
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_restrict_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_restrict_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_end_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_end_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_inclusion_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelDisjointFibreMaps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value.family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_one
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)
attribute [local instance high] SubMulAction.mulAction

/-- The value of the fixed components of stable maps in the homology class of the constant sections
over one fixed component is the integral over that component, at every generic one-parameter
subgroup. -/
@[blueprint "HodgeAtoms.seidelConstantSection_value"]
theorem seidelConstantSection_value (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3) :
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    let sec : EquivariantNumericalCurveGroup (W[X, I]).over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm
        (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)
    ∀ a ∈ masterComponentSupport X I g j, ∀ b ∈ masterComponentSupport X I g j,
    ∃ den num exc : P, exc ≠ 0 ∧ IsUnit (algebraMap P A den) ∧
      algebraMap P A den * seidelComponentForm X I r hr hcodim g k
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
        ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) j =
        algebraMap P A num ∧
      ∀ c₁ c₂ : ℤ,
      let ev := MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ))
      ev exc ≠ 0 →
      letI : ModObj (T₁).X E.variety.over :=
        letI := E.action
        Mod.scalarRestriction (loopTorusCocharacter c₁ c₂).hom.hom E.variety.over
      letI := loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)
      letI := loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)
      ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap, E.IsSectionClass ε sec →
      ∀ s ∈ representedStableMapHomologyClasses E.variety.over ε,
      ∀ f : Stack.GenusZeroStableMap E.variety.over 2 s pt₀,
        (∃ x y : ComplexPoint Fc[g, j].1,
          evAt[E.variety, f, 0] =
            (E.points (seidelFibreZero k F[X, I] (x ≫ Fc[g, j].2))).left ∧
          evAt[E.variety, f, 1] =
            (E.points (seidelFibreInfinity k F[X, I] (y ≫ Fc[g, j].2))).left) →
      ∀ t : LaurentPolynomial ℂ,
        IsStableMapFixedComponentValue E.variety 2 s
          ![torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over)
              (E.classes (seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] a))),
            torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over)
              (E.classes (seidelGysinInfinity k F[X, I]
                (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))))] t →
        ev den * LaurentPolynomial.eval₂ (RingHom.id ℂ) 1 t = ev num := by
  let : ModObj (T₁).X (W[X, I]).over := masterTargetModObj g
  let : MulAction ℂˣ F[X, I] := masterTargetMulAction g
  let : ContinuousSMul ℂˣ F[X, I] := masterTarget_continuousSMul g
  intro E
  let := E.pointsAction
  let := E.pointsAction_continuousSMul
  intro sec a ha b hb
  obtain ⟨F, e, Wt, hWt, V, hV, hw, hform⟩ := seidelComponentForm_value X I r hr hcodim g k hk j
  obtain ⟨den, num, exc, hexc, hden, hnum, hval⟩ := hform a b
  obtain ⟨exc₁, he₁, himg⟩ := seidelConstantSection_image X I r hr hcodim g k hk j F e
  obtain ⟨exc₂, he₂, hmov⟩ := seidelConstantSection_moving X I r hr hcodim g k hk j F e hWt V hV
  let l : P := MvPolynomial.X true
  let z : P := MvPolynomial.X false
  let lin (m : ℤ) : P := l - MvPolynomial.C (m : ℂ) * z
  have hlin (m : ℤ) : lin m ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (fun i : Bool => if i then (1 : ℂ) else 0)) h
    simp [lin, l, z] at this
  have hz : z ≠ 0 := MvPolynomial.X_ne_zero _
  refine ⟨den, num, exc * exc₁ * exc₂ * (lin 0 * z * lin k * lin (2 * k) * lin (-k)),
    mul_ne_zero (mul_ne_zero (mul_ne_zero hexc he₁) he₂)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hlin _) hz) (hlin _)) (hlin _)) (hlin _)),
    hden, hnum, ?_⟩
  intro c₁ c₂ ev hev
  simp only [map_mul, mul_ne_zero_iff] at hev
  obtain ⟨⟨⟨hev₀, hev₁⟩, hev₂⟩, ⟨⟨⟨hc₁, hc₂⟩, hc₃⟩, hc₄⟩, hc₅⟩ := hev
  have hl (m : ℤ) (h : ev (lin m) ≠ 0) : c₁ - m * c₂ ≠ 0 := by
    intro h'
    apply h
    simp only [lin, l, z, ev, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      if_true, Bool.false_eq_true, if_false]
    exact_mod_cast h'
  have h₁ : c₁ ≠ 0 := by simpa using hl 0 hc₁
  have h₂ : c₂ ≠ 0 := by
    intro h
    apply hc₂
    simp [z, ev, h]
  have h₃ : c₁ - k * c₂ ≠ 0 := hl k hc₃
  have h₄ : c₁ - 2 * k * c₂ ≠ 0 := hl (2 * k) hc₄
  have h₅ : c₁ + k * c₂ ≠ 0 := by
    have := hl (-k) hc₅
    rwa [neg_mul, sub_neg_eq_add] at this
  let : ModObj (T₁).X E.variety.over :=
    letI := E.action
    Mod.scalarRestriction (loopTorusCocharacter c₁ c₂).hom.hom E.variety.over
  let := loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)
  let := loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)
  intro ε hε s hs f hf t ht
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  obtain ⟨f₀, f₁, hf₀, hf₁, -, -, -⟩ := seidelDisjointFibreMaps E
  let iF : F.over ⟶ (W[X, I]).over := e.hom ≫ Fc[g, j].2
  let i₀ : F.over ⟶ E.variety.over := iF ≫ f₀
  let i₁ : F.over ⟶ E.variety.over := iF ≫ f₁
  have hi₀ (x : ComplexPoint F.over) : Point.map i₀ x =
      E.points (seidelFibreZero k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2)) := by
    rw [← hf₀]
    exact (Category.assoc x iF f₀).symm
  have hi₁ (x : ComplexPoint F.over) : Point.map i₁ x =
      E.points (seidelFibreInfinity k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2)) := by
    rw [← hf₁]
    exact (Category.assoc x iF f₁).symm
  obtain ⟨q, hq⟩ := bigJFixed_euler_polynomial F (seidelSectionWeightSet k c₁ c₂)
    (seidelSectionBundle V k c₁ c₂)
  obtain ⟨u, hu, huv⟩ := hval c₁ c₂ hev₀ q hq
  have hkk : k * k = 1 := by rcases hk with rfl | rfl <;> rfl
  have h0 : (0 : ℤ) ∉ seidelSectionWeightSet k c₁ c₂ := by
    rw [mem_seidelSectionWeightSet]
    rintro (h | h | h | h)
    · exact h₂ h.symm
    · exact h₂ (by simpa using h.symm)
    · exact h₁ (by simpa [← mul_assoc, hkk] using congrArg (k * ·) h.symm)
    · exact h₃ (by linear_combination k * h.symm - c₁ * hkk)
  have hdim := seidelConstantSection_dimension X I r hr hcodim g k hk j F e hWt V hV c₁ c₂
    h₁ h₂ h₃ h₄ h₅ ε hε s hs f hf
  have hn : (![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j ≠ .whole := by
    fin_cases j <;> simp
  have hcl₀ : IsClosedImmersion i₀.left := by
    have hc : IsClosedImmersion Fc[g, j].2.left := (seidelMasterComponent_properties g _ hn).1
    have hf' : IsClosedImmersion f₀.left := seidelFibreInclusion_isClosedImmersion E seidelZeroVector f₀
      (fun y => (hf₀ y).trans (congrArg E.points (seidelFibreZero_apply (k := k) F[X, I] y)))
    have he : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
    change IsClosedImmersion ((e.hom.left ≫ Fc[g, j].2.left) ≫ f₀.left)
    have hec : IsClosedImmersion (e.hom.left ≫ Fc[g, j].2.left) := inferInstance
    exact @AlgebraicGeometry.IsClosedImmersion.comp _ _ _ _ _ hec hf'
  have hact (τ : Bool → ℂˣ) (y : SeidelSpace k F[X, I]) : τ • E.points y = E.points (τ • y) :=
    congrArg (fun y => E.points (τ • y)) (E.points.symm_apply_apply y)
  have hfix (c : ℂˣ) (x : ComplexPoint F.over) :
      c • (x ≫ e.hom ≫ Fc[g, j].2 : F[X, I]) = x ≫ e.hom ≫ Fc[g, j].2 := (hw c x).symm
  have hi : ∀ m (t : ℂˣ) (x : ComplexPoint F.over),
      Point.continuousMap ((![i₀, i₁] : Fin (1 + 1) → _) m) (t • x) =
        t • Point.continuousMap ((![i₀, i₁] : Fin (1 + 1) → _) m) x := by
    intro m t x
    fin_cases m
    · change Point.map i₀ x = loopCocharacter c₁ c₂ t • Point.map i₀ x
      rw [hi₀ x, hact, ← seidelFibreZero_equivariant, hfix]
      rfl
    · change Point.map i₁ x = loopCocharacter c₁ c₂ t • Point.map i₁ x
      rw [hi₁ x, hact, ← seidelFibreInfinity_equivariant, hfix]
      rfl
  have hr₀ := seidelGysinZero_restrict_fixed X I g k j c₁ c₂ F e i₀ hi₀ (hi 0) hw a
  have hr₁ := seidelGysinInfinity_restrict_fixed X I g k j c₁ c₂ F e i₁ hi₁ (hi 1) hw b
  have : IsClosedImmersion ((![i₀, i₁] : Fin (1 + 1) → _) 0).left := hcl₀
  have main := isStableMapFixedComponentValue_eq_of_family (n := 1) E.variety s _ t ht F ![i₀, i₁]
    h0 (seidelSectionBundle V k c₁ c₂) hdim (by
      intro hT τ' Ms M act base hS hGX hGS R' τ hR actS hactS m Ob hOb Inc χ hχ ev'
      obtain ⟨d, hcl, him, hpt, hav⟩ := himg c₁ c₂ hev₁ i₀ i₁ hi₀ hi₁ ε hε s hs f hf τ' R' hR Inc
      refine ⟨d, hcl, him, ?_, hmov c₁ c₂ hev₂ i₀ i₁ hi₀ hi₁ ε hε s hs f hf τ' R' hR actS hactS m Ob
        hOb d (Inc d) χ hχ hcl him hpt, ?_⟩
      · intro v
        obtain ⟨w, hw₀, hw₁⟩ := hpt _ v
        refine ⟨w, fun m => ?_⟩
        fin_cases m
        · exact hw₀
        · exact hw₁
      · intro c hne M' hM g' hg hlift hsep
        let : MulAction ℂˣ M' := Action.instMulAction (Action.trivial (V := Type) ℂˣ M')
        let : ContinuousSMul ℂˣ M' := trivialTorusAction_continuousSMul M'
        obtain ⟨p⟩ := hM
        obtain ⟨v, hv⟩ := hlift p
        have hv₀ := hv 0
        have hv₁ := hv 1
        by_cases hz₀ : ∃ x : ComplexPoint Fc[g, j].1,
            g' 0 p = E.points (seidelFibreZero k F[X, I] (x ≫ Fc[g, j].2))
        · by_cases hz₁ : ∃ x : ComplexPoint Fc[g, j].1,
              g' 1 p = E.points (seidelFibreInfinity k F[X, I] (x ≫ Fc[g, j].2))
          · obtain ⟨x, hx⟩ := hz₀
            obtain ⟨y, hy⟩ := hz₁
            refine (hav c hne v ⟨(x ≫ e.inv).left, (y ≫ e.inv).left, ?_, ?_⟩).elim
            · rw [← hv₀, hx]
              have h : E.points (seidelFibreZero k F[X, I] (x ≫ Fc[g, j].2)) =
                  Point.map i₀ (x ≫ e.inv) :=
                (congrArg (fun w : F[X, I] => E.points (seidelFibreZero k F[X, I] w))
                  ((Category.assoc x e.inv _).trans
                    (congrArg (x ≫ ·) (e.inv_hom_id_assoc Fc[g, j].2))).symm).trans
                  (hi₀ (x ≫ e.inv)).symm
              exact congrArg CommaMorphism.left h
            · rw [← hv₁, hy]
              have h : E.points (seidelFibreInfinity k F[X, I] (y ≫ Fc[g, j].2)) =
                  Point.map i₁ (y ≫ e.inv) :=
                (congrArg (fun w : F[X, I] => E.points (seidelFibreInfinity k F[X, I] w))
                  ((Category.assoc y e.inv _).trans
                    (congrArg (y ≫ ·) (e.inv_hom_id_assoc Fc[g, j].2))).symm).trans
                  (hi₁ (y ≫ e.inv)).symm
              exact congrArg CommaMorphism.left h
          · have hz := seidelGysinInfinity_pullback_eq_zero X I g k j c₁ c₂ h₁ h₂ h₃ b hb M'
              (g' 1) (hg 1) p (hsep 1) (fun x hx => hz₁ ⟨x, hx⟩)
            rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons]
            refine (congrArg (_ * ·) (congrArg (· * _) hz)).trans ?_
            rw [zero_mul, mul_zero]
        · have hz := seidelGysinZero_pullback_eq_zero X I g k j c₁ c₂ h₁ h₂ h₃ a ha M'
            (g' 0) (hg 0) p (hsep 0) (fun x hx => hz₀ ⟨x, hx⟩)
          rw [List.ofFn_succ, List.prod_cons]
          exact (congrArg (· * _) hz).trans (zero_mul _))
    hi q hq u (by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
        List.prod_nil, mul_one]
      refine hu.trans (Eq.symm ((polynomial_eval_one_mul _ _).trans (congrArg₂ (· * ·) ?_ ?_)))
      · exact (congrArg (Polynomial.eval 1) hr₀).trans (polynomial_eval_one_scaled _ _ _)
      · refine (congrArg (Polynomial.eval 1) hr₁).trans
          ((polynomial_eval_one_scaled _ _ _).trans ?_)
        rw [Int.cast_neg])
  rw [main]
  exact huv

end HodgeAtoms
