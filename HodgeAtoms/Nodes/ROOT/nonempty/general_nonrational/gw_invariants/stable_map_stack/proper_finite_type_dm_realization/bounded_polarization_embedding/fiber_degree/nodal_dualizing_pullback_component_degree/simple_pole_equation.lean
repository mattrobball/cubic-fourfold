module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.differential_section_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.open_stalk_retraction
import HodgeAtoms.Nodes.«def».analytic_line_linearization.pullback_generator_multiple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_affine

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped KaehlerDifferential

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `Z` be an integral scheme étale over `N` that also maps to a split node chart of `D`, where
`N → D` is an open immersion over the smooth locus. A basis section of `ω` near the node, read as
a differential `r db` on `N`, satisfies `x r db = c dx` in the differentials of the function field
of `Z`, for a coordinate `x` of the node and a unit `c`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.simple_pole_equation"]
theorem exists_unit_simple_pole_equation {K : Type u} [Field K] {D N Z : Scheme.{u}}
    (ρ : D ⟶ Spec (CommRingCat.of K)) [PrestableFamily ρ] {ω : D.Modules}
    (Φ : DualizingDifferentialSystem ρ ω) (ν : N ⟶ D)
    [IsOpenImmersion ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν)] [IsIntegral Z]
    [Z.Over (Spec (CommRingCat.of K))] (A : SplitNodeChart ρ) (p : Z ⟶ N) [Etale p]
    (q : Z ⟶ Spec (CommRingCat.of A.chartRing)) (hpq : p ≫ ν = q ≫ A.toCurve)
    (hZ : p ≫ ν ≫ ρ = Z ↘ Spec (CommRingCat.of K)) (z : Z) (U₀ : D.Opens)
    (t₀ : SheafOfModules.free (R := D.ringCatSheaf.over U₀) PUnit ≅ ω.over U₀)
    (hz : ν (p z) ∈ U₀) (W : N.Opens) (hWs : W ≤ ν ⁻¹ᵁ ρ.smoothLocus) (hWU : W ≤ ν ⁻¹ᵁ U₀)
    (hζ : genericPoint Z ∈ p ⁻¹ᵁ W) (b r : Γ(N, W))
    (he : ∀ x : (ν ⁻¹ᵁ ρ.smoothLocus).toScheme,
      ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν) x ∈ ρ.smoothLocus)
    (hr : (Φ.iso ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν) he).hom.app ((ν ⁻¹ᵁ ρ.smoothLocus).ι ⁻¹ᵁ W)
        (((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν).pullbackSectionsLE ω U₀
          ((ν ⁻¹ᵁ ρ.smoothLocus).ι ⁻¹ᵁ W) (fun _ hx => hWU hx)
          (trivializationGenerator ω t₀)) =
      (ν ⁻¹ᵁ ρ.smoothLocus).ι.app W r •
        (schemeDifferentialPair (((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν) ≫ ρ)).2.d
          ((ν ⁻¹ᵁ ρ.smoothLocus).ι.app W b))
    (j : Fin 2) (x : Γ(Z, ⊤))
    (hx : x = q.appTop ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv
      (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X j)))))
    (hx0 : Z.presheaf.germ ⊤ (genericPoint Z) trivial x ≠ 0) :
    ∃ c : Z.presheaf.stalk z, IsUnit c ∧
      ((Z.presheaf.germ ⊤ (genericPoint Z) trivial x : Z.functionField) *
          Z.presheaf.germ (p ⁻¹ᵁ W) (genericPoint Z) hζ (p.app W r)) •
        KaehlerDifferential.D K Z.functionField
          (Z.presheaf.germ (p ⁻¹ᵁ W) (genericPoint Z) hζ (p.app W b)) =
      algebraMap (Z.presheaf.stalk z) Z.functionField c •
        KaehlerDifferential.D K Z.functionField
          (Z.presheaf.germ ⊤ (genericPoint Z) trivial x) := by
  let T := CommRingCat.of A.chartRing
  let Us : N.Opens := ν ⁻¹ᵁ ρ.smoothLocus
  let s := trivializationGenerator ω t₀
  let VT : (Spec T).Opens := A.toCurve ⁻¹ᵁ U₀
  obtain ⟨m, hm, hpole⟩ := Φ.node_basis A
  -- the basis section of `ω` is a unit multiple of the basis section of the chart
  obtain ⟨c, hc, -⟩ := hm VT (A.toCurve.pullbackSectionsLE ω U₀ VT le_rfl s)
  obtain ⟨c', hc', -⟩ := existsUnique_smul_pullbackSectionsLE_trivializationGenerator A.toCurve ω
    t₀ (le_refl VT) (((Scheme.Modules.pullback A.toCurve).obj ω).presheaf.map
      (homOfLE (le_top : VT ≤ ⊤)).op m)
  have hcc : c' * c = 1 := by
    refine (hm VT (((Scheme.Modules.pullback A.toCurve).obj ω).presheaf.map
      (homOfLE (le_top : VT ≤ ⊤)).op m)).unique ?_ (one_smul _ _).symm
    rw [mul_smul, ← hc]
    exact hc'
  have hzV : z ∈ q ⁻¹ᵁ VT := by
    change (q ≫ A.toCurve) z ∈ U₀
    rw [← hpq]
    exact hz
  have hζV : genericPoint Z ∈ q ⁻¹ᵁ VT :=
    (genericPoint_specializes z).mem_open (q ⁻¹ᵁ VT).isOpen hzV
  -- the open part of `Z` on which everything is defined
  let W' : Z.Opens := (p ⁻¹ᵁ W ⊓ q ⁻¹ᵁ VT) ⊓ Z.basicOpen x
  have hζx : genericPoint Z ∈ Z.basicOpen x := by
    rw [Scheme.mem_basicOpen_top]
    exact (isUnit_iff_ne_zero (G₀ := Z.functionField)).mpr hx0
  have hζW' : genericPoint Z ∈ W' := ⟨⟨hζ, hζV⟩, hζx⟩
  let inc := W'.ι
  let ζ' : W'.toScheme := ⟨genericPoint Z, hζW'⟩
  have hζ' : ζ' ∈ (⊤ : W'.toScheme.Opens) := Set.mem_univ ζ'
  have hrange : Set.range (inc ≫ p) ⊆ Set.range Us.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact hWs y.2.1.1
  let gN : W'.toScheme ⟶ Us.toScheme := IsOpenImmersion.lift Us.ι (inc ≫ p) hrange
  have hgN : gN ≫ Us.ι = inc ≫ p := IsOpenImmersion.lift_fac _ _ _
  have hgNe : Etale gN := by
    have : Etale (gN ≫ Us.ι) := by rw [hgN]; infer_instance
    exact Etale.of_comp gN Us.ι
  let eN : Us.toScheme ⟶ D := Us.ι ≫ ν
  let e' : W'.toScheme ⟶ D := gN ≫ eN
  have he' : ∀ y : W'.toScheme, e' y ∈ ρ.smoothLocus := fun y => he (gN y)
  have hT : (inc ≫ q) ≫ A.toCurve = e' := by
    change _ = gN ≫ Us.ι ≫ ν
    rw [Category.assoc, ← hpq, ← Category.assoc, ← hgN, Category.assoc]
  have hU : (⊤ : W'.toScheme.Opens) ≤ e' ⁻¹ᵁ U₀ := by
    intro y _
    rw [← hT]
    exact y.2.1.2
  have hgW : (⊤ : W'.toScheme.Opens) ≤ gN ⁻¹ᵁ (Us.ι ⁻¹ᵁ W) := by
    intro y _
    change (gN ≫ Us.ι) y ∈ W
    rw [hgN]
    exact y.2.1.1
  have hpW : (⊤ : W'.toScheme.Opens) ≤ inc ⁻¹ᵁ (p ⁻¹ᵁ W) := fun y _ => y.2.1.1
  have hqV : (⊤ : W'.toScheme.Opens) ≤ inc ⁻¹ᵁ (q ⁻¹ᵁ VT) := fun y _ => y.2.1.2
  have hqV' : (⊤ : W'.toScheme.Opens) ≤ (inc ≫ q) ⁻¹ᵁ VT := hqV
  -- the two descriptions of the basis section
  have hnat := Φ.natural eN he e' he' gN rfl U₀ (Us.ι ⁻¹ᵁ W) (fun _ hx => hWU hx) ⊤ hgW hU s
  have hgρ : gN ≫ eN ≫ ρ = e' ≫ ρ := (Category.assoc gN eN ρ).symm
  let cot := schemeDifferentialCotangentMap gN (eN ≫ ρ) hgρ
  let db := (schemeDifferentialPair (eN ≫ ρ)).2.d (Us.ι.app W b)
  have hsec : gN.pullbackSectionsLE (schemeDifferentialPair (eN ≫ ρ)).1 (Us.ι ⁻¹ᵁ W) ⊤ hgW
      (Us.ι.app W r • db) = gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW (Us.ι.app W r) •
        gN.pullbackSectionsLE (schemeDifferentialPair (eN ≫ ρ)).1 (Us.ι ⁻¹ᵁ W) ⊤ hgW db :=
    map_smulₛₗ _ _ _
  have hcd : cot.app ⊤ (gN.pullbackSectionsLE (schemeDifferentialPair (eN ≫ ρ)).1
      (Us.ι ⁻¹ᵁ W) ⊤ hgW db) = (schemeDifferentialPair (e' ≫ ρ)).2.d
        (gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW (Us.ι.app W b)) :=
    schemeDifferentialCotangentMap_pullbackSectionsLE_d gN (eN ≫ ρ) hgρ (Us.ι ⁻¹ᵁ W) ⊤ hgW _
  have hnat' : (Φ.iso e' he').hom.app ⊤ (e'.pullbackSectionsLE ω U₀ ⊤ hU s) =
      gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW (Us.ι.app W r) • (schemeDifferentialPair (e' ≫ ρ)).2.d
        (gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW (Us.ι.app W b)) :=
    hnat.trans ((congrArg (fun z => cot.app ⊤ (gN.pullbackSectionsLE _ (Us.ι ⁻¹ᵁ W) ⊤ hgW z))
      hr).trans ((congrArg (cot.app ⊤) hsec).trans ((Scheme.Modules.Hom.app_smul cot _ _).trans
        (congrArg (fun z => gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW (Us.ι.app W r) • z) hcd))))
  let x' : Γ(W'.toScheme, ⊤) := inc.appTop x
  have hx'u : IsUnit x' := by
    refine RingedSpace.isUnit_of_isUnit_germ W'.toScheme.toRingedSpace ⊤ x' fun y _ => ?_
    have h : y ∈ W'.toScheme.basicOpen x' := by
      change y ∈ W'.toScheme.basicOpen (inc.app ⊤ x)
      rw [← Scheme.preimage_basicOpen]
      exact y.2.2
    rwa [Scheme.mem_basicOpen_top] at h
  have hpo := hpole e' he' (inc ≫ q) hT j x' (congrArg (fun t => inc.appTop t) hx) hx'u U₀ VT le_rfl ⊤ hqV' hU s c hc
  rw [hnat'] at hpo
  -- evaluate in the differentials of the function field
  obtain ⟨χ, hχ⟩ := exists_open_stalk_retraction W' ζ'
  let χ' : W'.toScheme.presheaf.stalk ζ' →+* Z.functionField := χ
  have hχ' : ∀ (U : Z.Opens) (h : (⊤ : W'.toScheme.Opens) ≤ inc ⁻¹ᵁ U) (a : Γ(Z, U)),
      χ' (W'.toScheme.presheaf.germ ⊤ ζ' hζ' (inc.appLE U ⊤ h a)) =
        Z.presheaf.germ U (genericPoint Z) (h hζ') a := fun U h a => hχ U ⊤ h hζ' a
  have hχK : ∀ k : K, χ' (W'.toScheme.presheaf.germ ⊤ ζ' hζ'
      ((e' ≫ ρ).appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv k))) =
        algebraMap K Z.functionField k := by
    intro k
    have h : e' ≫ ρ = inc ≫ (Z ↘ Spec (CommRingCat.of K)) := by
      rw [← hZ, ← hT, Category.assoc, Category.assoc, ← Category.assoc q, ← hpq, Category.assoc]
    have hcongr : ∀ (f g : W'.toScheme ⟶ Z) (_ : f = g) (hf : ⊤ ≤ f ⁻¹ᵁ (⊤ : Z.Opens))
        (hg : ⊤ ≤ g ⁻¹ᵁ (⊤ : Z.Opens)), f.appLE ⊤ ⊤ hf = g.appLE ⊤ ⊤ hg := by
      rintro f _ rfl _ _
      rfl
    have happ : inc.appTop = inc.appLE ⊤ ⊤ (by simp) := by
      show inc.app ⊤ = inc.appLE ⊤ ⊤ (by simp)
      rw [Scheme.Hom.app_eq_appLE]
      exact hcongr _ _ rfl _ _
    rw [h, Scheme.Hom.comp_appTop, happ, ConcreteCategory.comp_apply,
      hχ' ⊤ (by simp) ((Z ↘ Spec (CommRingCat.of K)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv k))]
    change (ConcreteCategory.hom (Z.presheaf.germ ⊤ (genericPoint Z) _))
      ((ConcreteCategory.hom (Scheme.Hom.appTop (Z ↘ Spec (CommRingCat.of K))))
        ((ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv) k)) =
      (Scheme.baseRingToFunctionField K Z) k
    rw [Scheme.baseRingToFunctionField_eq_comp_appLE K Z ⊤,
      show (Z ↘ Spec (CommRingCat.of K)).appTop =
        (Z ↘ Spec (CommRingCat.of K)).app ⊤ from rfl,
      Scheme.Hom.app_eq_appLE (f := Z ↘ Spec (CommRingCat.of K)) (U := ⊤)]
    simp only [Scheme.Hom.appLE, TopCat.Presheaf.germ_res_apply]
    rfl
  obtain ⟨δ, hδs, hδd⟩ := exists_differential_section_value (e' ≫ ρ) ζ' χ' hχK ⊤ hζ'
  have hNa : ∀ a : Γ(N, W), χ' (W'.toScheme.presheaf.germ ⊤ ζ' hζ'
      (gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW (Us.ι.app W a))) =
        Z.presheaf.germ (p ⁻¹ᵁ W) (genericPoint Z) hζ (p.app W a) := by
    intro a
    have hcongr : ∀ (f g : W'.toScheme ⟶ N) (_ : f = g) (hf : ⊤ ≤ f ⁻¹ᵁ W) (hg : ⊤ ≤ g ⁻¹ᵁ W),
        f.appLE W ⊤ hf = g.appLE W ⊤ hg := by
      rintro f _ rfl _ _
      rfl
    have h : Us.ι.app W ≫ gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW =
        p.app W ≫ inc.appLE (p ⁻¹ᵁ W) ⊤ hpW := by
      rw [← Scheme.Hom.comp_appLE, ← Scheme.Hom.comp_appLE]
      exact hcongr _ _ hgN _ _
    have h2 : gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW (Us.ι.app W a) =
        (p.app W ≫ inc.appLE (p ⁻¹ᵁ W) ⊤ hpW) a := by
      show (Us.ι.app W ≫ gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW) a = _
      rw [h]
    rw [h2, ConcreteCategory.comp_apply, hχ']
  have hxa : ∀ i : (⊤ : W'.toScheme.Opens) ⟶ ⊤, χ' (W'.toScheme.presheaf.germ ⊤ ζ' hζ'
      (W'.toScheme.presheaf.map i.op x')) = Z.presheaf.germ ⊤ (genericPoint Z) trivial x := by
    intro i
    rw [TopCat.Presheaf.germ_res_apply]
    have h : x' = inc.appLE ⊤ ⊤ (by simp) x := congr($(Scheme.Hom.app_eq_appLE inc (U := ⊤)) x)
    rw [h, hχ']
  have hca : χ' (W'.toScheme.presheaf.germ ⊤ ζ' hζ' ((inc ≫ q).appLE VT ⊤ hqV' c)) =
      Z.presheaf.germ (q ⁻¹ᵁ VT) (genericPoint Z) hζV (q.app VT c) := by
    rw [Scheme.Hom.comp_appLE, ConcreteCategory.comp_apply, hχ']
  have hfin := congrArg δ hpo
  refine ⟨(-1) ^ (j : ℕ) * Z.presheaf.germ (q ⁻¹ᵁ VT) z hzV (q.app VT c), ?_, ?_⟩
  · refine (isUnit_one.neg.pow _).mul ?_
    have hcu : IsUnit c := IsUnit.of_mul_eq_one c' (by rw [mul_comm, hcc])
    exact (hcu.map (q.app VT).hom).map (Z.presheaf.germ (q ⁻¹ᵁ VT) z hzV).hom
  · have : Nonempty (q ⁻¹ᵁ VT : Z.Opens) := ⟨⟨z, hzV⟩⟩
    have hcK : algebraMap (Z.presheaf.stalk z) Z.functionField
        (Z.presheaf.germ (q ⁻¹ᵁ VT) z hzV (q.app VT c)) =
          Z.presheaf.germ (q ⁻¹ᵁ VT) (genericPoint Z) hζV (q.app VT c) := by
      rw [Scheme.algebraMap_germ_eq_germToFunctionField]
    rw [map_mul, map_pow, map_neg, map_one, hcK]
    let r' : Γ(W'.toScheme, ⊤) := gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW (Us.ι.app W r)
    let b' : Γ(W'.toScheme, ⊤) := gN.appLE (Us.ι ⁻¹ᵁ W) ⊤ hgW (Us.ι.app W b)
    let c'' : Γ(W'.toScheme, ⊤) := (inc ≫ q).appLE VT ⊤ hqV' c
    let x'' : Γ(W'.toScheme, ⊤) := W'.toScheme.presheaf.map (homOfLE (le_top : ⊤ ≤ ⊤)).op x'
    let γ : Γ(W'.toScheme, ⊤) → Z.functionField := fun a =>
      χ' (W'.toScheme.presheaf.germ ⊤ ζ' hζ' a)
    let Dp := (schemeDifferentialPair (e' ≫ ρ)).2.d (X := op ⊤)
    have h₁ : δ (x'' • (r' • Dp b')) = γ x'' • γ r' • KaehlerDifferential.D K _ (γ b') :=
      (hδs x'' (r' • Dp b')).trans (congrArg (fun y => γ x'' • y)
        ((hδs r' (Dp b')).trans (congrArg (fun y => γ r' • y) (hδd b'))))
    have h₂ : δ (((-1) ^ (j : ℕ) * c'') • Dp x'') =
        γ ((-1) ^ (j : ℕ) * c'') • KaehlerDifferential.D K _ (γ x'') :=
      (hδs _ (Dp x'')).trans (congrArg (fun y => γ ((-1) ^ (j : ℕ) * c'') • y) (hδd x''))
    have h₃ := h₁.symm.trans (hfin.trans h₂)
    have e₁ : γ x'' = Z.presheaf.germ ⊤ (genericPoint Z) trivial x := hxa _
    have e₂ : γ r' = Z.presheaf.germ (p ⁻¹ᵁ W) (genericPoint Z) hζ (p.app W r) := hNa r
    have e₃ : γ b' = Z.presheaf.germ (p ⁻¹ᵁ W) (genericPoint Z) hζ (p.app W b) := hNa b
    have e₄ : γ ((-1) ^ (j : ℕ) * c'') = (-1) ^ (j : ℕ) *
        Z.presheaf.germ (q ⁻¹ᵁ VT) (genericPoint Z) hζV (q.app VT c) := by
      change χ' (W'.toScheme.presheaf.germ ⊤ ζ' hζ' ((-1) ^ (j : ℕ) * c'')) = _
      rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one]
      exact congrArg (fun y => (-1) ^ (j : ℕ) * y) hca
    rw [e₁, e₂, e₃, e₄, smul_smul] at h₃
    exact h₃

end HodgeAtoms
