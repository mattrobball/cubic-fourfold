module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.bihomogeneous_caps.unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_dimension
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_iso
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_unit
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Oka.AlgebraicGeometry.ProjectiveSpace.Twist
import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.Data.Finsupp.Weight


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Master cutting lemma: for any scheme `X` locally of finite type over `Spec ℂ` with compact
underlying space and morphisms `q₁, q₂ : X ⟶ P5_std` over `Spec ℂ`, any point
`x ∈ pointsOfDimension X (d + 1)`, and any bihomogeneous polynomial `Q` of bidegree `(a, b)` that
does not vanish identically on `W = cycleComponent X x`, capping `[V(x)]_{d+1}` with
`a • c₁(q₁^* 𝒪(1)) + b • c₁(q₂^* 𝒪(1))` equals `cycleClass (ι_* γQ)` where `γQ` has coefficient
`W.ord (germToFunctionField (evalQ r s)) w` at every point `w ∈ (ι ≫ q₁)⁻¹(U_r) ∩ (ι ≫ q₂)⁻¹(U_s)`. -/
lemma chernCap_bihomogeneous_poly
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    [X.Over (Spec (CommRingCat.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of ℂ))]
    (q₁ q₂ : X ⟶ (standardProjectiveO1 5).1.left)
    (hq₁ : q₁ ≫ (standardProjectiveO1 5).1.hom = (X ↘ Spec (CommRingCat.of ℂ)))
    (hq₂ : q₂ ≫ (standardProjectiveO1 5).1.hom = (X ↘ Spec (CommRingCat.of ℂ)))
    {d : ℤ} {x : X} (hx : x ∈ pointsOfDimension X (d + 1))
    (a b : ℕ) (Q : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ)
    (hBihom : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u v : Fin 6 → A) (α β : A),
      MvPolynomial.aeval (Sum.elim (fun i => α * u i) (fun k => β * v k)) Q =
        α ^ a * β ^ b * MvPolynomial.aeval (Sum.elim u v) Q) :
    let O1 := (standardProjectiveO1 5).2
    let L₁ : InvertibleSheaf X := (InvertibleSheaf.pullback q₁).obj O1
    let L₂ : InvertibleSheaf X := (InvertibleSheaf.pullback q₂).obj O1
    let W := cycleComponent X x
    let ι : W ⟶ X := cycleComponentι X x
    let p₁ : W ⟶ (standardProjectiveO1 5).1.left := ι ≫ q₁
    let p₂ : W ⟶ (standardProjectiveO1 5).1.left := ι ≫ q₂
    let Uchart : Fin 6 → Fin 6 → W.Opens := fun r s =>
      p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓ p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s
    let algW (O : W.Opens) : Algebra ℂ Γ(W, O) :=
      ((W.presheaf.map (homOfLE le_top : O ⟶ ⊤).op).hom.comp
        (((ι ≫ (X ↘ Spec (CommRingCat.of ℂ))).app ⊤).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra
    let evalQ (r s : Fin 6) : Γ(W, Uchart r s) :=
      letI := algW (Uchart r s)
      let xC : Fin 6 → Γ(W, Uchart r s) := fun i =>
        W.presheaf.map (homOfLE inf_le_left).op
          (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i))
      let yC : Fin 6 → Γ(W, Uchart r s) := fun k =>
        W.presheaf.map (homOfLE inf_le_right).op
          (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k))
      MvPolynomial.aeval (Sum.elim xC yC) Q
    (∃ (r₀ s₀ : Fin 6), Nonempty (Uchart r₀ s₀) ∧ evalQ r₀ s₀ ≠ 0) →
    ∃ (γQ : cyclesOfDimension W d),
      (∀ (r s : Fin 6) (w : W) (hw : w ∈ Uchart r s),
        haveI : Nonempty (Uchart r s) := ⟨⟨w, hw⟩⟩
        (γQ : AlgebraicCycle W ℤ) w = W.ord (W.germToFunctionField (Uchart r s) (evalQ r s)) w) ∧
      (haveI := L₁.property
       haveI := L₂.property
       a • HodgeAtoms.Chow.ChowGroup.chernCap ℂ L₁.obj (n := d)
             (cycleClass ⟨Function.locallyFinsuppWithin.single x 1,
               HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩) +
         b • HodgeAtoms.Chow.ChowGroup.chernCap ℂ L₂.obj (n := d)
               (cycleClass ⟨Function.locallyFinsuppWithin.single x 1,
                 HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩) =
         cycleClass (cyclesPushforward ι γQ)) := by
  classical
  intro O1 L₁ L₂ W ι p₁ p₂ Uchart algW evalQ ⟨r₀, s₀, hne₀, hQ₀⟩
  haveI := L₁.property
  haveI := L₂.property
  haveI : Nonempty (Uchart r₀ s₀) := hne₀
  haveI : Nonempty (p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀ : W.Opens) :=
    ⟨⟨hne₀.some.1, hne₀.some.2.1⟩⟩
  haveI : Nonempty (p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀ : W.Opens) :=
    ⟨⟨hne₀.some.1, hne₀.some.2.2⟩⟩
  have hDense₁ : Dense ((p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀ : W.Opens) : Set W) :=
    (p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀).isOpen.dense ⟨hne₀.some.1, hne₀.some.2.1⟩
  have hDense₂ : Dense ((p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀ : W.Opens) : Set W) :=
    (p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀).isOpen.dense ⟨hne₀.some.1, hne₀.some.2.2⟩
  -- Pull back O1 chart trivializations along `p₁` and `p₂`, then transport across `pullbackComp`.
  obtain ⟨t₁, u₁, ht₁⟩ := proj_o1_pullback_chart_trivs p₁
  obtain ⟨t₂, u₂, ht₂⟩ := proj_o1_pullback_chart_trivs p₂
  let M₁ : W.Modules := (Scheme.Modules.pullback ι).obj L₁.obj
  let M₂ : W.Modules := (Scheme.Modules.pullback ι).obj L₂.obj
  let e₁ : (Scheme.Modules.pullback p₁).obj O1.obj ≅ M₁ :=
    (Scheme.Modules.pullbackComp ι q₁).symm.app O1.obj
  let e₂ : (Scheme.Modules.pullback p₂).obj O1.obj ≅ M₂ :=
    (Scheme.Modules.pullbackComp ι q₂).symm.app O1.obj
  -- Directly define `d₁, d₂` via `t₁ r₀, t₂ s₀` on `(pullback p₁) O1` and `(pullback p₂) O1`,
  -- then compare with `M₁, M₂` via `chernCap_iso`!
  let c₁ : W.functionFieldˣ :=
    Units.map (W.germToFunctionField (p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀)).hom (u₁ r₀) *
      Scheme.Modules.trivializationGeneratorRationalUnit _ (t₁ r₀) hDense₁ (t₁ r₀)
  let c₂ : W.functionFieldˣ :=
    Units.map (W.germToFunctionField (p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀)).hom (u₂ s₀) *
      Scheme.Modules.trivializationGeneratorRationalUnit _ (t₂ s₀) hDense₂ (t₂ s₀)
  have hf₀_ne : W.germToFunctionField (Uchart r₀ s₀) (evalQ r₀ s₀) ≠ 0 := by
    intro h0
    exact hQ₀ (W.germToFunctionField_injective (Uchart r₀ s₀) (by rw [h0, map_zero]))
  let f₀ : W.functionFieldˣ := Units.mk0 _ hf₀_ne
  let : W.Over (Spec (CommRingCat.of ℂ)) := ⟨ι ≫ (X ↘ Spec (CommRingCat.of ℂ))⟩
  have : ι.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (W ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (ι ≫ (X ↘ Spec (CommRingCat.of ℂ))))
  have : IsLocallyNoetherian W := HodgeAtoms.Chow.isLocallyNoetherian_cycleComponent x
  let d₁ : cyclesOfDimension W d :=
    ⟨HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback p₁).obj O1.obj) (t₁ r₀) hDense₁,
      HodgeAtoms.Chow.rationalSectionDivisor_mem_cyclesOfDimension ℂ _ (t₁ r₀) hDense₁
        (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hx)⟩
  let d₂ : cyclesOfDimension W d :=
    ⟨HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback p₂).obj O1.obj) (t₂ s₀) hDense₂,
      HodgeAtoms.Chow.rationalSectionDivisor_mem_cyclesOfDimension ℂ _ (t₂ s₀) hDense₂
        (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hx)⟩
  let fAdj : W.functionFieldˣ := f₀ * c₁ ^ a * c₂ ^ b
  obtain ⟨Vf, tf, hVf, htf⟩ := HodgeAtoms.Chow.exists_rationalSectionDivisor_unit_eq_div fAdj
  let dF : cyclesOfDimension W d :=
    ⟨AlgebraicCycle.div fAdj,
      htf.2 ▸ HodgeAtoms.Chow.rationalSectionDivisor_mem_cyclesOfDimension ℂ _ tf hVf
        (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hx)⟩
  let γQ : cyclesOfDimension W d := a • d₁ + b • d₂ + dF
  refine ⟨γQ, ?_, ?_⟩
  · -- Evaluate `γQ` at any `w ∈ Uchart r s` using `xDiv_mul_xDiv` and `hBihom`.
    intro r s w hw
    have : Nonempty (Uchart r s) := ⟨⟨w, hw⟩⟩
    have : Nonempty (p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r : W.Opens) := ⟨⟨w, hw.1⟩⟩
    have : Nonempty (p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s : W.Opens) := ⟨⟨w, hw.2⟩⟩
    have : Nonempty (Uchart r s ⊓ Uchart r₀ s₀ : W.Opens) :=
      Opens.nonempty_coeSort.mpr
        (((Uchart r₀ s₀).isOpen.dense (Opens.nonempty_coeSort.mp hne₀)).inter_open_nonempty
          (Uchart r s) (Uchart r s).isOpen ⟨w, hw⟩)
    change a * (HodgeAtoms.Chow.rationalSectionDivisor _ (t₁ r₀) hDense₁ w) +
        b * (HodgeAtoms.Chow.rationalSectionDivisor _ (t₂ s₀) hDense₂ w) +
        (AlgebraicCycle.div fAdj) w = _
    rw [HodgeAtoms.Chow.rationalSectionDivisor_apply _ (t₁ r₀) hDense₁ (t₁ r) hw.1,
      HodgeAtoms.Chow.rationalSectionDivisor_apply _ (t₂ s₀) hDense₂ (t₂ s) hw.2,
      AlgebraicCycle.div_apply]
    let αF : W.functionField := W.germToFunctionField (p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀)
      (p₁.app (ProjectiveSpace.U 5 ℂ r₀) (ProjectiveSpace.xDiv r₀ r))
    let βF : W.functionField := W.germToFunctionField (p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀)
      (p₂.app (ProjectiveSpace.U 5 ℂ s₀) (ProjectiveSpace.xDiv s₀ s))
    have hα_eq : W.germToFunctionField (p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r) (u₁ r : Γ(W, _)) *
        (Scheme.Modules.trivializationGeneratorRationalUnit _ (t₁ r₀) hDense₁ (t₁ r) :
          W.functionField) = αF * (c₁ : W.functionField) := by
      have h := ht₁ r₀ r hDense₁
      dsimp only [c₁, αF]
      rw [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, ← mul_assoc]
      exact h
    have hβ_eq : W.germToFunctionField (p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) (u₂ s : Γ(W, _)) *
        (Scheme.Modules.trivializationGeneratorRationalUnit _ (t₂ s₀) hDense₂ (t₂ s) :
          W.functionField) = βF * (c₂ : W.functionField) := by
      have h := ht₂ s₀ s hDense₂
      dsimp only [c₂, βF]
      rw [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, ← mul_assoc]
      exact h
    have hu1_ne : W.germToFunctionField (p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r) (u₁ r : Γ(W, _)) ≠ 0 :=
      ((u₁ r).isUnit.map (W.germToFunctionField _).hom).ne_zero
    have hu2_ne : W.germToFunctionField (p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) (u₂ s : Γ(W, _)) ≠ 0 :=
      ((u₂ s).isUnit.map (W.germToFunctionField _).hom).ne_zero
    have hα_ne : αF ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hα_eq
      exact mul_ne_zero hu1_ne (Units.ne_zero _) hα_eq
    have hβ_ne : βF ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hβ_eq
      exact mul_ne_zero hu2_ne (Units.ne_zero _) hβ_eq
    have hOrdU1 : W.ord (W.germToFunctionField (p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r) (u₁ r : Γ(W, _))) w = 0 :=
      Scheme.ord_of_isUnit (u₁ r).isUnit hw.1
    have hOrdU2 : W.ord (W.germToFunctionField (p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) (u₂ s : Γ(W, _))) w = 0 :=
      Scheme.ord_of_isUnit (u₂ s).isUnit hw.2
    have hOrdT1 : W.ord (Scheme.Modules.trivializationGeneratorRationalUnit _ (t₁ r₀) hDense₁ (t₁ r) :
        W.functionField) w = W.ord αF w + W.ord (c₁ : W.functionField) w := by
      have h := congrArg (fun z => W.ord z w) hα_eq
      rw [Scheme.ord_mul hu1_ne (Units.ne_zero _), hOrdU1, zero_add,
        Scheme.ord_mul hα_ne (Units.ne_zero c₁)] at h
      exact h
    have hOrdT2 : W.ord (Scheme.Modules.trivializationGeneratorRationalUnit _ (t₂ s₀) hDense₂ (t₂ s) :
        W.functionField) w = W.ord βF w + W.ord (c₂ : W.functionField) w := by
      have h := congrArg (fun z => W.ord z w) hβ_eq
      rw [Scheme.ord_mul hu2_ne (Units.ne_zero _), hOrdU2, zero_add,
        Scheme.ord_mul hβ_ne (Units.ne_zero c₂)] at h
      exact h
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      Scheme.ord_inv, Scheme.ord_inv, hOrdT1, hOrdT2]
    -- Show in `W.functionField` that `f₀ = αF ^ a * βF ^ b * germToFunctionField (evalQ r s)`.
    have hFuncRel : (f₀ : W.functionField) =
        αF ^ a * βF ^ b * W.germToFunctionField (Uchart r s) (evalQ r s) := by
      let O := Uchart r s ⊓ Uchart r₀ s₀
      letI := algW O
      letI := algW (Uchart r s)
      letI := algW (Uchart r₀ s₀)
      let resL : Γ(W, Uchart r s) →ₐ[ℂ] Γ(W, O) :=
        { toRingHom := (W.presheaf.map (homOfLE inf_le_left : O ⟶ Uchart r s).op).hom
          commutes' := fun c => by
            change W.presheaf.map (homOfLE inf_le_left).op (W.presheaf.map (homOfLE le_top).op _) =
              W.presheaf.map (homOfLE le_top).op _
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl }
      let resR : Γ(W, Uchart r₀ s₀) →ₐ[ℂ] Γ(W, O) :=
        { toRingHom := (W.presheaf.map (homOfLE inf_le_right : O ⟶ Uchart r₀ s₀).op).hom
          commutes' := fun c => by
            change W.presheaf.map (homOfLE inf_le_right).op (W.presheaf.map (homOfLE le_top).op _) =
              W.presheaf.map (homOfLE le_top).op _
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl }
      let αO : Γ(W, O) := W.presheaf.map (homOfLE (inf_le_right.trans inf_le_left) :
        O ⟶ p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀).op
        (p₁.app (ProjectiveSpace.U 5 ℂ r₀) (ProjectiveSpace.xDiv r₀ r))
      let βO : Γ(W, O) := W.presheaf.map (homOfLE (inf_le_right.trans inf_le_right) :
        O ⟶ p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀).op
        (p₂.app (ProjectiveSpace.U 5 ℂ s₀) (ProjectiveSpace.xDiv s₀ s))
      have hRelO : resR (evalQ r₀ s₀) = αO ^ a * βO ^ b * resL (evalQ r s) := by
        dsimp only [evalQ]
        have hCompAlg : ∀ {A₁ : Type} [CommRing A₁] [Algebra ℂ A₁]
            (g : A₁ →ₐ[ℂ] Γ(W, O)) (v : Fin 6 ⊕ Fin 6 → A₁),
            g (MvPolynomial.aeval v Q) = MvPolynomial.aeval (g ∘ v) Q := by
          intro A₁ _ _ g v
          change (g.comp (MvPolynomial.aeval v)) Q = MvPolynomial.aeval (g ∘ v) Q
          congr 1; apply MvPolynomial.algHom_ext; intro i; simp
        rw [hCompAlg resR, hCompAlg resL]
        have hxMul : ∀ i : Fin 6,
            resR (W.presheaf.map (homOfLE inf_le_left).op
                (p₁.app (ProjectiveSpace.U 5 ℂ r₀) (ProjectiveSpace.xDiv r₀ i))) =
              αO * resL (W.presheaf.map (homOfLE inf_le_left).op
                (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i))) := by
          intro i
          have hP := ProjectiveSpace.xDiv_mul_xDiv (R := ℂ) r₀ r i
            (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r) le_rfl
          have hApp := congrArg (fun g => W.presheaf.map (homOfLE (by
              intro z hz; exact ⟨hz.2.1, hz.1.1⟩) :
              O ⟶ p₁ ⁻¹ᵁ (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)).op
            (p₁.app _ g)) hP
          erw [map_mul, map_mul] at hApp
          have h1 : W.presheaf.map (homOfLE (by intro z hz; exact ⟨hz.2.1, hz.1.1⟩) :
                O ⟶ p₁ ⁻¹ᵁ (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)).op
              (p₁.app (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)
                (ProjectiveSpace.xDiv r₀ r |ₒ (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r))) = αO := by
            have hn : p₁.app (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)
                (ProjectiveSpace.xDiv r₀ r |ₒ (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)) =
                W.presheaf.map (homOfLE (Set.preimage_mono inf_le_left)).op
                  (p₁.app (ProjectiveSpace.U 5 ℂ r₀) (ProjectiveSpace.xDiv r₀ r)) :=
              congrArg (fun φ => φ (ProjectiveSpace.xDiv r₀ r))
                (p₁.c.naturality (homOfLE inf_le_left : ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r ⟶ _).op)
            rw [hn]
            change (W.presheaf.map _ ≫ W.presheaf.map _) _ = _
            erw [← Functor.map_comp]; rfl
          have h2 : W.presheaf.map (homOfLE (by intro z hz; exact ⟨hz.2.1, hz.1.1⟩) :
                O ⟶ p₁ ⁻¹ᵁ (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)).op
              (p₁.app (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)
                (ProjectiveSpace.xDiv r i |ₒ (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r))) =
              resL (W.presheaf.map (homOfLE inf_le_left).op (p₁.app _ (ProjectiveSpace.xDiv r i))) := by
            have hn : p₁.app (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)
                (ProjectiveSpace.xDiv r i |ₒ (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)) =
                W.presheaf.map (homOfLE (Set.preimage_mono inf_le_right)).op
                  (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i)) :=
              congrArg (fun φ => φ (ProjectiveSpace.xDiv r i))
                (p₁.c.naturality (homOfLE inf_le_right : ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r ⟶ _).op)
            rw [hn]
            change (W.presheaf.map _ ≫ W.presheaf.map _) _ = (W.presheaf.map _ ≫ W.presheaf.map _) _
            erw [← Functor.map_comp, ← Functor.map_comp]; rfl
          have h3 : W.presheaf.map (homOfLE (by intro z hz; exact ⟨hz.2.1, hz.1.1⟩) :
                O ⟶ p₁ ⁻¹ᵁ (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)).op
              (p₁.app (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)
                (ProjectiveSpace.xDiv r₀ i |ₒ (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r))) =
              resR (W.presheaf.map (homOfLE inf_le_left).op (p₁.app _ (ProjectiveSpace.xDiv r₀ i))) := by
            have hn : p₁.app (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)
                (ProjectiveSpace.xDiv r₀ i |ₒ (ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r)) =
                W.presheaf.map (homOfLE (Set.preimage_mono inf_le_left)).op
                  (p₁.app (ProjectiveSpace.U 5 ℂ r₀) (ProjectiveSpace.xDiv r₀ i)) :=
              congrArg (fun φ => φ (ProjectiveSpace.xDiv r₀ i))
                (p₁.c.naturality (homOfLE inf_le_left : ProjectiveSpace.U 5 ℂ r₀ ⊓ ProjectiveSpace.U 5 ℂ r ⟶ _).op)
            rw [hn]
            change (W.presheaf.map _ ≫ W.presheaf.map _) _ = (W.presheaf.map _ ≫ W.presheaf.map _) _
            erw [← Functor.map_comp, ← Functor.map_comp]; rfl
          rw [h1, h2, h3] at hApp
          exact hApp.symm
        have hyMul : ∀ k : Fin 6,
            resR (W.presheaf.map (homOfLE inf_le_right).op
                (p₂.app (ProjectiveSpace.U 5 ℂ s₀) (ProjectiveSpace.xDiv s₀ k))) =
              βO * resL (W.presheaf.map (homOfLE inf_le_right).op
                (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k))) := by
          intro k
          have hP := ProjectiveSpace.xDiv_mul_xDiv (R := ℂ) s₀ s k
            (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s) le_rfl
          have hApp := congrArg (fun g => W.presheaf.map (homOfLE (by
              intro z hz; exact ⟨hz.2.2, hz.1.2⟩) :
              O ⟶ p₂ ⁻¹ᵁ (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)).op
            (p₂.app _ g)) hP
          erw [map_mul, map_mul] at hApp
          have h1 : W.presheaf.map (homOfLE (by intro z hz; exact ⟨hz.2.2, hz.1.2⟩) :
                O ⟶ p₂ ⁻¹ᵁ (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)).op
              (p₂.app (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)
                (ProjectiveSpace.xDiv s₀ s |ₒ (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s))) = βO := by
            have hn : p₂.app (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)
                (ProjectiveSpace.xDiv s₀ s |ₒ (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)) =
                W.presheaf.map (homOfLE (Set.preimage_mono inf_le_left)).op
                  (p₂.app (ProjectiveSpace.U 5 ℂ s₀) (ProjectiveSpace.xDiv s₀ s)) :=
              congrArg (fun φ => φ (ProjectiveSpace.xDiv s₀ s))
                (p₂.c.naturality (homOfLE inf_le_left : ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s ⟶ _).op)
            rw [hn]
            change (W.presheaf.map _ ≫ W.presheaf.map _) _ = _
            erw [← Functor.map_comp]; rfl
          have h2 : W.presheaf.map (homOfLE (by intro z hz; exact ⟨hz.2.2, hz.1.2⟩) :
                O ⟶ p₂ ⁻¹ᵁ (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)).op
              (p₂.app (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)
                (ProjectiveSpace.xDiv s k |ₒ (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s))) =
              resL (W.presheaf.map (homOfLE inf_le_right).op (p₂.app _ (ProjectiveSpace.xDiv s k))) := by
            have hn : p₂.app (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)
                (ProjectiveSpace.xDiv s k |ₒ (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)) =
                W.presheaf.map (homOfLE (Set.preimage_mono inf_le_right)).op
                  (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k)) :=
              congrArg (fun φ => φ (ProjectiveSpace.xDiv s k))
                (p₂.c.naturality (homOfLE inf_le_right : ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s ⟶ _).op)
            rw [hn]
            change (W.presheaf.map _ ≫ W.presheaf.map _) _ = (W.presheaf.map _ ≫ W.presheaf.map _) _
            erw [← Functor.map_comp, ← Functor.map_comp]; rfl
          have h3 : W.presheaf.map (homOfLE (by intro z hz; exact ⟨hz.2.2, hz.1.2⟩) :
                O ⟶ p₂ ⁻¹ᵁ (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)).op
              (p₂.app (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)
                (ProjectiveSpace.xDiv s₀ k |ₒ (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s))) =
              resR (W.presheaf.map (homOfLE inf_le_right).op (p₂.app _ (ProjectiveSpace.xDiv s₀ k))) := by
            have hn : p₂.app (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)
                (ProjectiveSpace.xDiv s₀ k |ₒ (ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s)) =
                W.presheaf.map (homOfLE (Set.preimage_mono inf_le_left)).op
                  (p₂.app (ProjectiveSpace.U 5 ℂ s₀) (ProjectiveSpace.xDiv s₀ k)) :=
              congrArg (fun φ => φ (ProjectiveSpace.xDiv s₀ k))
                (p₂.c.naturality (homOfLE inf_le_left : ProjectiveSpace.U 5 ℂ s₀ ⊓ ProjectiveSpace.U 5 ℂ s ⟶ _).op)
            rw [hn]
            change (W.presheaf.map _ ≫ W.presheaf.map _) _ = (W.presheaf.map _ ≫ W.presheaf.map _) _
            erw [← Functor.map_comp, ← Functor.map_comp]; rfl
          rw [h1, h2, h3] at hApp
          exact hApp.symm
        have hCompR : (resR ∘ Sum.elim
            (fun i => W.presheaf.map (homOfLE inf_le_left).op
              (p₁.app (ProjectiveSpace.U 5 ℂ r₀) (ProjectiveSpace.xDiv r₀ i)))
            (fun k => W.presheaf.map (homOfLE inf_le_right).op
              (p₂.app (ProjectiveSpace.U 5 ℂ s₀) (ProjectiveSpace.xDiv s₀ k)))) =
            Sum.elim (fun i => αO * resL (W.presheaf.map (homOfLE inf_le_left).op
                (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i))))
              (fun k => βO * resL (W.presheaf.map (homOfLE inf_le_right).op
                (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k)))) := by
          funext z; cases z with | inl i => exact hxMul i | inr k => exact hyMul k
        have hCompL : (resL ∘ Sum.elim
            (fun i => W.presheaf.map (homOfLE inf_le_left).op
              (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i)))
            (fun k => W.presheaf.map (homOfLE inf_le_right).op
              (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k)))) =
            Sum.elim (fun i => resL (W.presheaf.map (homOfLE inf_le_left).op
                (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i))))
              (fun k => resL (W.presheaf.map (homOfLE inf_le_right).op
                (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k)))) := by
          funext z; cases z <;> rfl
        rw [hCompR, hCompL]
        exact hBihom Γ(W, O) _ _ αO βO
      have hG := congrArg (W.germToFunctionField O) hRelO
      rw [map_mul, map_mul, map_pow, map_pow] at hG
      have hGR : W.germToFunctionField O (resR (evalQ r₀ s₀)) = (f₀ : W.functionField) :=
        W.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint W) _ _
      have hGL : W.germToFunctionField O (resL (evalQ r s)) =
          W.germToFunctionField (Uchart r s) (evalQ r s) :=
        W.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint W) _ _
      have hGα : W.germToFunctionField O αO = αF :=
        W.presheaf.germ_res_apply (homOfLE (inf_le_right.trans inf_le_left)) (genericPoint W) _ _
      have hGβ : W.germToFunctionField O βO = βF :=
        W.presheaf.germ_res_apply (homOfLE (inf_le_right.trans inf_le_right)) (genericPoint W) _ _
      rw [hGR, hGL, hGα, hGβ] at hG
      exact hG
    have hQrs_ne : W.germToFunctionField (Uchart r s) (evalQ r s) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hFuncRel
      exact Units.ne_zero f₀ hFuncRel
    have hFAdj : (fAdj : W.functionField) =
        (f₀ : W.functionField) * (c₁ : W.functionField) ^ a * (c₂ : W.functionField) ^ b := by
      simp [fAdj]
    have hOrdPow : ∀ (z : W.functionField), z ≠ 0 → ∀ n : ℕ, W.ord (z ^ n) w = n * W.ord z w := by
      intro z hz n
      induction n with
      | zero => simp [Scheme.ord_one]
      | succ k ih =>
        rw [pow_succ, Scheme.ord_mul (pow_ne_zero k hz) hz, ih]
        push_cast; ring
    rw [hFAdj, Scheme.ord_mul (mul_ne_zero (Units.ne_zero f₀) (pow_ne_zero a (Units.ne_zero c₁)))
        (pow_ne_zero b (Units.ne_zero c₂)),
      Scheme.ord_mul (Units.ne_zero f₀) (pow_ne_zero a (Units.ne_zero c₁)),
      hOrdPow _ (Units.ne_zero c₁) a, hOrdPow _ (Units.ne_zero c₂) b,
      hFuncRel, Scheme.ord_mul (mul_ne_zero (pow_ne_zero a hα_ne) (pow_ne_zero b hβ_ne)) hQrs_ne,
      Scheme.ord_mul (pow_ne_zero a hα_ne) (pow_ne_zero b hβ_ne),
      hOrdPow _ hα_ne a, hOrdPow _ hβ_ne b]
    ring
  · -- Prove the Chow class equality via `Chow.rationalSectionDivisor_iso_diff` + `cyclesChernCap_eq_of_section`!
    have hEx1 := TauCeti.SheafOfModules.exists_dense_open_trivialization M₁
    have hEx2 := TauCeti.SheafOfModules.exists_dense_open_trivialization M₂
    let sM₁ := hEx1.choose_spec.2.2.some
    let hUM₁ := hEx1.choose_spec.2.1
    let sM₂ := hEx2.choose_spec.2.2.some
    let hUM₂ := hEx2.choose_spec.2.1
    obtain ⟨g₁, hg₁⟩ := Chow.rationalSectionDivisor_iso_diff M₁ ((Scheme.Modules.pullback p₁).obj O1.obj)
      e₁.symm sM₁ hUM₁ (t₁ r₀) hDense₁
    obtain ⟨g₂, hg₂⟩ := Chow.rationalSectionDivisor_iso_diff M₂ ((Scheme.Modules.pullback p₂).obj O1.obj)
      e₂.symm sM₂ hUM₂ (t₂ s₀) hDense₂
    rw [HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass, HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass,
      HodgeAtoms.Chow.cyclesChernCap_eq_of_section ℂ L₁.obj hx sM₁ hUM₁,
      HodgeAtoms.Chow.cyclesChernCap_eq_of_section ℂ L₂.obj hx sM₂ hUM₂,
      ← map_nsmul, ← map_nsmul, ← map_add, cycleClass_eq_cycleClass_iff]
    refine mem_ratEquiv_of_coe_eq_map_div ι
      (HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hx)
      (g₁ ^ a * g₂ ^ b * fAdj⁻¹) ?_
    rw [AddSubgroup.coe_sub, AddSubgroup.coe_add, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul]
    have hEqW : (a • HodgeAtoms.Chow.rationalSectionDivisor M₁ sM₁ hUM₁ +
        b • HodgeAtoms.Chow.rationalSectionDivisor M₂ sM₂ hUM₂) -
        (a • d₁.val + b • d₂.val + AlgebraicCycle.div fAdj) =
        AlgebraicCycle.div (g₁ ^ a * g₂ ^ b * fAdj⁻¹) := by
      ext w
      have hOrdPow : ∀ (z : W.functionField), z ≠ 0 → ∀ n : ℕ, W.ord (z ^ n) w = n * W.ord z w := by
        intro z hz n
        induction n with
        | zero => simp [Scheme.ord_one]
        | succ k ih =>
          rw [pow_succ, Scheme.ord_mul (pow_ne_zero k hz) hz, ih]
          push_cast; ring
      have h1 := congrArg (fun γ : AlgebraicCycle W ℤ => γ w) hg₁
      have h2 := congrArg (fun γ : AlgebraicCycle W ℤ => γ w) hg₂
      simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_add,
        Function.locallyFinsuppWithin.coe_nsmul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, AlgebraicCycle.div_apply] at h1 h2 ⊢
      have hG : ((g₁ ^ a * g₂ ^ b * fAdj⁻¹ : W.functionFieldˣ) : W.functionField) =
          (g₁ : W.functionField) ^ a * (g₂ : W.functionField) ^ b * (fAdj : W.functionField)⁻¹ := by
        simp
      rw [hG, Scheme.ord_mul (mul_ne_zero (pow_ne_zero a (Units.ne_zero g₁)) (pow_ne_zero b (Units.ne_zero g₂)))
          (inv_ne_zero (Units.ne_zero fAdj)),
        Scheme.ord_mul (pow_ne_zero a (Units.ne_zero g₁)) (pow_ne_zero b (Units.ne_zero g₂)),
        hOrdPow _ (Units.ne_zero g₁) a, hOrdPow _ (Units.ne_zero g₂) b, Scheme.ord_inv]
      change (a : ℤ) * HodgeAtoms.Chow.rationalSectionDivisor M₁ sM₁ hUM₁ w +
          (b : ℤ) * HodgeAtoms.Chow.rationalSectionDivisor M₂ sM₂ hUM₂ w -
          ((a : ℤ) * HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback p₁).obj O1.obj) (t₁ r₀) hDense₁ w +
            (b : ℤ) * HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback p₂).obj O1.obj) (t₂ s₀) hDense₂ w +
            W.ord (fAdj : W.functionField) w) = _
      rw [← h1, ← h2]
      ring
    ext y
    rw [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_add,
      Function.locallyFinsuppWithin.coe_nsmul, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    by_cases hy : y ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := hy
      change a • AlgebraicCycle.map ι height height (HodgeAtoms.Chow.rationalSectionDivisor M₁ sM₁ hUM₁) (ι w) +
          b • AlgebraicCycle.map ι height height (HodgeAtoms.Chow.rationalSectionDivisor M₂ sM₂ hUM₂) (ι w) -
          (cyclesPushforward ι γQ : AlgebraicCycle X ℤ) (ι w) =
        AlgebraicCycle.map ι height height (AlgebraicCycle.div (g₁ ^ a * g₂ ^ b * fAdj⁻¹)) (ι w)
      rw [cyclesPushforward_apply,
        AlgebraicCycle.map_height_apply_of_isClosedImmersion,
        AlgebraicCycle.map_height_apply_of_isClosedImmersion,
        AlgebraicCycle.map_height_apply_of_isClosedImmersion, ← hEqW]
      rfl
    · change a • AlgebraicCycle.map ι height height (HodgeAtoms.Chow.rationalSectionDivisor M₁ sM₁ hUM₁) y +
          b • AlgebraicCycle.map ι height height (HodgeAtoms.Chow.rationalSectionDivisor M₂ sM₂ hUM₂) y -
          (cyclesPushforward ι γQ : AlgebraicCycle X ℤ) y =
        AlgebraicCycle.map ι height height (AlgebraicCycle.div (g₁ ^ a * g₂ ^ b * fAdj⁻¹)) y
      rw [cyclesPushforward_apply_of_notMem_range _ hy,
        AlgebraicCycle.map_apply_eq_zero_of_notMem_range ι _ _ _ hy,
        AlgebraicCycle.map_apply_eq_zero_of_notMem_range ι _ _ _ hy,
        AlgebraicCycle.map_apply_eq_zero_of_notMem_range ι _ _ _ hy]
      simp

end HodgeAtoms.IncidenceChowClass
end
end
