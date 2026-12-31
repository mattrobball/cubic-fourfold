module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.rational_section_divisor_unit
import HodgeAtoms.Nodes.def.chow.first_chern_cap_closed_pushforward.rational_section_divisor_iso
import HodgeAtoms.Nodes.def.chow.ratequiv_finsum
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_dimension
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension

/-!
# The cap product with `c₁(𝒪_X)` is zero

For `X` locally of finite type over a field `k`, the cap product
`c₁(𝒪_X) ∩ - : Z_{n+1}(X) → CH_n(X)` with the first Chern class of the structure sheaf is zero:
on each integral closed subscheme the pullback of `𝒪_X` has the nowhere-vanishing section `1`,
whose divisor is zero, and the chosen section differs from it by a rational function
([Stacks, Lemma 42.25.2 (Tag 02SP)](https://stacks.math.columbia.edu/tag/02SP), the case of the
trivial module). Proof open.
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- **`c₁(𝒪_X) ∩ - = 0`.** The cap product with the first Chern class of the structure sheaf
vanishes on every `(n+1)`-cycle of a scheme locally of finite type over `k`. -/
@[blueprint "def.chow.first_chern_cap_unit"]
theorem cyclesChernCap_unit {n : ℤ} :
    cyclesChernCap k (_root_.SheafOfModules.unit X.ringCatSheaf) (n := n) = 0 := by
  classical
  let L : X.Modules := _root_.SheafOfModules.unit X.ringCatSheaf
  ext α
  have hcomponent {x : X} (hx : x ∈ pointsOfDimension X (n + 1)) :
      ∃ f : (cycleComponent X x).functionFieldˣ,
        chernCapComponent L x =
          AlgebraicCycle.map (cycleComponentι X x) height height (AlgebraicCycle.div f) ∧
        AlgebraicCycle.div f ∈ cyclesOfDimension (cycleComponent X x) n := by
    let W := cycleComponent X x
    let i := cycleComponentι X x
    let M := (Scheme.Modules.pullback i).obj L
    letI : SheafOfModules.isInvertible W M :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback i
        (_root_.SheafOfModules.unit X.ringCatSheaf)
    let e := (TauCeti.SheafOfModules.exists_dense_open_trivialization M).choose_spec.2.2.some
    let hU := (TauCeti.SheafOfModules.exists_dense_open_trivialization M).choose_spec.2.1
    let M₀ : W.Modules := _root_.SheafOfModules.unit W.ringCatSheaf
    let ψ : (Scheme.Modules.pullback (𝟙 W)).obj M ≅ M₀ :=
      (Scheme.Modules.pullbackId W).app M ≪≫ Scheme.Modules.pullbackObjUnitIso i
    obtain ⟨V₀, t₀, hV₀, _, hdiv₀⟩ :=
      exists_rationalSectionDivisor_unit_eq_div (W := W) (1 : W.functionFieldˣ)
    have hdiv1 : AlgebraicCycle.div (1 : W.functionFieldˣ) = 0 := by
      ext y
      simp [AlgebraicCycle.div_apply]
    have hdiv₀ : rationalSectionDivisor M₀ t₀ hV₀ = 0 := by
      rw [hdiv₀, hdiv1]
    obtain ⟨f, hf⟩ := exists_rationalSectionDivisor_eq_map_add_div_of_iso
      (Iso.refl W) M₀ M ψ t₀ hV₀ e hU
    have hdiv : rationalSectionDivisor M e hU = AlgebraicCycle.div f := by
      rw [hdiv₀] at hf
      simpa using hf
    let : W.Over (Spec (.of k)) := ⟨i ≫ X ↘ Spec (.of k)⟩
    have : LocallyOfFiniteType (W ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (i ≫ X ↘ Spec (.of k)))
    have hdivdim : AlgebraicCycle.div f ∈ cyclesOfDimension W n := by
      rw [← hdiv]
      exact rationalSectionDivisor_mem_cyclesOfDimension k M e hU
        (genericPoint_cycleComponent_mem_pointsOfDimension hx)
    refine ⟨f, ?_, hdivdim⟩
    unfold chernCapComponent
    change AlgebraicCycle.map i height height (rationalSectionDivisor M e hU) =
      AlgebraicCycle.map i height height (AlgebraicCycle.div f)
    rw [hdiv]
  have hcap :
      (cyclesChernCapCycle k (_root_.SheafOfModules.unit X.ringCatSheaf) α :
        cyclesOfDimension X n) ∈ RatEquiv X n := by
    let J : Type u := {x : X // (α : AlgebraicCycle X ℤ) x ≠ 0}
    let T : J → Scheme := fun j => cycleComponent X j.1
    let i : (j : J) → T j ⟶ X := fun j => cycleComponentι X j.1
    have hx (j : J) : j.1 ∈ pointsOfDimension X (n + 1) :=
      mem_cyclesOfDimension_iff.mp α.property j.2
    have hW (j : J) : genericPoint (T j) ∈ pointsOfDimension (T j) (n + 1) :=
      genericPoint_cycleComponent_mem_pointsOfDimension (hx j)
    let hdata (j : J) := hcomponent (x := j.1) (hx j)
    let r (j : J) := Classical.choose (hdata j)
    have hr (j : J) := Classical.choose_spec (hdata j)
    let a : ∀ j : J, cyclesOfDimension (T j) n := fun j =>
      (α : AlgebraicCycle X ℤ) j.1 • ⟨AlgebraicCycle.div (r j), (hr j).2⟩
    let b : ∀ j : J, cyclesOfDimension (T j) n := fun _ => 0
    have hprincipal (j : J) :
        (⟨AlgebraicCycle.div (r j), (hr j).2⟩ : cyclesOfDimension (T j) n) ∈ RatEquiv (T j) n := by
      apply mem_ratEquiv_of_coe_eq_map_div (𝟙 (T j)) (hW j) (r j)
      simp
    have hab (j : J) : a j - b j ∈ RatEquiv (T j) n := by
      have h := (RatEquiv (T j) n).zsmul_mem (hprincipal j) ((α : AlgebraicCycle X ℤ) j.1)
      simpa [a, b] using h
    have hTloc : LocallyFinite fun j : J => Set.range (i j) := by
      intro z
      obtain ⟨N, hNz, hfinite⟩ :=
        (α : AlgebraicCycle X ℤ).supportLocallyFiniteWithinDomain z (Set.mem_univ z)
      obtain ⟨O, hON, hO, hzO⟩ := mem_nhds_iff.mp hNz
      refine ⟨O, hO.mem_nhds hzO, ?_⟩
      have hpre0 :
          ((fun j : J => j.1) ⁻¹'
            (N ∩ Function.locallyFinsuppWithin.support (α : AlgebraicCycle X ℤ))).Finite := by
        apply hfinite.preimage
        intro a _ b _ hab
        exact Subtype.ext hab
      have hpre : {j : J | j.1 ∈ N ∧ (α : AlgebraicCycle X ℤ) j.1 ≠ 0}.Finite := by
        apply hpre0.subset
        intro j hj
        exact Set.mem_preimage.mpr
          ⟨hj.1, Function.mem_support.mpr hj.2⟩
      refine hpre.subset ?_
      rintro j ⟨y, hy, hyO⟩
      have hclosure : Set.range (i j) ⊆ closure {j.1} := by
        dsimp [i, T]
        change Set.range (Scheme.IdealSheafData.vanishingIdeal
          (X := X) ⟨closure {j.1}, isClosed_closure⟩).subschemeι ⊆ _
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact subset_rfl
      have hspec : j.1 ⤳ y := specializes_iff_mem_closure.mpr (hclosure hy)
      exact ⟨hON (hspec.mem_open hO hyO), j.2⟩
    have hterm (j : J) (y : X) :
        (cyclesPushforward (i j) (a j) : AlgebraicCycle X ℤ) y =
          (α : AlgebraicCycle X ℤ) j.1 *
            chernCapComponent L j.1 y := by
      change (cyclesPushforward (i j)
        (((α : AlgebraicCycle X ℤ) j.1) •
          (⟨AlgebraicCycle.div (r j), (hr j).2⟩ : cyclesOfDimension (T j) n)) :
          AlgebraicCycle X ℤ) y = _
      let p : cyclesOfDimension (T j) n := ⟨AlgebraicCycle.div (r j), (hr j).2⟩
      have hmap := map_zsmul (cyclesPushforward (i j))
        ((α : AlgebraicCycle X ℤ) j.1) p
      rw [hmap]
      change ((↑((α : AlgebraicCycle X ℤ) j.1 • cyclesPushforward (i j) p) :
        AlgebraicCycle X ℤ) y) = _
      change ((α : AlgebraicCycle X ℤ) j.1) •
        ((cyclesPushforward (i j) p : AlgebraicCycle X ℤ)) y = _
      rw [coe_cyclesPushforward, ← (hr j).1]
      simp
    have hsum (y : X) :
        ∑ᶠ j : J, (α : AlgebraicCycle X ℤ) j.1 *
            chernCapComponent L j.1 y =
          ∑ᶠ x : X, (α : AlgebraicCycle X ℤ) x *
            chernCapComponent L x y := by
      change (∑ᶠ j : {x : X // (α : AlgebraicCycle X ℤ) x ≠ 0},
          (α : AlgebraicCycle X ℤ) j.1 * chernCapComponent L j.1 y) = _
      rw [finsum_subtype_eq_finsum_cond
        (f := fun x : X => (α : AlgebraicCycle X ℤ) x *
          chernCapComponent L x y)
        (fun x => (α : AlgebraicCycle X ℤ) x ≠ 0)]
      apply finsum_congr
      intro x
      by_cases hx' : (α : AlgebraicCycle X ℤ) x ≠ 0
      · letI : Unique ((α : AlgebraicCycle X ℤ) x ≠ 0) :=
          ⟨⟨hx'⟩, fun _ => Subsingleton.elim _ _⟩
        rw [finsum_unique]
      · letI : IsEmpty ((α : AlgebraicCycle X ℤ) x ≠ 0) := ⟨hx'⟩
        rw [finsum_of_isEmpty]
        simp [not_ne_iff.mp hx']
    have hα (y : X) :
        ((cyclesChernCapCycle k L α : cyclesOfDimension X n) : AlgebraicCycle X ℤ) y =
          ∑ᶠ j : J, (cyclesPushforward (i j) (a j) : AlgebraicCycle X ℤ) y := by
      change chernCapCycle L
        (α : AlgebraicCycle X ℤ) y = _
      rw [chernCapCycle_apply, ← hsum y]
      exact finsum_congr fun j => (hterm j y).symm
    have hβ (y : X) :
        ((0 : cyclesOfDimension X n) : AlgebraicCycle X ℤ) y =
          ∑ᶠ j : J, (cyclesPushforward (i j) (b j) : AlgebraicCycle X ℤ) y := by
      simp [b]
    have hrat := locallyFiniteSum_cyclesPushforward_mem_ratEquiv T i hTloc a b hab
      (α := cyclesChernCapCycle k L α) (β := 0) hα hβ
    simpa using hrat
  exact cycleClass_eq_zero_iff.mpr hcap

end HodgeAtoms.Chow
