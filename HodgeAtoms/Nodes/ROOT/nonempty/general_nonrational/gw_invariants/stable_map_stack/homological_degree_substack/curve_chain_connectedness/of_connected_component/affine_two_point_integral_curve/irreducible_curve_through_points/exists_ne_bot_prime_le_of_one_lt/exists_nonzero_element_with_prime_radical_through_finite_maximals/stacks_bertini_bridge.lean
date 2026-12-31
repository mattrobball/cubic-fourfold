module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniUniversalDivisorGenericFibre
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmoothIrreducibleMember
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic

/-!
# Module-isolated bridge to Stacks Bertini irreducibility theorem (Tag 0G4F)

Exposes the affine Bertini generic-open theorem needed by
`exists_nonzero_element_with_prime_radical_through_finite_maximals.lean` from
`Stacks.Bertini.FamilyDivisors.Hypotheses.forGeneral_geometricallyIrreducible` (Tag 0G4F),
keeping all `StacksFrontier` imports private.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace HodgeAtoms.StacksBridge

universe u

private lemma orderIso_height_eq {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) (a : α) :
    Order.height (e a) = Order.height a := by
  have h1 : Order.height a ≤ Order.height (e a) := by
    rw [Order.height, Order.height]
    refine iSup_le fun l => ?_
    refine le_trans ?_ (le_iSup (fun l' : LTSeries β =>
      ⨆ (_ : l'.last ≤ e a), (l'.length : ℕ∞)) (l.map e e.strictMono))
    exact iSup_le fun hl => le_iSup_of_le (by simpa using e.monotone hl) (by simp)
  have h2 : Order.height (e a) ≤ Order.height a := by
    rw [Order.height, Order.height]
    refine iSup_le fun l => ?_
    refine le_trans ?_ (le_iSup (fun l' : LTSeries α =>
      ⨆ (_ : l'.last ≤ a), (l'.length : ℕ∞)) (l.map e.symm e.symm.strictMono))
    exact iSup_le fun hl => le_iSup_of_le (by simpa using e.symm.monotone hl) (by simp)
  exact le_antisymm h2 h1

private lemma irreducibleCloseds_eq_ofPrime {R : Type*} [CommRing R]
    (W : IrreducibleCloseds (PrimeSpectrum R)) :
    ∃ p : PrimeSpectrum R, W = Stacks.PrimeSpectrum.irreducibleClosedsOfPrime p := by
  obtain ⟨p, hp⟩ := QuasiSober.sober W.isIrreducible W.isClosed
  refine ⟨p, ?_⟩
  ext x
  rw [← hp, Stacks.PrimeSpectrum.coe_irreducibleClosedsOfPrime, ← PrimeSpectrum.closure_singleton]

private theorem affine_bertini_generic_open_type0_stacks
    {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] [IsDomain B]
    (t : Finset B)
    (hbase : ∀ q : PrimeSpectrum B, Ideal.span (t : Set B) ≤ q.asIdeal →
      2 ≤ Order.height q)
    (hwitness : ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, ∃ q : PrimeSpectrum B,
      q.asIdeal ∈ (Ideal.span ({b, c} : Set B)).minimalPrimes ∧
      Order.height q = 2 ∧ a ∉ q.asIdeal) :
    ∃ p : MvPolynomial {x : B // x ∈ t} ℂ,
      (∃ c : {x : B // x ∈ t} → ℂ, p.eval c ≠ 0) ∧
      ∀ c : {x : B // x ∈ t} → ℂ, p.eval c ≠ 0 →
        ∃ f : B,
          f = Finset.sum t.attach (fun x => c x • (x : B)) ∧
          f ≠ 0 ∧ f ∈ Submodule.span ℂ (t : Set B) ∧
          ∃ q : Ideal B, (Ideal.span ({f} : Set B)).minimalPrimes = {q} := by
  classical
  obtain ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, q₀, hq₀min, hq₀ht, ha₀q₀⟩ := hwitness
  let ι : Type := {x : B // x ∈ t}
  let X : Scheme.{0} := Spec (CommRingCat.of B)
  let fX : X ⟶ Spec (CommRingCat.of ℂ) := Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
  let L : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hL_inv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    Stacks.InvertibleRankOneScheme.isInvertibleModule_of_forall_exists_mem_isoUnit_over X L
      fun x => ⟨⊤, trivial, ⟨Iso.refl _⟩⟩
  let V : Type := ι → ℂ
  have hfin : Module.finrank ℂ V = Fintype.card ι := Module.finrank_pi ℂ
  let eFin : ι ≃ Fin (Module.finrank ℂ V) :=
    (Fintype.equivFin ι).trans (finCongr hfin.symm)
  let bV : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V :=
    (Pi.basisFun ℂ ι).reindex eFin
  let evalB : V →ₗ[ℂ] B := Fintype.linearCombination ℂ (fun x : ι => (x : B))
  have hbase_hom : ∀ z : ℂ,
      Stacks.Bertini.baseRingHom ℂ fX z =
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap ℂ B z) := by
    intro z
    change fX.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) = _
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ B))) z
    exact hnat.symm
  let ψ : V →ₗ[ℂ] Stacks.Bertini.globalSections ℂ fX L :=
    { toFun := fun v => (Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB v)
      map_add' := fun v w => by
        change (Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB (v + w)) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun z v => by
        have h1 : (Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB (z • v)) =
            (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap ℂ B z) *
              (Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB v) := by
          rw [map_smul, Algebra.smul_def, map_mul]
        exact h1.trans (congrArg (· * (Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB v))
          (hbase_hom z).symm) }
  let D : Stacks.Bertini.FamilyDivisors.{0, 0} :=
    { k := ℂ
      V := V
      X := X
      toBase := fX
      L := L
      isInvertible := hL_inv
      ψ := ψ
      basis := bV }
  have hdiv_ideal : ∀ w : V,
      (D.divisor w).ideal ⟨⊤, isAffineOpen_top X⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB w)} := fun w => by
    refine Stacks.AlgebraicGeometry.zeroScheme_ideal_of_trivialization X L (D.sectionOf w)
      ⟨⊤, isAffineOpen_top X⟩ (LinearEquiv.refl _ _) (D.sectionOf w) ?_
    have hid : L.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op (D.sectionOf w) =
        D.sectionOf w := by simp
    rw [hid]
    rfl
  have hdiv_set : ∀ (w : V) (p : PrimeSpectrum B),
      (p : D.X) ∈ D.divisorSet w ↔ evalB w ∈ p.asIdeal := fun w p => by
    have h1 : (p : X) ∈ (D.divisor w).supportSet ↔
        (p : X) ∈ X.zeroLocus (U := ⊤) ((D.divisor w).ideal ⟨⊤, isAffineOpen_top X⟩ : Set Γ(X, ⊤)) :=
      (D.divisor w).mem_supportSet_iff_of_mem (U := ⟨⊤, isAffineOpen_top X⟩) (by trivial)
    rw [Stacks.Bertini.FamilyDivisors.divisorSet]
    refine h1.trans ?_
    rw [hdiv_ideal w, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
    have hbo : (X.basicOpen ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB w)) : Set X) =
        (PrimeSpectrum.basicOpen (evalB w) : Set (PrimeSpectrum B)) := by
      have h := AlgebraicGeometry.basicOpen_eq_of_affine'
        (R := CommRingCat.of B) ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB w))
      have hinv : (Scheme.ΓSpecIso (CommRingCat.of B)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB w)) = evalB w :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of B)).inv_hom_id (evalB w)
      rw [hinv] at h
      exact congrArg SetLike.coe h
    have hmem : (p : X) ∈ X.basicOpen ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB w)) ↔
        p ∈ PrimeSpectrum.basicOpen (evalB w) := by
      exact Set.ext_iff.mp hbo p
    change ¬ (p : X) ∈ X.basicOpen ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB w)) ↔ _
    rw [hmem, PrimeSpectrum.mem_basicOpen, not_not]
  have hsingle : ∀ x : ι, evalB (Pi.single x 1) = (x : B) := fun x => by
    dsimp only [evalB]
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · intro hnot; exact absurd (Finset.mem_univ x) hnot
  have hcommon : ∀ p : PrimeSpectrum B,
      (p : D.X) ∈ D.commonZeroSet ↔ Ideal.span (t : Set B) ≤ p.asIdeal := fun p => by
    have hmem_iInter : (p : D.X) ∈ D.commonZeroSet ↔ ∀ w : V, (p : D.X) ∈ D.divisorSet w :=
      Set.mem_iInter
    refine hmem_iInter.trans ?_
    constructor
    · intro h
      refine Ideal.span_le.mpr fun x hx => ?_
      have hv := (hdiv_set (Pi.single ⟨x, hx⟩ 1) p).mp (h (Pi.single ⟨x, hx⟩ 1))
      simpa [hsingle] using hv
    · intro h w
      rw [hdiv_set]
      change Fintype.linearCombination ℂ (fun x : ι => (x : B)) w ∈ p.asIdeal
      rw [Fintype.linearCombination_apply]
      refine Ideal.sum_mem _ fun x _ => ?_
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (h (Ideal.subset_span x.property))
  have hLFT : LocallyOfFiniteType fX :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hGI : GeometricallyIrreducible fX :=
    TauCeti.AlgebraicGeometry.geometricallyIrreducible_Spec_of_isSepClosed
  let v₁ : V := Pi.single ⟨a₀, ha₀⟩ 1
  let v₂ : V := Pi.single ⟨b₀, hb₀⟩ 1
  let v₃ : V := Pi.single ⟨c₀, hc₀⟩ 1
  have hv₁ : evalB v₁ = a₀ := hsingle ⟨a₀, ha₀⟩
  have hv₂ : evalB v₂ = b₀ := hsingle ⟨b₀, hb₀⟩
  have hv₃ : evalB v₃ = c₀ := hsingle ⟨c₀, hc₀⟩
  let Z : IrreducibleCloseds X := Stacks.PrimeSpectrum.irreducibleClosedsOfPrime q₀
  have hZ_comp : Maximal (fun W : IrreducibleCloseds X =>
      (W : Set X) ⊆ D.divisorSet v₂ ∩ D.divisorSet v₃) Z := by
    refine ⟨?_, ?_⟩
    · intro p hp
      have hpq : q₀.asIdeal ≤ p.asIdeal := hp
      exact ⟨(hdiv_set v₂ p).mpr (by rw [hv₂]; exact hpq (hq₀min.1.2 (Ideal.subset_span (by simp)))),
        (hdiv_set v₃ p).mpr (by rw [hv₃]; exact hpq (hq₀min.1.2 (Ideal.subset_span (by simp))))⟩
    · intro W hW hZW
      obtain ⟨p, hp⟩ := irreducibleCloseds_eq_ofPrime (R := B) W
      subst hp
      have hq_in_Z : q₀ ∈ PrimeSpectrum.zeroLocus (q₀.asIdeal : Set B) := fun _ hx => hx
      have hp_in_W : p ∈ PrimeSpectrum.zeroLocus (p.asIdeal : Set B) := fun _ hx => hx
      have hp_le_q₀ : p.asIdeal ≤ q₀.asIdeal := hZW hq_in_Z
      have hbc_le_p : Ideal.span ({b₀, c₀} : Set B) ≤ p.asIdeal := by
        have hmem := hW hp_in_W
        refine Ideal.span_le.mpr ?_
        rintro x (rfl | rfl)
        · exact hv₂ ▸ (hdiv_set v₂ p).mp hmem.1
        · exact hv₃ ▸ (hdiv_set v₃ p).mp hmem.2
      have hq_le_p : q₀.asIdeal ≤ p.asIdeal := hq₀min.2 ⟨p.isPrime, hbc_le_p⟩ hp_le_q₀
      intro r hr
      exact hq_le_p.trans hr
  have hZ_not : ¬ (Z : Set X) ⊆ D.divisorSet v₁ := by
    intro hsub
    have hq_mem : (q₀ : D.X) ∈ D.divisorSet v₁ :=
      hsub (show q₀ ∈ PrimeSpectrum.zeroLocus (q₀.asIdeal : Set B) from fun _ hx => hx)
    exact ha₀q₀ (hv₁ ▸ (hdiv_set v₁ q₀).mp hq_mem)
  have hZ_codim : Stacks.codimension Z = 2 :=
    (Stacks.PrimeSpectrum.codimension_irreducibleClosedsOfPrime q₀).trans
      ((PrimeSpectrum.height_eq_orderHeight q₀).trans hq₀ht)
  have hcommon_codim : ∀ Y : IrreducibleCloseds X, (Y : Set X) ⊆ D.commonZeroSet →
      2 ≤ Stacks.codimension Y := by
    intro Y hY
    obtain ⟨p, hp⟩ := irreducibleCloseds_eq_ofPrime (R := B) Y
    subst hp
    have h1 : Stacks.codimension (Stacks.PrimeSpectrum.irreducibleClosedsOfPrime p) = Order.height p :=
      (Stacks.PrimeSpectrum.codimension_irreducibleClosedsOfPrime p).trans
        (PrimeSpectrum.height_eq_orderHeight p)
    have h2 : 2 ≤ Order.height p :=
      hbase p ((hcommon p).mp (hY (show p ∈ PrimeSpectrum.zeroLocus (p.asIdeal : Set B) from
        fun _ hx => hx)))
    exact h1 ▸ h2
  let hHyp : D.Hypotheses :=
    { locallyOfFiniteType := hLFT
      quasiCompact := inferInstance
      geometricallyIrreducible := hGI
      v₁ := v₁
      v₂ := v₂
      v₃ := v₃
      Z := Z
      Z_component := hZ_comp
      Z_not_subset := hZ_not
      Z_codimension := hZ_codim
      commonZeroSet_codimension := hcommon_codim }
  obtain ⟨U, hUne, hU⟩ := hHyp.forGeneral_geometricallyIrreducible
  obtain ⟨u₀, hu₀U⟩ := hUne
  obtain ⟨s, hsU, hu₀s⟩ : ∃ s : Γ(D.parameterBase, ⊤),
      D.parameterBase.basicOpen s ≤ U ∧ u₀ ∈ D.parameterBase.basicOpen s := by
    let hHomeo := Scheme.homeoOfIso D.parameterBase.isoSpec
    have hUopen : IsOpen (hHomeo.symm ⁻¹' (U : Set D.parameterBase)) :=
      U.isOpen.preimage hHomeo.symm.continuous
    have hu₀' : hHomeo u₀ ∈ hHomeo.symm ⁻¹' (U : Set D.parameterBase) := by
      simpa using hu₀U
    obtain ⟨W, hWmem, hur, hrU⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hu₀' hUopen
    rcases hWmem with ⟨O, ⟨r, rfl⟩, rfl⟩
    have hpre_eq : ∀ x : D.parameterBase,
        x ∈ D.parameterBase.basicOpen r ↔ hHomeo x ∈ PrimeSpectrum.basicOpen r := fun x => by
      have h1 := Scheme.toSpecΓ_preimage_basicOpen D.parameterBase r
      have hmem : x ∈ D.parameterBase.basicOpen r ↔
          D.parameterBase.toSpecΓ.base x ∈ PrimeSpectrum.basicOpen r :=
        SetLike.ext_iff.mp h1.symm x
      exact hmem
    refine ⟨r, fun x hx => ?_, (hpre_eq u₀).mpr hur⟩
    have hxU : hHomeo.symm (hHomeo x) ∈ (U : Set D.parameterBase) := hrU ((hpre_eq x).mp hx)
    rwa [hHomeo.symm_apply_apply] at hxU
  let pU : MvPolynomial D.basisIndex ℂ := D.parameterBaseΓEquiv.symm s
  have hpU_ne : pU ≠ 0 := by
    intro h0
    have hs0 : s = 0 := by
      have := congrArg D.parameterBaseΓEquiv h0
      simpa [pU] using this
    rw [hs0, Scheme.basicOpen_zero] at hu₀s
    exact hu₀s
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; exact ha₀q₀ (h0 ▸ q₀.asIdeal.zero_mem)
  have hψv₁ : D.ψ v₁ ≠ 0 := by
    intro h0
    have hinv_inj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of B)).inv :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv).1
    have hzero : evalB v₁ = 0 := hinv_inj (h0.trans (map_zero _).symm)
    exact ha₀_ne (hv₁ ▸ hzero)
  obtain ⟨χ, hχ₁, hχker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.ker D.ψ) hψv₁ inferInstance
  let G : MvPolynomial D.basisIndex ℂ :=
    ∑ i, MvPolynomial.C (χ (D.basis i)) * MvPolynomial.X (ULift.up i)
  have hGeval : ∀ a : Fin (Module.finrank ℂ V) → ℂ,
      MvPolynomial.eval (fun j => a j.down) G = χ (∑ i, a i • D.basis i) := fun a => by
    dsimp only [G]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, smul_eq_mul, mul_comm]
  have hG_ne : G ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, χ (D.basis i) ≠ 0 := by
      by_contra hc
      have hzero : χ = 0 :=
        D.basis.ext fun i => by simpa using not_not.mp (not_exists.mp hc i)
      exact hχ₁ (by rw [hzero]; simp)
    intro h0
    refine hi₀ ?_
    have hev := congrArg
      (MvPolynomial.eval (fun j => if j = ULift.up i₀ then (1 : ℂ) else 0)) h0
    rw [map_zero] at hev
    have hval : MvPolynomial.eval (fun j => if j = ULift.up i₀ then (1 : ℂ) else 0) G =
        χ (D.basis i₀) := by
      dsimp only [G]
      rw [map_sum, Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [ULift.up_injective.ne hj]
      · simp
    exact hval.symm.trans hev
  let idxEquiv : D.basisIndex ≃ ι := Equiv.ulift.trans eFin.symm
  let p : MvPolynomial ι ℂ := MvPolynomial.rename idxEquiv (pU * G)
  have hp_ne : p ≠ 0 := by
    intro h0
    have hmul : pU * G = 0 :=
      MvPolynomial.rename_injective idxEquiv idxEquiv.injective (by simpa [p] using h0)
    exact (mul_ne_zero hpU_ne hG_ne) hmul
  obtain ⟨c_wit, hc_wit⟩ := MvPolynomial.exists_eval_ne_zero hp_ne
  refine ⟨p, ⟨c_wit, hc_wit⟩, fun c hc => ?_⟩
  let a : Fin (Module.finrank ℂ V) → ℂ := fun i => c (eFin.symm i)
  have heval_p : MvPolynomial.eval c p =
      MvPolynomial.eval (fun j => a j.down) pU * MvPolynomial.eval (fun j => a j.down) G := by
    dsimp only [p]
    rw [MvPolynomial.eval_rename, map_mul]
    rfl
  have hpU_eval : MvPolynomial.eval (fun j => a j.down) pU ≠ 0 :=
    left_ne_zero_of_mul (heval_p ▸ hc)
  have hG_eval : MvPolynomial.eval (fun j => a j.down) G ≠ 0 :=
    right_ne_zero_of_mul (heval_p ▸ hc)
  have hw_eq : (∑ i, a i • D.basis i : V) = c := by
    have hrepr : ∀ i, bV.repr c i = a i := fun i => by
      simp [bV, a]; rfl
    simpa only [hrepr] using bV.sum_repr c
  let f : B := Finset.sum t.attach (fun x => c x • (x : B))
  have hf_evalB : evalB (∑ i, a i • D.basis i) = f := by
    rw [hw_eq]
    rfl
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hmem : (∑ i, a i • D.basis i) ∈ LinearMap.ker D.ψ := by
      change (Scheme.ΓSpecIso (CommRingCat.of B)).inv (evalB (∑ i, a i • D.basis i)) = 0
      rw [hf_evalB, hf0, map_zero]
    have : χ (∑ i, a i • D.basis i) ∈ (LinearMap.ker D.ψ).map χ :=
      Submodule.mem_map_of_mem hmem
    rw [hχker, Submodule.mem_bot] at this
    exact hG_eval ((hGeval a).trans this)
  have hf_span : f ∈ Submodule.span ℂ (t : Set B) := by
    refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span x.property)
  have hpt_U : ∀ pt : Spec (CommRingCat.of ℂ), D.parameterPoint a pt ∈ U := by
    intro pt
    apply hsU
    change pt ∈ (D.parameterPoint a) ⁻¹ᵁ D.parameterBase.basicOpen s
    have hs_eq : s = D.parameterBaseΓEquiv pU := (D.parameterBaseΓEquiv.apply_symm_apply s).symm
    rw [hs_eq, Scheme.preimage_basicOpen_top, D.parameterPoint_appTop_parameterBaseΓEquiv a pU]
    have hunit : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        (MvPolynomial.eval (fun j => a j.down) pU)) :=
      (isUnit_iff_ne_zero.mpr hpU_eval).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    rw [Scheme.mem_basicOpen_top]
    exact hunit.map _
  have hgeom := hU ℂ a hpt_U a rfl
  have hirr_spec : IrreducibleSpace (D.specializedDivisor ℂ a).subscheme := by
    have := hgeom
    refine AlgebraicGeometry.GeometricallyIrreducible.irreducibleSpace
      ((D.specializedDivisor ℂ a).subschemeι ≫ D.baseChangeToSpec ℂ) ?_
    intro O hO
    by_cases hOe : O = ∅
    · simp [hOe]
    · obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.mp hOe
      have : Subsingleton ↥(Spec (CommRingCat.of ℂ)) := inferInstance
      have him : ((D.specializedDivisor ℂ a).subschemeι ≫ D.baseChangeToSpec ℂ) '' O = Set.univ := by
        ext z; exact ⟨fun _ => trivial, fun _ => ⟨y, hy, Subsingleton.elim _ _⟩⟩
      rw [him]; exact isOpen_univ
  have hirr_div : IrreducibleSpace (D.divisor (∑ i, a i • D.basis i)).subscheme := by
    rw [D.specializedDivisor_self_eq_comap a] at hirr_spec
    set Idiv := D.divisor (∑ i, a i • D.basis i)
    have hIsoBase : IsIso (D.baseChangeToX ℂ) := D.isIso_baseChangeToX ℂ Function.bijective_id
    have hIsoSnd : IsIso (pullback.snd (D.baseChangeToX ℂ) Idiv.subschemeι) :=
      (IsPullback.of_hasPullback (D.baseChangeToX ℂ) Idiv.subschemeι).isIso_snd_of_isIso
    exact (Scheme.homeoOfIso (Idiv.comapIso (D.baseChangeToX ℂ) ≪≫
      asIso (pullback.snd (D.baseChangeToX ℂ) Idiv.subschemeι))).irreducibleSpace_iff.mp hirr_spec
  have hzero_irr : IsIrreducible (PrimeSpectrum.zeroLocus ({f} : Set B)) := by
    have hsupp : Set.range (D.divisor (∑ i, a i • D.basis i)).subschemeι.base =
        (PrimeSpectrum.zeroLocus ({f} : Set B) : Set D.X) := by
      ext p
      let p' : PrimeSpectrum B := p
      have hr : p ∈ Set.range (D.divisor (∑ i, a i • D.basis i)).subschemeι.base ↔
          p ∈ (D.divisor (∑ i, a i • D.basis i)).supportSet := by
        rw [Scheme.IdealSheafData.range_subschemeι]
        rfl
      refine hr.trans ((hdiv_set (∑ i, a i • D.basis i) p').trans ?_)
      rw [hf_evalB]
      change f ∈ p'.asIdeal ↔ p' ∈ PrimeSpectrum.zeroLocus ({f} : Set B)
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
    have := hirr_div
    have himg : IsIrreducible ((D.divisor (∑ i, a i • D.basis i)).subschemeι.base '' Set.univ) :=
      (IrreducibleSpace.isIrreducible_univ _).image
        (D.divisor (∑ i, a i • D.basis i)).subschemeι.base
        (D.divisor (∑ i, a i • D.basis i)).subschemeι.continuous.continuousOn
    rw [Set.image_univ, hsupp] at himg
    exact himg
  have hzero_span : IsIrreducible (PrimeSpectrum.zeroLocus (Ideal.span ({f} : Set B) : Set B)) := by
    simpa [PrimeSpectrum.zeroLocus_span] using hzero_irr
  let I : Ideal B := Ideal.span ({f} : Set B)
  have hrad_prime : I.radical.IsPrime := by
    constructor
    · intro htop
      obtain ⟨p, hp⟩ := hzero_span.nonempty
      have h1 : (1 : B) ∈ p.asIdeal := by
        have hrad1 : (1 : B) ∈ I.radical := htop ▸ Submodule.mem_top
        exact p.isPrime.radical_le_iff.mpr hp hrad1
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    · intro x y hxy
      have hsub : PrimeSpectrum.zeroLocus (I : Set B) ⊆
          PrimeSpectrum.zeroLocus ({x} : Set B) ∪ PrimeSpectrum.zeroLocus ({y} : Set B) := by
        intro p hp
        have hmem : x * y ∈ p.asIdeal := p.isPrime.radical_le_iff.mpr hp hxy
        rcases p.isPrime.mem_or_mem hmem with hx | hy
        · exact Or.inl (by simpa [PrimeSpectrum.mem_zeroLocus] using hx)
        · exact Or.inr (by simpa [PrimeSpectrum.mem_zeroLocus] using hy)
      have hor : PrimeSpectrum.zeroLocus (I : Set B) ⊆ PrimeSpectrum.zeroLocus ({x} : Set B) ∨
          PrimeSpectrum.zeroLocus (I : Set B) ⊆ PrimeSpectrum.zeroLocus ({y} : Set B) := by
        by_contra hcon
        push Not at hcon
        rcases hcon with ⟨hxnot, hynot⟩
        obtain ⟨px, hpxI, hpx⟩ := Set.not_subset.mp hxnot
        obtain ⟨py, hpyI, hpy⟩ := Set.not_subset.mp hynot
        obtain ⟨pz, hpzI, hpzx, hpzy⟩ := hzero_span.isPreirreducible
          (PrimeSpectrum.zeroLocus ({x} : Set B))ᶜ (PrimeSpectrum.zeroLocus ({y} : Set B))ᶜ
          (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
          (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
          ⟨px, hpxI, hpx⟩ ⟨py, hpyI, hpy⟩
        rcases hsub hpzI with h | h
        · exact hpzx h
        · exact hpzy h
      rcases hor with hx | hy
      · left
        rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.mem_vanishingIdeal]
        intro p hp
        have := hx hp
        simpa [PrimeSpectrum.mem_zeroLocus] using this
      · right
        rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.mem_vanishingIdeal]
        intro p hp
        have := hy hp
        simpa [PrimeSpectrum.mem_zeroLocus] using this
  have hmin_eq : I.minimalPrimes = {I.radical} := by
    ext r
    simp only [Set.mem_singleton_iff, Ideal.minimalPrimes, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hrp, hIr⟩, hmin⟩
      have hrad_le : I.radical ≤ r := hrp.radical_le_iff.mpr hIr
      exact le_antisymm (hmin ⟨hrad_prime, Ideal.le_radical⟩ hrad_le) hrad_le
    · rintro rfl
      exact ⟨⟨hrad_prime, Ideal.le_radical⟩, fun r ⟨hrp, hIr⟩ _ => hrp.radical_le_iff.mpr hIr⟩
  exact ⟨f, rfl, hf_ne, hf_span, I.radical, hmin_eq⟩

/-- Pure-Mathlib bridge for Stacks Tag 0G4F: affine Bertini generic open over `ℂ` in any
universe `u`. -/
public theorem stacks_affine_bertini_generic_open
    {B : Type u} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] [IsDomain B]
    (t : Finset B)
    (hbase : ∀ q : PrimeSpectrum B, Ideal.span (t : Set B) ≤ q.asIdeal →
      2 ≤ Order.height q)
    (hwitness : ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, ∃ q : PrimeSpectrum B,
      q.asIdeal ∈ (Ideal.span ({b, c} : Set B)).minimalPrimes ∧
      Order.height q = 2 ∧ a ∉ q.asIdeal) :
    ∃ p : MvPolynomial {x : B // x ∈ t} ℂ,
      (∃ c : {x : B // x ∈ t} → ℂ, p.eval c ≠ 0) ∧
      ∀ c : {x : B // x ∈ t} → ℂ, p.eval c ≠ 0 →
        ∃ f : B,
          f = Finset.sum t.attach (fun x => c x • (x : B)) ∧
          f ≠ 0 ∧ f ∈ Submodule.span ℂ (t : Set B) ∧
          ∃ q : Ideal B, (Ideal.span ({f} : Set B)).minimalPrimes = {q} := by
  classical
  have : Small.{0} B := Algebra.FiniteType.small (R := ℂ) (S := B)
  let C := Shrink.{0} B
  let : CommRing C := inferInstance
  let : Algebra ℂ C := inferInstance
  let : IsDomain C := inferInstance
  let e : C ≃ₐ[ℂ] B := Shrink.algEquiv ℂ B
  have : Algebra.FiniteType ℂ C :=
    Algebra.FiniteType.equiv (R := ℂ) (A := B) (B := C) inferInstance e.symm
  let tC : Finset C := t.image e.symm
  let equivT : {x : C // x ∈ tC} ≃ {x : B // x ∈ t} :=
    { toFun := fun x => ⟨e x.1, by
        rcases Finset.mem_image.mp x.2 with ⟨b, hb, hbe⟩
        simpa [← hbe] using hb⟩
      invFun := fun x => ⟨e.symm x.1, Finset.mem_image_of_mem e.symm x.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1) }
  let isoCB : PrimeSpectrum C ≃o PrimeSpectrum B :=
    { toEquiv :=
        { toFun := PrimeSpectrum.comap e.symm.toRingHom
          invFun := PrimeSpectrum.comap e.toRingHom
          left_inv := fun p => PrimeSpectrum.ext (by ext x; simp)
          right_inv := fun p => PrimeSpectrum.ext (by ext x; simp) }
      map_rel_iff' := fun {p₁ p₂} => by
        change Ideal.comap e.symm.toRingHom p₁.asIdeal ≤
          Ideal.comap e.symm.toRingHom p₂.asIdeal ↔ p₁.asIdeal ≤ p₂.asIdeal
        constructor
        · intro h x hx
          have := h (show e x ∈ Ideal.comap e.symm.toRingHom p₁.asIdeal by simpa using hx)
          simpa using this
        · intro h x hx; exact h hx }
  have hbaseC : ∀ q : PrimeSpectrum C, Ideal.span (tC : Set C) ≤ q.asIdeal →
      2 ≤ Order.height q := by
    intro q hq
    let qB : PrimeSpectrum B := isoCB q
    have hqB : Ideal.span (t : Set B) ≤ qB.asIdeal := by
      refine Ideal.span_le.mpr fun x hx => ?_
      exact hq (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem e.symm hx)))
    rw [← orderIso_height_eq isoCB q]
    exact hbase qB hqB
  have hwitnessC : ∃ a ∈ tC, ∃ b ∈ tC, ∃ c ∈ tC, ∃ q : PrimeSpectrum C,
      q.asIdeal ∈ (Ideal.span ({b, c} : Set C)).minimalPrimes ∧
      Order.height q = 2 ∧ a ∉ q.asIdeal := by
    obtain ⟨a, ha, b, hb, c, hc, q, hqmin, hqht, haq⟩ := hwitness
    let qC : PrimeSpectrum C := isoCB.symm q
    refine ⟨e.symm a, Finset.mem_image_of_mem e.symm ha,
      e.symm b, Finset.mem_image_of_mem e.symm hb,
      e.symm c, Finset.mem_image_of_mem e.symm hc, qC, ?_, ?_, ?_⟩
    · have hspan : Ideal.span ({e.symm b, e.symm c} : Set C) =
          Ideal.comap e.toRingHom (Ideal.span ({b, c} : Set B)) := by
        apply le_antisymm
        · refine Ideal.span_le.mpr ?_
          rintro x (rfl | rfl)
          · change e (e.symm b) ∈ Ideal.span ({b, c} : Set B)
            rw [e.apply_symm_apply]; exact Ideal.subset_span (by simp)
          · change e (e.symm c) ∈ Ideal.span ({b, c} : Set B)
            rw [e.apply_symm_apply]; exact Ideal.subset_span (by simp)
        · intro x hx
          have himg : Ideal.map e.symm.toRingHom (Ideal.span ({b, c} : Set B)) ≤
              Ideal.span ({e.symm b, e.symm c} : Set C) := by
            rw [Ideal.map_span]
            refine Ideal.span_le.mpr ?_
            rintro _ ⟨y, rfl | rfl, rfl⟩
            · exact Ideal.subset_span (by simp)
            · exact Ideal.subset_span (by simp)
          have := himg (Ideal.mem_map_of_mem e.symm.toRingHom hx)
          simpa using this
      rw [hspan]
      refine ⟨⟨qC.isPrime, Ideal.comap_mono hqmin.1.2⟩, fun r ⟨hrp, hIr⟩ hrq => ?_⟩
      let rB : Ideal B := Ideal.comap e.symm.toRingHom r
      have hrBp : rB.IsPrime := Ideal.comap_isPrime e.symm.toRingHom r
      have hbc_rB : Ideal.span ({b, c} : Set B) ≤ rB := by
        intro x hx
        exact hIr (show e (e.symm x) ∈ Ideal.span ({b, c} : Set B) by simpa using hx)
      have hrB_q : rB ≤ q.asIdeal := by
        intro x hx
        have := hrq hx
        simpa [qC, isoCB] using this
      have hq_rB : q.asIdeal ≤ rB := hqmin.2 ⟨hrBp, hbc_rB⟩ hrB_q
      intro x hx
      have := hq_rB hx
      simpa [rB] using this
    · exact (orderIso_height_eq isoCB.symm q).trans hqht
    · intro hmem
      exact haq (by simpa [qC, isoCB] using hmem)
  obtain ⟨pC, ⟨c₀, hc₀⟩, hgood⟩ :=
    affine_bertini_generic_open_type0_stacks tC hbaseC hwitnessC
  let p : MvPolynomial {x : B // x ∈ t} ℂ := MvPolynomial.rename equivT pC
  refine ⟨p, ⟨fun x => c₀ (equivT.symm x), ?_⟩, fun c hc => ?_⟩
  · have hcomp : (fun x => c₀ (equivT.symm x)) ∘ equivT = c₀ := by
      ext x; simp
    rw [show MvPolynomial.eval (fun x => c₀ (equivT.symm x)) p = MvPolynomial.eval c₀ pC from by
      dsimp only [p]; rw [MvPolynomial.eval_rename, hcomp]]
    exact hc₀
  · let cC : {x : C // x ∈ tC} → ℂ := c ∘ equivT
    have hcC : pC.eval cC ≠ 0 := by
      rw [show pC.eval cC = p.eval c from by dsimp only [p, cC]; rw [MvPolynomial.eval_rename]]
      exact hc
    obtain ⟨fC, hfC_eq, hfC_ne, hfC_span, qC, hqC⟩ := hgood cC hcC
    refine ⟨e fC, ?_, ?_, ?_, Ideal.comap e.symm.toRingHom qC, ?_⟩
    · rw [hfC_eq, map_sum]
      refine Finset.sum_bij (fun x _ => equivT x) (fun x _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => equivT.injective h)
        (fun y _ => ⟨equivT.symm y, Finset.mem_attach _ _, equivT.apply_symm_apply y⟩)
        (fun x _ => ?_)
      simp [cC, equivT, map_smul]
    · intro h0
      exact hfC_ne (e.injective (by simpa using h0))
    · have hmem : e fC ∈ Submodule.map e.toLinearMap (Submodule.span ℂ (tC : Set C)) :=
        Submodule.mem_map_of_mem hfC_span
      rw [Submodule.map_span] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨b, hb, rfl⟩
      simpa using hb
    · ext r
      simp only [Set.mem_singleton_iff]
      have hiff : r ∈ (Ideal.span ({e fC} : Set B)).minimalPrimes ↔
          Ideal.comap e.toRingHom r ∈ (Ideal.span ({fC} : Set C)).minimalPrimes := by
        have hspan : Ideal.span ({fC} : Set C) =
            Ideal.comap e.toRingHom (Ideal.span ({e fC} : Set B)) := by
          apply le_antisymm
          · refine Ideal.span_le.mpr ?_
            rintro x hx
            rw [Set.mem_singleton_iff.mp hx]
            exact Ideal.subset_span (Set.mem_singleton (e fC))
          · intro x hx
            have himg : Ideal.map e.symm.toRingHom (Ideal.span ({e fC} : Set B)) ≤
                Ideal.span ({fC} : Set C) := by
              rw [Ideal.map_span]
              refine Ideal.span_le.mpr ?_
              rintro _ ⟨y, hy, rfl⟩
              rw [Set.mem_singleton_iff.mp hy]
              exact Ideal.subset_span (by simp)
            have := himg (Ideal.mem_map_of_mem e.symm.toRingHom hx)
            simpa using this
        rw [hspan]
        constructor
        · intro hr
          have : r.IsPrime := hr.1.1
          refine ⟨⟨Ideal.comap_isPrime e.toRingHom r, Ideal.comap_mono hr.1.2⟩,
            fun s ⟨hsp, hIs⟩ hsr => ?_⟩
          let sB : Ideal B := Ideal.comap e.symm.toRingHom s
          have hsBp : sB.IsPrime := Ideal.comap_isPrime e.symm.toRingHom s
          have hfB : Ideal.span ({e fC} : Set B) ≤ sB := fun x hx =>
            hIs (show e (e.symm x) ∈ Ideal.span ({e fC} : Set B) by simpa using hx)
          have hsBr : sB ≤ r := fun x hx => by simpa using hsr hx
          have hrsB : r ≤ sB := hr.2 ⟨hsBp, hfB⟩ hsBr
          intro x hx
          simpa [sB] using hrsB hx
        · intro hr
          have : (Ideal.comap e.toRingHom r).IsPrime := hr.1.1
          have hrp : r.IsPrime := by
            have h1 : (Ideal.comap e.symm.toRingHom (Ideal.comap e.toRingHom r)).IsPrime :=
              Ideal.comap_isPrime e.symm.toRingHom _
            have heq : Ideal.comap e.symm.toRingHom (Ideal.comap e.toRingHom r) = r := by
              ext x; simp
            rwa [heq] at h1
          have hfr : Ideal.span ({e fC} : Set B) ≤ r := fun x hx => by
            have := hr.1.2 (show e (e.symm x) ∈ Ideal.span ({e fC} : Set B) by simpa using hx)
            simpa using this
          refine ⟨⟨hrp, hfr⟩, fun s ⟨hsp, hfs⟩ hsr => ?_⟩
          have hle := hr.2 ⟨Ideal.comap_isPrime e.toRingHom s, Ideal.comap_mono hfs⟩
            (Ideal.comap_mono hsr)
          intro x hx
          have := hle (show e.symm x ∈ Ideal.comap e.toRingHom r by simpa using hx)
          simpa using this
      rw [hiff, hqC, Set.mem_singleton_iff]
      constructor
      · intro h; ext x; rw [← h]; simp
      · rintro rfl; ext x; simp

end HodgeAtoms.StacksBridge
