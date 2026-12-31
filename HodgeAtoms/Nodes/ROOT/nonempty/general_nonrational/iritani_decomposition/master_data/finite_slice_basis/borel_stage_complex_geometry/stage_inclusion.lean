module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.Immersion
import TauCeti.Geometry.Manifold.Immersion.Differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api

@[expose] public noncomputable section

open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

/-- The induced map is a closed holomorphic immersion when the equivariant
fiber map is a holomorphic immersion and injective, and the finite stages carry
the normalized product charts. -/
@[blueprint "finite_borel_map_closed_immersion_in_affine_charts"]
theorem finiteBorelMapClosedImmersionInAffineCharts
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction ℂˣ Y] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Y] [ContinuousSMul ℂˣ Z]
    {d e a b : ℕ} [ChartedSpace (Fin d → ℂ) Y] [ChartedSpace (Fin e → ℂ) Z]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω Z]
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (hinj : Function.Injective f)
    (himm : Manifold.IsImmersion 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (s : ℕ) [CompactSpace (borelApproximation Y s)] [T2Space (borelApproximation Z s)]
    [ChartedSpace (Fin a → ℂ) (borelApproximation Y s)]
    [ChartedSpace (Fin b → ℂ) (borelApproximation Z s)]
    [IsManifold 𝓘(ℂ, Fin a → ℂ) ω (borelApproximation Y s)]
    [IsManifold 𝓘(ℂ, Fin b → ℂ) ω (borelApproximation Z s)]
    (hY : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation Y s)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin a → ℂ) ω (affineSection Y s i))
    (hZ : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation Z s)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        𝓘(ℂ, Fin b → ℂ) ω (affineSection Z s i)) :
    Topology.IsClosedEmbedding (borelApproximationMap f hf s) ∧
      Manifold.IsImmersion 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω
        (borelApproximationMap f hf s) := by
  have hclosed : Topology.IsClosedEmbedding (borelApproximationMap f hf s) := by
    have hinjMap : Function.Injective (borelApproximationMap f hf s) := by
      intro x y hxy
      induction x, y using Quotient.inductionOn₂ with
      | h x y =>
      change borelApproximationMap f hf s
          (TauCeti.BalancedProduct.mk ℂˣ x.1 x.2) =
        borelApproximationMap f hf s
          (TauCeti.BalancedProduct.mk ℂˣ y.1 y.2) at hxy
      rw [borelApproximationMap_mk, borelApproximationMap_mk] at hxy
      obtain ⟨t, htE, htY⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hxy
      apply TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
      refine ⟨t, htE, ?_⟩
      apply hinj
      simpa only [hf] using htY
    have hcont : Continuous (borelApproximationMap f hf s) := by
      exact (borelApproximationMap f hf s).hom.continuous
    exact hcont.isClosedEmbedding hinjMap
  have himm' : Manifold.IsImmersion 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω
      (borelApproximationMap f hf s) := by
    let F : Type := himm.complement
    let himmF : Manifold.IsImmersionOfComplement F
        𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f := by
      simpa [F] using himm.isImmersionOfComplement_complement
    have hprodF : Manifold.IsImmersionOfComplement (PUnit.{1} × F)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) ω
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) :=
      Manifold.IsImmersionOfComplement.prodMap
        (F := PUnit.{1}) (F' := F)
        Manifold.IsImmersionOfComplement.id himmF
    have hprod := hprodF.isImmersion
    have hsection (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) :
        borelApproximationMap f hf s (affineSection Y s i p) =
          affineSection Z s i (p.1, f p.2) := by
      dsimp only
      exact borelApproximationMap_mk f hf s _ p.2
    have hcover (x : borelApproximation Y s) :
        ∃ i p, affineSection Y s i p = x := by
      change ∃ i p, affineSection Y s i p = x
      refine Quotient.inductionOn x ?_
      rintro ⟨v, y⟩
      have hv : v.1 ≠ (0 : Fin (s + 1) → ℂ) := v.2
      obtain ⟨i, hi⟩ : ∃ i : Fin (s + 1), v.1 i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      let u : ℂˣ := Units.mk0 (v.1 i) hi
      let t : ℂˣ := u⁻¹
      let v' : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) := t • v
      let w : Fin (s + 1) → ℂ := v'.1
      let c : Fin s → ℂ := fun j => w (i.succAbove j)
      let ins : Fin (s + 1) → ℂ :=
        Fin.insertNth (α := fun _ : Fin (s + 1) => ℂ) i 1 c
      have hwi : w i = 1 := by
        change (v.1 i)⁻¹ * v.1 i = 1
        exact inv_mul_cancel₀ hi
      have hvec : ins = w := by
        funext j
        have hi' : ins i = w i := by
          simp [ins, hwi]
        have hsucc : ∀ j, ins (i.succAbove j) = w (i.succAbove j) := by
          intro j
          simp [ins, c]
        exact Fin.succAboveCases i hi' hsucc j
      have hv' : (⟨ins, by
          change ins ≠ 0
          intro h
          have hi0 := congrFun h i
          simp [ins] at hi0⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) = v' := by
        apply Subtype.ext
        exact hvec
      refine ⟨i, (c, t • y), ?_⟩
      change TauCeti.BalancedProduct.mk ℂˣ
          (⟨ins, by
            change ins ≠ 0
            intro h
            have hi0 := congrFun h i
            simp [ins] at hi0⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (t • y) =
        TauCeti.BalancedProduct.mk ℂˣ v y
      rw [hv']
      calc
        _ = TauCeti.BalancedProduct.mk ℂˣ v (t⁻¹ • (t • y)) :=
          TauCeti.BalancedProduct.mk_smul_left t v (t • y)
        _ = _ := by simp
    let q : borelApproximation Y s → borelApproximation Z s :=
      fun x => borelApproximationMap f hf s x
    have hsectionEq (i : Fin (s + 1)) :
        q ∘ affineSection Y s i =
          affineSection Z s i ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f := by
      funext p
      exact hsection i p
    have hqsec (i : Fin (s + 1)) :
        ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin b → ℂ)) ω (q ∘ affineSection Y s i) := by
      rw [hsectionEq i]
      exact (hZ i).contMDiff.comp hprod.contMDiff
    have hn0 : ω ≠ 0 := by simp
    have hqDiff (x : borelApproximation Y s) :
        IsDiffImmersionAt (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ)) q x := by
      obtain ⟨i, p, hp⟩ := hcover x
      let sy : (Fin s → ℂ) × Y → borelApproximation Y s := affineSection Y s i
      let sz : (Fin s → ℂ) × Z → borelApproximation Z s := affineSection Z s i
      let hy := hY i p
      let hz := hZ i (p.1, f p.2)
      let x0 := sy p
      let inv := hy.localInverse
      have hprodDiff := hprod.isDiffImmersionAt hn0 p
      have hzDiff := hz.isDiffImmersionAt hn0
      have hcomp : IsDiffImmersionAt
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin b → ℂ))
          (sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) p := by
        exact IsDiffImmersionAt.comp
          (f := Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f)
          (g := sz) hzDiff hprodDiff
      have hsec : q ∘ sy =
          sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f := by
        funext r
        change q (affineSection Y s i r) =
          affineSection Z s i (r.1, f r.2)
        exact hsection i r
      have hbase : IsDiffImmersionAt
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin b → ℂ)) (q ∘ sy) p := by
        rw [hsec]
        exact hcomp
      have hinv : inv x0 = p := by
        dsimp [x0, inv, sy]
        exact hy.localInverse_left_inv hy.localInverse_mem_target
      have hbase' : IsDiffImmersionAt
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin b → ℂ)) (q ∘ sy) (inv x0) := by
        rw [hinv]
        exact hbase
      have hInvDiff : IsDiffImmersionAt (𝓘(ℂ, Fin a → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) inv x0 :=
        hy.localInverse_isLocalDiffeomorphAt.isDiffImmersionAt hn0
      have hcompInv : IsDiffImmersionAt
          (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ)) ((q ∘ sy) ∘ inv) x0 :=
        IsDiffImmersionAt.comp hbase' hInvDiff
      have heqInv : ((q ∘ sy) ∘ inv) =ᶠ[nhds x0] q := by
        filter_upwards [hy.localInverse_eventuallyEq_right] with z hz
        change q (sy (inv z)) = q z
        exact congrArg q hz
      have hqDiff0 := hcompInv.congr heqInv.symm
      simpa [x0, sy, hp] using hqDiff0
    have hqCont (x : borelApproximation Y s) :
        ContMDiffAt (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ)) ω q x := by
      obtain ⟨i, p, hp⟩ := hcover x
      let sy : (Fin s → ℂ) × Y → borelApproximation Y s := affineSection Y s i
      let hy := hY i p
      let x0 := sy p
      let inv := hy.localInverse
      have hinvSmooth : ContMDiffAt (𝓘(ℂ, Fin a → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω inv x0 :=
        hy.contMDiffAt_localInverse
      have hcompSmooth : ContMDiffAt (𝓘(ℂ, Fin a → ℂ))
          (𝓘(ℂ, Fin b → ℂ)) ω ((q ∘ sy) ∘ inv) x0 := by
        have hsecAt : ContMDiffAt
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin b → ℂ)) ω (q ∘ sy) (inv x0) := by
          simpa [sy] using (hqsec i).contMDiffAt
        exact ContMDiffAt.comp x0 hsecAt hinvSmooth
      have heqInv : ((q ∘ sy) ∘ inv) =ᶠ[nhds x0] q := by
        filter_upwards [hy.localInverse_eventuallyEq_right] with z hz
        change q (sy (inv z)) = q z
        exact congrArg q hz
      have hqAt := hcompSmooth.congr_of_eventuallyEq heqInv.symm
      simpa [x0, sy, hp] using hqAt
    have hqSmooth : ContMDiff
        (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ)) ω q := by
      intro x
      exact hqCont x
    exact ContMDiff.isImmersion_of_injective_mfderiv hqSmooth (by simp) fun x =>
      (hqDiff x).mfderiv_injective
  exact ⟨hclosed, himm'⟩

end HodgeAtoms
