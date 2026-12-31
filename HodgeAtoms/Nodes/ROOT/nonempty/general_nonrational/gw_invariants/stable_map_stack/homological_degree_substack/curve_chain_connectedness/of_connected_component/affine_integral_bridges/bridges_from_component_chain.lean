module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

namespace HodgeAtoms.ConnectedCurveChain

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (𝟙 S)

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_integral_bridges.bridges_from_component_chain"]
theorem affineBridges_of_irreducibleComponentChain
    (T : Over S) [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    (x y : P ⟶ T)
    (m : ℕ) (hm : 1 ≤ m)
    (C : Fin (m + 1) → Set T.left)
    (hC : ∀ i, C i ∈ irreducibleComponents T.left)
    (hx : x.left (⊥ : PrimeSpectrum ℂ) ∈ C 0)
    (hy : y.left (⊥ : PrimeSpectrum ℂ) ∈ C (Fin.last m))
    (hmeet : ∀ i : Fin m,
      (C (Fin.castSucc i) ∩ C (Fin.succ i)).Nonempty) :
    ∃ (n : ℕ), 1 ≤ n ∧
      ∃ t : Fin (n + 1) → (P ⟶ T),
        t 0 = x ∧ t (Fin.last n) = y ∧
        ∀ i : Fin n,
          ∃ (U : Over S),
            IsAffine U.left ∧ IsIntegral U.left ∧
            LocallyOfFiniteType U.hom ∧ QuasiCompact U.hom ∧
            ∃ (j : U ⟶ T) (a b : P ⟶ U),
              a ≫ j = t (Fin.castSucc i) ∧
              b ≫ j = t (Fin.succ i) := by
  classical
  -- The chain length bound `hm` is not needed: the bridges start from `x` itself.
  have _ := hm
  -- `R p q`: an affine integral finite-type bridge through `p` and `q`.
  let R : (P ⟶ T) → (P ⟶ T) → Prop := fun p q =>
    ∃ (U : Over S),
      IsAffine U.left ∧ IsIntegral U.left ∧
      LocallyOfFiniteType U.hom ∧ QuasiCompact U.hom ∧
      ∃ (j : U ⟶ T) (a b : P ⟶ U), a ≫ j = p ∧ b ≫ j = q
  have hrefl : ∀ p : P ⟶ T, R p p := by
    intro p
    refine ⟨P, ?_, ?_, ?_, ?_, p, 𝟙 _, 𝟙 _, Category.id_comp _, Category.id_comp _⟩
    · change IsAffine S
      infer_instance
    · change IsIntegral S
      infer_instance
    · change LocallyOfFiniteType (𝟙 S)
      infer_instance
    · change QuasiCompact (𝟙 S)
      infer_instance
  -- A chain of bridges gives the required sequence of points.
  have hchain : ∀ {q : P ⟶ T}, Relation.ReflTransGen R x q →
      ∃ (n : ℕ), 1 ≤ n ∧ ∃ t : Fin (n + 1) → (P ⟶ T),
        t 0 = x ∧ t (Fin.last n) = q ∧
        ∀ i : Fin n, R (t (Fin.castSucc i)) (t (Fin.succ i)) := by
    intro q hq
    induction hq with
    | refl => exact ⟨1, le_rfl, fun _ => x, rfl, rfl, fun _ => hrefl x⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn, t, h0, hl, ht⟩ := ih
      refine ⟨n + 1, by omega, Fin.snoc t c, ?_, ?_, ?_⟩
      · have hz : (0 : Fin (n + 1 + 1)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
        rw [hz, Fin.snoc_castSucc]
        exact h0
      · simp
      · intro i
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hl]
          exact hbc
        | cast i =>
          rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact ht i
  -- One affine bridge: two points in an affine open, both specializations of one point.
  have hbridge : ∀ (V : T.left.Opens), IsAffineOpen V → ∀ η : T.left, ∀ p q : P ⟶ T,
      p.left (⊥ : PrimeSpectrum ℂ) ∈ V → q.left (⊥ : PrimeSpectrum ℂ) ∈ V → η ⤳ p.left (⊥ : PrimeSpectrum ℂ) → η ⤳ q.left (⊥ : PrimeSpectrum ℂ) → R p q := by
    intro V hV η p q hp hq hηp hηq
    have hηV : η ∈ V := hηp.mem_open V.isOpen hp
    obtain ⟨η', hη'⟩ : η ∈ Set.range hV.fromSpec := by
      rw [hV.range_fromSpec]
      exact hηV
    let A := CommRingCat.of (Γ(T.left, V) ⧸ η'.asIdeal)
    let π : Γ(T.left, V) ⟶ A := CommRingCat.ofHom (Ideal.Quotient.mk η'.asIdeal)
    let j₀ : Spec A ⟶ T.left := Spec.map π ≫ hV.fromSpec
    have hlift : ∀ p : P ⟶ T, p.left (⊥ : PrimeSpectrum ℂ) ∈ V → η ⤳ p.left (⊥ : PrimeSpectrum ℂ) →
        ∃ a₀ : S ⟶ Spec A, a₀ ≫ j₀ = p.left := by
      intro p hp hηp
      have hr : Set.range p.left ⊆ Set.range hV.fromSpec := by
        rw [hV.range_fromSpec]
        rintro _ ⟨u, rfl⟩
        rw [Subsingleton.elim (α := PrimeSpectrum ℂ) u ⊥]
        exact hp
      let p' : S ⟶ Spec Γ(T.left, V) := IsOpenImmersion.lift hV.fromSpec p.left hr
      have hp' : p' ≫ hV.fromSpec = p.left := IsOpenImmersion.lift_fac _ _ _
      let φ := Spec.preimage p'
      have hφ : Spec.map φ = p' := Spec.map_preimage _
      let pt : S := (⊥ : PrimeSpectrum ℂ)
      have h1 : hV.fromSpec (p' pt) = p.left pt := by
        rw [← Scheme.Hom.comp_apply, hp']
      have hsp : η' ⤳ p' pt :=
        hV.fromSpec.isOpenEmbedding.toIsInducing.specializes_iff.mp (by
          rw [hη', h1]
          exact hηp)
      have hle' : η'.asIdeal ≤ (p' pt).asIdeal :=
        (PrimeSpectrum.le_iff_specializes (R := Γ(T.left, V)) η' (p' pt)).mpr hsp
      have hle : ∀ f ∈ η'.asIdeal, φ.hom f = 0 := by
        intro f hf
        have hf' : f ∈ ((Spec.map φ) pt).asIdeal := by
          rw [hφ]
          exact hle' hf
        change f ∈ Ideal.comap φ.hom (⊥ : PrimeSpectrum ℂ).asIdeal at hf'
        simpa using hf'
      refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift η'.asIdeal φ.hom hle)), ?_⟩
      rw [← hp', ← hφ]
      simp only [j₀, π, ← Spec.map_comp_assoc]
      congr 2
    have : IsClosedImmersion (Spec.map π) :=
      IsClosedImmersion.spec_of_surjective π Ideal.Quotient.mk_surjective
    let U : Over S := Over.mk (j₀ ≫ T.hom)
    obtain ⟨a₀, ha₀⟩ := hlift p hp hηp
    obtain ⟨b₀, hb₀⟩ := hlift q hq hηq
    let j : U ⟶ T := Over.homMk j₀ rfl
    let a : P ⟶ U := Over.homMk a₀ (by
      change a₀ ≫ j₀ ≫ T.hom = 𝟙 S
      rw [reassoc_of% ha₀]
      exact Over.w p)
    let b : P ⟶ U := Over.homMk b₀ (by
      change b₀ ≫ j₀ ≫ T.hom = 𝟙 S
      rw [reassoc_of% hb₀]
      exact Over.w q)
    refine ⟨U, ?_, ?_, ?_, ?_, j, a, b, ?_, ?_⟩
    · change IsAffine (Spec A)
      infer_instance
    · have : η'.asIdeal.IsPrime := η'.isPrime
      have : IsDomain A := Ideal.Quotient.isDomain _
      change IsIntegral (Spec A)
      infer_instance
    · change LocallyOfFiniteType ((Spec.map π ≫ hV.fromSpec) ≫ T.hom)
      infer_instance
    · change QuasiCompact (j₀ ≫ T.hom)
      infer_instance
    · ext1
      exact ha₀
    · ext1
      exact hb₀
  -- Two `ℂ`-points of one irreducible component are joined by two bridges.
  have hJac : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  have hcomp : ∀ Z ∈ irreducibleComponents T.left, ∀ p q : P ⟶ T,
      p.left (⊥ : PrimeSpectrum ℂ) ∈ Z → q.left (⊥ : PrimeSpectrum ℂ) ∈ Z → Relation.ReflTransGen R p q := by
    intro Z hZ p q hpZ hqZ
    have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    have hη := hZ.1.isGenericPoint_genericPoint hZc
    set η := hZ.1.genericPoint
    obtain ⟨Vp, hVp, hpV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (U := ⊤) (x := p.left (⊥ : PrimeSpectrum ℂ)) (by simp)
    obtain ⟨Vq, hVq, hqV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (U := ⊤) (x := q.left (⊥ : PrimeSpectrum ℂ)) (by simp)
    have hηp : η ⤳ p.left (⊥ : PrimeSpectrum ℂ) := hη.specializes hpZ
    have hηq : η ⤳ q.left (⊥ : PrimeSpectrum ℂ) := hη.specializes hqZ
    have hηVp : η ∈ Vp := hηp.mem_open Vp.isOpen hpV
    have hηVq : η ∈ Vq := hηq.mem_open Vq.isOpen hqV
    let W : Set T.left := Z ∩ ((Vp : Set T.left) ∩ Vq)
    have hW : IsLocallyClosed W :=
      hZc.isLocallyClosed.inter (Vp.isOpen.inter Vq.isOpen).isLocallyClosed
    obtain ⟨r, ⟨hrZ, hrVp, hrVq⟩, hr⟩ :=
      nonempty_inter_closedPoints (Z := W) ⟨η, hη.mem, hηVp, hηVq⟩ hW
    have hrc : IsClosed {r} := hr
    let z : P ⟶ T := Over.homMk (pointOfClosedPoint T.hom r hrc)
      (pointOfClosedPoint_comp T.hom r hrc)
    have hz : z.left (⊥ : PrimeSpectrum ℂ) = r := pointOfClosedPoint_apply T.hom r hrc _
    have hηr : η ⤳ z.left (⊥ : PrimeSpectrum ℂ) := hz ▸ hη.specializes hrZ
    exact (Relation.ReflTransGen.single
      (hbridge Vp hVp η p z hpV (hz ▸ hrVp) hηp hηr)).tail
      (hbridge Vq hVq η z q (hz ▸ hrVq) hqV hηr hηq)
  -- Walk along the chain of components.
  have hwalk : ∀ k : Fin (m + 1), ∃ w : P ⟶ T,
      w.left (⊥ : PrimeSpectrum ℂ) ∈ C k ∧ Relation.ReflTransGen R x w := by
    intro k
    induction k using Fin.induction with
    | zero => exact ⟨x, hx, Relation.ReflTransGen.refl⟩
    | succ i ih =>
      obtain ⟨w, hw, hxw⟩ := ih
      have hcl : IsClosed (C (Fin.castSucc i) ∩ C (Fin.succ i)) :=
        (isClosed_of_mem_irreducibleComponents _ (hC _)).inter
          (isClosed_of_mem_irreducibleComponents _ (hC _))
      obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ :=
        nonempty_inter_closedPoints (hmeet i) hcl.isLocallyClosed
      have hrc : IsClosed {r} := hr
      let z : P ⟶ T := Over.homMk (pointOfClosedPoint T.hom r hrc)
        (pointOfClosedPoint_comp T.hom r hrc)
      have hz : z.left (⊥ : PrimeSpectrum ℂ) = r := pointOfClosedPoint_apply T.hom r hrc _
      exact ⟨z, hz ▸ hr2, hxw.trans (hcomp _ (hC _) w z hw (hz ▸ hr1))⟩
  obtain ⟨w, hw, hxw⟩ := hwalk (Fin.last m)
  exact hchain (hxw.trans (hcomp _ (hC _) w y hw hy))

end HodgeAtoms.ConnectedCurveChain

end
