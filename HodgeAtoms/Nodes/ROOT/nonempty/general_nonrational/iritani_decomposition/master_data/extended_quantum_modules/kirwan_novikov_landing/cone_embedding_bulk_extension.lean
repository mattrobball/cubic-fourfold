module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence.api

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Over a commutative ring `R`, a grading-preserving additive map `κ : M → C` with `t · e ≤ wt ∘ κ` for some `t > 0`
induces a family of `R`-linear maps on the degreewise cone-bulk completions of
`(R[z] ⊗ R[M]) ⊗ R[b]` and `(R[z] ⊗ R[C]) ⊗ R[b]`. These maps preserve scalars and
products, are continuous for the filtrations, and extend `id ⊗ R[κ] ⊗ id` on homogeneous
polynomial elements. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.cone_embedding_bulk_extension"]
theorem coneEmbeddingBulkExtension
    {R : Type} [CommRing R]
    (GS : ℤ → Submodule R (Polynomial R))
    {M C : Type} [AddCommMonoid M] [AddCommMonoid C]
    (degM : M →+ ℤ) (degC : C →+ ℤ) (κ : M →+ C) (hdeg : ∀ a, degC (κ a) = degM a)
    (e : M →+ ℝ) (wt : C →+ ℝ) (t : ℝ) (ht : 0 < t) (hbound : ∀ a, t * e a ≤ wt (κ a))
    (d : {a : ℕ // 0 < a} → ℕ)
    (srcData : BlowupCoefficientRings.ConeBulkCompletionData R (Polynomial R) GS M degM e d)
    (tgtData : BlowupCoefficientRings.ConeBulkCompletionData R (Polynomial R) GS C degC wt d) :
    let continuousExtension := fun {P Q : Type} [Ring P] [Ring Q]
        [Algebra R P] [Algebra R Q]
        {GP : ℤ → Submodule R P} {GQ : ℤ → Submodule R Q}
        {KP : ∀ w : ℤ, ℕ → Submodule R (GP w)}
        {KQ : ∀ w : ℤ, ℕ → Submodule R (GQ w)}
        {JP : ℕ → Ideal P} {JQ : ℕ → Ideal Q}
        {algP : ∀ a : R, algebraMap R P a ∈ GP 0}
        {algQ : ∀ a : R, algebraMap R Q a ∈ GQ 0}
        {mulP : ∀ u v (x : GP u) (y : GP v), (x : P) * y ∈ GP (u + v)}
        {mulQ : ∀ u v (x : GQ u) (y : GQ v), (x : Q) * y ∈ GQ (u + v)}
        (polyMap : P →ₐ[R] Q)
        (srcQ : QuotientComponentProductData GP KP JP algP mulP)
        (tgtQ : QuotientComponentProductData GQ KQ JQ algQ mulQ) =>
      ∃ G : ∀ w : ℤ, (srcQ.quotientTower w).lim →ₗ[R] (tgtQ.quotientTower w).lim,
        (∀ a : R, G 0 (srcQ.scalarSequence a) = tgtQ.scalarSequence a) ∧
        (∀ (u v : ℤ) x y,
          G (u + v) (srcQ.coordinatewiseProduct u v x y) =
            tgtQ.coordinatewiseProduct u v (G u x) (G v y)) ∧
        (∀ (w : ℤ) (N : ℕ), ∃ K : ℕ,
          (srcQ.quotientTower w).limFiltration K ≤
            ((tgtQ.quotientTower w).limFiltration N).comap (G w)) ∧
        (∀ (w : ℤ) (p : GP w), ∃ q : GQ w,
          q.val = polyMap p.val ∧
          G w (TauCeti.ModuleTower.toLimQuotients (KP w) (srcQ.kernel_antitone w) p) =
            TauCeti.ModuleTower.toLimQuotients (KQ w) (tgtQ.kernel_antitone w) q)
    let srcQ := srcData.quotData
    let tgtQ := tgtData.quotData
    let E := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let B := MvPolynomial E R ⊗[R] ExteriorAlgebra R (O →₀ R)
    let polyMap :=
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (AlgHom.id R (Polynomial R))
          (AddMonoidAlgebra.mapDomainAlgHom R R κ)) (AlgHom.id R B)
    continuousExtension polyMap srcQ tgtQ := by
  classical
  have hweightCutoff : ∀ N : ℕ, ∃ K : ℕ,
      (N + 1 : ℝ) ≤ t * ((K + 1 : ℕ) : ℝ) := by
    intro N
    obtain ⟨K, hK⟩ := exists_nat_gt (((N + 1 : ℕ) : ℝ) / t)
    refine ⟨K, ?_⟩
    have hK' : ((N + 1 : ℕ) : ℝ) < (K : ℝ) * t := (div_lt_iff₀ ht).mp hK
    have hKsucc : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ K
    have hmul := mul_le_mul_of_nonneg_right hKsucc (le_of_lt ht)
    calc
      (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) := by norm_num
      _ ≤ (K : ℝ) * t := le_of_lt hK'
      _ = t * (K : ℝ) := by ring
      _ ≤ t * ((K + 1 : ℕ) : ℝ) := by nlinarith
  intro continuousExtension srcQ tgtQ E O B polyMap
  have hfilteredTower :
      ∀ {P Q : Type} {iP : Ring P} {iQ : Ring Q}
        {aP : Algebra R P} {aQ : Algebra R Q}
        {GP : ℤ → Submodule R P} {GQ : ℤ → Submodule R Q}
        {KP : ∀ w : ℤ, ℕ → Submodule R (GP w)}
        {KQ : ∀ w : ℤ, ℕ → Submodule R (GQ w)}
        {JP : ℕ → Ideal P} {JQ : ℕ → Ideal Q}
        {algP : ∀ a : R, algebraMap R P a ∈ GP 0}
        {algQ : ∀ a : R, algebraMap R Q a ∈ GQ 0}
        {mulP : ∀ u v (x : GP u) (y : GP v), (x : P) * y ∈ GP (u + v)}
        {mulQ : ∀ u v (x : GQ u) (y : GQ v), (x : Q) * y ∈ GQ (u + v)}
        (φ : P →ₐ[R] Q)
        (sQ : QuotientComponentProductData GP KP JP algP mulP)
        (tQ : QuotientComponentProductData GQ KQ JQ algQ mulQ),
        (∀ (w : ℤ) (p : GP w), φ p.1 ∈ GQ w) →
        (∀ (w : ℤ) (N : ℕ), ∃ K : ℕ, ∀ (p : GP w), p.1 ∈ JP K → φ p.1 ∈ JQ N) →
        continuousExtension φ sQ tQ := by
    intro P Q _ _ _ _ GP GQ KP KQ JP JQ algP algQ mulP mulQ φ sQ tQ hgraded hcontrol
    let f : ∀ w : ℤ, GP w →ₗ[R] GQ w := fun w =>
      (φ.toLinearMap.comp (GP w).subtype).codRestrict (GQ w) (fun p => hgraded w p)
    have hf_apply : ∀ w (p : GP w), ((f w p : GQ w) : Q) = φ p := fun _ _ => rfl
    have hf : ∀ w n, ∃ m, KP w m ≤ (KQ w n).comap (f w) := by
      intro w n
      obtain ⟨K, hK⟩ := hcontrol w n
      refine ⟨K, fun p hp => ?_⟩
      rw [Submodule.mem_comap, tQ.kernel_iff, hf_apply]
      exact hK p ((sQ.kernel_iff w K p).1 hp)
    let G : ∀ w : ℤ, (sQ.quotientTower w).lim →ₗ[R] (tQ.quotientTower w).lim := fun w =>
      TauCeti.ModuleTower.limQuotientsMap (sQ.kernel_antitone w) (tQ.kernel_antitone w)
        (f w) (hf w)
    have hG : ∀ (w : ℤ) (x : (sQ.quotientTower w).lim) (n m : ℕ)
        (_ : KP w m ≤ (KQ w n).comap (f w)) (b : GP w)
        (_ : TauCeti.ModuleTower.quotientsObjEquiv (KP w) (sQ.kernel_antitone w) m
          ((sQ.quotientTower w).limπ m x) = Submodule.Quotient.mk b),
        TauCeti.ModuleTower.quotientsObjEquiv (KQ w) (tQ.kernel_antitone w) n
          ((tQ.quotientTower w).limπ n (G w x)) = Submodule.Quotient.mk (f w b) := by
      intro w x n m hm b hb
      have hb' : TauCeti.ModuleTower.quotientsπ (KP w) (sQ.kernel_antitone w) m b =
          (sQ.quotientTower w).limπ m x := by
        apply (TauCeti.ModuleTower.quotientsObjEquiv (KP w) (sQ.kernel_antitone w) m).injective
        rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, hb]
      have := TauCeti.ModuleTower.limπ_limQuotientsMap (sQ.kernel_antitone w)
        (tQ.kernel_antitone w) (f w) (hf w) hm hb'
      change TauCeti.ModuleTower.quotientsObjEquiv (KQ w) (tQ.kernel_antitone w) n
          ((TauCeti.ModuleTower.quotients (KQ w) (tQ.kernel_antitone w)).limπ n
            (TauCeti.ModuleTower.limQuotientsMap (sQ.kernel_antitone w) (tQ.kernel_antitone w)
              (f w) (hf w) x)) = _
      rw [this, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    have hrep : ∀ (w : ℤ) (x : (sQ.quotientTower w).lim) (m : ℕ), ∃ b : GP w,
        TauCeti.ModuleTower.quotientsObjEquiv (KP w) (sQ.kernel_antitone w) m
          ((sQ.quotientTower w).limπ m x) = Submodule.Quotient.mk b := by
      intro w x m
      obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _
        (TauCeti.ModuleTower.quotientsObjEquiv (KP w) (sQ.kernel_antitone w) m
          ((sQ.quotientTower w).limπ m x))
      exact ⟨b, hb.symm⟩
    have hext : ∀ (w : ℤ) (y z : (tQ.quotientTower w).lim),
        (∀ n, TauCeti.ModuleTower.quotientsObjEquiv (KQ w) (tQ.kernel_antitone w) n
            ((tQ.quotientTower w).limπ n y) =
          TauCeti.ModuleTower.quotientsObjEquiv (KQ w) (tQ.kernel_antitone w) n
            ((tQ.quotientTower w).limπ n z)) → y = z := by
      intro w y z h
      exact TauCeti.ModuleTower.lim_ext _ fun n =>
        (TauCeti.ModuleTower.quotientsObjEquiv (KQ w) (tQ.kernel_antitone w) n).injective (h n)
    refine ⟨G, ?_, ?_, ?_, ?_⟩
    · intro a
      refine hext 0 _ _ fun n => ?_
      obtain ⟨m, hm⟩ := hf 0 n
      rw [hG 0 _ n m hm ⟨algebraMap R P a, algP a⟩ (by
        rw [TauCeti.ModuleTower.limπ_apply, sQ.scalarSequence_apply, sQ.scalar_mk]),
        TauCeti.ModuleTower.limπ_apply, tQ.scalarSequence_apply, tQ.scalar_mk]
      congr 1
      apply Subtype.ext
      rw [hf_apply]
      exact φ.commutes a
    · intro u v x y
      refine hext (u + v) _ _ fun n => ?_
      obtain ⟨m₁, hm₁⟩ := hf u n
      obtain ⟨m₂, hm₂⟩ := hf v n
      obtain ⟨m₃, hm₃⟩ := hf (u + v) n
      have hu : KP u (max m₁ (max m₂ m₃)) ≤ (KQ u n).comap (f u) :=
        (sQ.kernel_antitone u (le_max_left _ _)).trans hm₁
      have hv : KP v (max m₁ (max m₂ m₃)) ≤ (KQ v n).comap (f v) :=
        (sQ.kernel_antitone v ((le_max_left _ _).trans (le_max_right _ _))).trans hm₂
      have huv : KP (u + v) (max m₁ (max m₂ m₃)) ≤ (KQ (u + v) n).comap (f (u + v)) :=
        (sQ.kernel_antitone (u + v) ((le_max_right _ _).trans (le_max_right _ _))).trans hm₃
      obtain ⟨a, ha⟩ := hrep u x (max m₁ (max m₂ m₃))
      obtain ⟨b, hb⟩ := hrep v y (max m₁ (max m₂ m₃))
      have hsrc : TauCeti.ModuleTower.quotientsObjEquiv (KP (u + v)) (sQ.kernel_antitone (u + v))
          (max m₁ (max m₂ m₃))
          ((sQ.quotientTower (u + v)).limπ (max m₁ (max m₂ m₃))
            (sQ.coordinatewiseProduct u v x y)) =
          Submodule.Quotient.mk ⟨(a : P) * b, mulP u v a b⟩ := by
        rw [TauCeti.ModuleTower.limπ_apply]
        change TauCeti.ModuleTower.quotientsObjEquiv (KP (u + v)) (sQ.kernel_antitone (u + v)) _
            ((TauCeti.ModuleTower.quotientsObjEquiv (KP (u + v))
              (sQ.kernel_antitone (u + v)) _).symm
              (sQ.product u v _
                (TauCeti.ModuleTower.quotientsObjEquiv (KP u) (sQ.kernel_antitone u) _ (x.1 _))
                (TauCeti.ModuleTower.quotientsObjEquiv (KP v) (sQ.kernel_antitone v) _
                  (y.1 _)))) = _
        rw [LinearEquiv.apply_symm_apply, ← TauCeti.ModuleTower.limπ_apply,
          ← TauCeti.ModuleTower.limπ_apply, ha, hb, sQ.product_mk]
      rw [hG (u + v) _ n _ huv _ hsrc, TauCeti.ModuleTower.limπ_apply]
      change _ = TauCeti.ModuleTower.quotientsObjEquiv (KQ (u + v)) (tQ.kernel_antitone (u + v)) n
          ((TauCeti.ModuleTower.quotientsObjEquiv (KQ (u + v))
            (tQ.kernel_antitone (u + v)) n).symm
            (tQ.product u v n
              (TauCeti.ModuleTower.quotientsObjEquiv (KQ u) (tQ.kernel_antitone u) n
                ((G u x).1 n))
              (TauCeti.ModuleTower.quotientsObjEquiv (KQ v) (tQ.kernel_antitone v) n
                ((G v y).1 n))))
      rw [LinearEquiv.apply_symm_apply, ← TauCeti.ModuleTower.limπ_apply,
        ← TauCeti.ModuleTower.limπ_apply, hG u x n _ hu a ha, hG v y n _ hv b hb, tQ.product_mk]
      congr 1
      apply Subtype.ext
      change φ ((a : P) * b) = φ a * φ b
      exact map_mul φ _ _
    · intro w N
      cases N with
      | zero =>
        exact ⟨0, fun x _ => by
          rw [Submodule.mem_comap, TauCeti.ModuleTower.limFiltration_zero]
          exact Submodule.mem_top⟩
      | succ n =>
        obtain ⟨m, hm⟩ := hf w n
        exact ⟨m + 1, TauCeti.ModuleTower.limFiltration_le_comap_limQuotientsMap _ _ _ _ _ hm⟩
    · intro w p
      exact ⟨f w p, rfl, TauCeti.ModuleTower.limQuotientsMap_toLimQuotients _ _ _ _ p⟩
  clear_value continuousExtension
  have hgraded : ∀ (w : ℤ) (p : srcData.grading w), polyMap p.1 ∈ tgtData.grading w := by
    obtain ⟨hS_int, hsrcG⟩ := srcData.grading_eq
    obtain ⟨hS_int', htgtG⟩ := tgtData.grading_eq
    let GS_ig : TauCeti.InternalGrading R (Polynomial R) ℤ := ⟨GS, hS_int⟩
    let GM_src : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let GM_tgt : TauCeti.InternalGrading R (AddMonoidAlgebra R C) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degC, AddMonoidAlgebra.gradeBy.isInternal degC⟩
    let GB : TauCeti.InternalGrading R B ℤ :=
      ⟨fun w => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p),
       (BlowupCoefficientRings.superPolyBulkFiltration R d).2.1⟩
    let GSM_src := TauCeti.InternalGrading.tensorProduct GS_ig GM_src
    let GSM_tgt := TauCeti.InternalGrading.tensorProduct GS_ig GM_tgt
    let smMap : (Polynomial R ⊗[R] AddMonoidAlgebra R M) →ₐ[R]
        (Polynomial R ⊗[R] AddMonoidAlgebra R C) :=
      Algebra.TensorProduct.map (AlgHom.id R (Polynomial R))
        (AddMonoidAlgebra.mapDomainAlgHom R R κ)
    have hM_graded : ∀ (v : ℤ) (m : AddMonoidAlgebra R M),
        m ∈ GM_src.piece v → AddMonoidAlgebra.mapDomainAlgHom R R κ m ∈ GM_tgt.piece v := by
      intro v m hm
      change AddMonoidAlgebra.mapDomainAlgHom R R κ m ∈ AddMonoidAlgebra.gradeBy R degC v
      intro c hc
      have hc' : c ∈ (Finsupp.mapDomain κ m.coeff).support := by
        simpa [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain] using hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc')
      rw [hdeg a]
      exact hm a ha
    have hsm_graded : ∀ (u : ℤ) (sm : Polynomial R ⊗[R] AddMonoidAlgebra R M),
        sm ∈ GSM_src.piece u → smMap sm ∈ GSM_tgt.piece u := by
      intro u sm hsm
      refine GS_ig.tensorProduct_piece_le_of_add_eq GM_src
        (C := (GSM_tgt.piece u).comap smMap.toLinearMap)
        (fun v₁ v₂ hv s hs m hm => ?_) hsm
      change smMap (s ⊗ₜ[R] m) ∈ GSM_tgt.piece u
      rw [← hv]
      change (s ⊗ₜ[R] AddMonoidAlgebra.mapDomainAlgHom R R κ m) ∈ GSM_tgt.piece (v₁ + v₂)
      exact TauCeti.InternalGrading.tmul_mem_tensorProduct GS_ig GM_tgt hs (hM_graded v₂ m hm)
    intro w p
    have hp : p.1 ∈ (GSM_src.tensorProduct GB).piece w := by
      rw [← hsrcG]
      exact p.2
    rw [htgtG]
    refine GSM_src.tensorProduct_piece_le_of_add_eq GB
      (C := ((GSM_tgt.tensorProduct GB).piece w).comap polyMap.toLinearMap)
      (fun u₁ u₂ hu sm hsm b hb => ?_) hp
    change polyMap (sm ⊗ₜ[R] b) ∈ (GSM_tgt.tensorProduct GB).piece w
    rw [← hu]
    change (smMap sm ⊗ₜ[R] b) ∈ (GSM_tgt.tensorProduct GB).piece (u₁ + u₂)
    exact TauCeti.InternalGrading.tmul_mem_tensorProduct GSM_tgt GB (hsm_graded u₁ sm hsm) hb
  have hcontrol : ∀ (w : ℤ) (N : ℕ), ∃ K : ℕ, ∀ (p : srcData.grading w),
      p.1 ∈ srcData.J K → polyMap p.1 ∈ tgtData.J N := by
    intro _ N
    obtain ⟨K₀, hK₀⟩ := hweightCutoff N
    refine ⟨max K₀ N, fun p hp => ?_⟩
    have hsrcJ := srcData.J_eq (max K₀ N)
    have htgtJ := tgtData.J_eq N
    have hJB_anti : Antitone (BlowupCoefficientRings.superPolyBulkFiltration R d).1 :=
      antitone_nat_of_succ_le (BlowupCoefficientRings.superPolyBulkFiltration R d).2.2.2.2.1
    have hp_span : p.1 ∈ Submodule.span R
        {q : (Polynomial R ⊗[R] AddMonoidAlgebra R M) ⊗[R] B |
          ∃ (s : Polynomial R) (m : AddMonoidAlgebra R M) (b : B),
            q = (s ⊗ₜ[R] m) ⊗ₜ[R] b ∧
            (m ∈ AddMonoidAlgebra.supported R R {a : M | (((max K₀ N) + 1 : ℕ) : ℝ) ≤ e a} ∨
              b ∈ (BlowupCoefficientRings.superPolyBulkFiltration R d).1 (max K₀ N))} := by
      rw [← hsrcJ]
      exact hp
    change polyMap p.1 ∈ (tgtData.J N).restrictScalars R
    rw [htgtJ]
    refine Submodule.span_induction (p := fun x _ => polyMap x ∈ _) ?_ ?_ ?_ ?_ hp_span
    · rintro _ ⟨s, m, b, rfl, hm | hb⟩
      · refine Submodule.subset_span ⟨s, AddMonoidAlgebra.mapDomainAlgHom R R κ m, b, ?_, Or.inl ?_⟩
        · simp [polyMap]
        · rw [AddMonoidAlgebra.mem_supported]
          intro c hc
          have hc' : c ∈ (Finsupp.mapDomain κ m.coeff).support := by
            simpa [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain] using
              Finset.mem_coe.mp hc
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc')
          have ha' : (((max K₀ N) + 1 : ℕ) : ℝ) ≤ e a :=
            AddMonoidAlgebra.mem_supported.mp hm (Finset.mem_coe.mpr ha)
          have hle : ((K₀ + 1 : ℕ) : ℝ) ≤ (((max K₀ N) + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (le_max_left K₀ N) 1
          change ((N + 1 : ℕ) : ℝ) ≤ wt (κ a)
          have hN : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
          rw [hN]
          calc
            (N : ℝ) + 1 ≤ t * ((K₀ + 1 : ℕ) : ℝ) := hK₀
            _ ≤ t * (((max K₀ N) + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hle (le_of_lt ht)
            _ ≤ t * e a := mul_le_mul_of_nonneg_left ha' (le_of_lt ht)
            _ ≤ wt (κ a) := hbound a
      · refine Submodule.subset_span ⟨s, AddMonoidAlgebra.mapDomainAlgHom R R κ m, b, ?_, Or.inr ?_⟩
        · simp [polyMap]
        · exact hJB_anti (le_max_right K₀ N) hb
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx
  exact hfilteredTower polyMap srcQ tgtQ hgraded hcontrol

end HodgeAtoms
