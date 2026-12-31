module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.lci_curve_chart
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.Node.LocalNormalForm
public import TauCeti.RingTheory.Smooth.Lifting
public import Hironaka.Scheme.BlowUp.CoordinateSubspace.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.principal_regular_chart

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace HodgeAtoms

/-- Every étale scheme over the curve is covered by refinements admitting regular
immersions into smooth schemes over the original base. -/
@[blueprint "nodal_chart_refinement_cover"]
theorem nodalChart_refinement_cover {S C Y : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] (q : Y ⟶ C) [Etale q] (y : Y) :
    ∃ (A : LCICurveChart f) (g : A.W ⟶ Y),
      g ≫ q = A.e ∧ y ∈ Set.range g := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : S.affineOpens, f (q y) ∈ U.1 := by
    obtain ⟨V, hV, hx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top (f (q y)))
    exact ⟨⟨V, hV⟩, hx⟩
  let c : Spec Γ(S, U.1) ⟶ S := U.2.fromSpec
  have hn : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne (q ≫ f) :=
    (TauCeti.AlgebraicGeometry.PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := f)).comp_of_etale q
  have hnX : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (pullback.snd (q ≫ f) c) :=
    MorphismProperty.of_isPullback
      (P := @TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne)
      (IsPullback.of_hasPullback _ _) hn
  obtain ⟨s, hs⟩ : f (q y) ∈ Set.range c := by
    rw [show Set.range c = (U.1 : Set S) from U.2.range_fromSpec]
    exact hU
  obtain ⟨x, hxy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q ≫ f) (g := c) y s
    (by simpa using hs.symm)
  let _ : (pullback (q ≫ f) c).Over (Spec (CommRingCat.of Γ(S, U.1))) := ⟨pullback.snd _ _⟩
  obtain ⟨R', _, _, _, T, _, h, g, ψ, y₀, hg, hψ, hgy, hbase, -⟩ :=
    Scheme.exists_etale_nodeAlgebra (R := Γ(S, U.1)) (pullback (q ≫ f) c) hnX x
  let N := TauCeti.NodeAlgebra R' h
  let φ : CommRingCat.of N ⟶ CommRingCat.of T := Spec.preimage ψ
  have hφ : Spec.map φ = ψ := Spec.map_preimage ψ
  have hφe : φ.hom.Etale := by
    have : Etale (Spec.map φ) := hφ ▸ hψ
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  let _ : Algebra N T := φ.hom.toAlgebra
  have : Algebra.Etale N T := hφe
  let A := MvPolynomial (Fin 2) R'
  let _ : Algebra A N := (TauCeti.NodeAlgebra.mk h).toRingHom.toAlgebra
  have hsurj : Function.Surjective (algebraMap A N) := TauCeti.NodeAlgebra.mk_surjective h
  obtain ⟨E, _, _, hE, ⟨eq⟩⟩ :=
    Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective A N T hsurj
  let ir : E →ₐ[A] N ⊗[A] E := Algebra.TensorProduct.includeRight
  let π : E →+* T := (eq : N ⊗[A] E →+* T).comp ir.toRingHom
  have hπ : Function.Surjective π :=
    eq.surjective.comp (Algebra.TensorProduct.includeRight_surjective E hsurj)
  have hπA : ∀ a : A, π (algebraMap A E a) = φ.hom (algebraMap A N a) := by
    intro a
    have h1 : ir (algebraMap A E a) = algebraMap N (N ⊗[A] E) (algebraMap A N a) := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A N (N ⊗[A] E)]
    change eq (ir (algebraMap A E a)) = _
    rw [h1, AlgEquiv.commutes]
    rfl
  let t₀ : A := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C h
  have hzero : ∀ r : A, r * t₀ = 0 → r = 0 := by
    intro r hr
    let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hX : (MvPolynomial.X 0 * MvPolynomial.X 1 : A) = MvPolynomial.monomial e 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hc : ∀ m, r.coeff m = r.coeff (m + e) * h := by
      intro m
      have h1 : r * MvPolynomial.monomial e 1 = r * MvPolynomial.C h := by
        have h0 : r * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C h) = 0 := hr
        rwa [mul_sub, sub_eq_zero, hX] at h0
      have h3 := MvPolynomial.coeff_mul_monomial m e (1 : R') r
      have h4 := MvPolynomial.coeff_C_mul (m + e) h r
      rw [h1, mul_comm r, h4, mul_one] at h3
      rw [← h3, mul_comm]
    have hk : ∀ (k : ℕ) (m : Fin 2 →₀ ℕ),
        r.coeff m = r.coeff (m + k • e) * h ^ k := by
      intro k
      induction k with
      | zero => intro m; simp
      | succ k ih =>
        intro m
        rw [ih m, hc (m + k • e), add_assoc, ← succ_nsmul, pow_succ]
        ring
    ext m
    by_contra hne
    have hne' : r.coeff m ≠ 0 := by simpa using hne
    have hmem : ∀ k : ℕ, m + k • e ∈ r.support := fun k => by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      exact hne' (by rw [hk k m, h0, zero_mul])
    have hinj : Function.Injective fun k : ℕ => m + k • e := by
      intro a b hab
      have := DFunLike.congr_fun hab 0
      simpa [e] using this
    exact (Set.infinite_range_of_injective hinj).mono
      (by rintro _ ⟨k, rfl⟩; exact hmem k) r.support.finite_toSet
  have ht₀ : IsSMulRegular A t₀ := by
    intro a b hab
    have hab' : t₀ * a = t₀ * b := hab
    exact sub_eq_zero.mp (hzero _ (by linear_combination hab'))
  have hflat : Module.Flat A E := inferInstance
  have ht : IsSMulRegular E (algebraMap A E t₀) := ht₀.of_flat
  have hkerIR : RingHom.ker ir.toRingHom =
      (RingHom.ker (algebraMap A N)).map (algebraMap A E) := by
    apply le_antisymm
    · intro x hx
      let μ : A ⊗[A] E →ₐ[A] E :=
        Algebra.TensorProduct.lift (Algebra.ofId A E) (AlgHom.id A E) fun _ _ => .all _ _
      let mkA : A →ₐ[A] N := Algebra.ofId A N
      have hmem : (1 : A) ⊗ₜ[A] x ∈
          RingHom.ker (Algebra.TensorProduct.map mkA (AlgHom.id A E)) := by
        rw [RingHom.mem_ker, Algebra.TensorProduct.map_tmul, map_one]
        exact hx
      rw [Algebra.TensorProduct.rTensor_ker mkA hsurj] at hmem
      have hμ := Ideal.mem_map_of_mem μ.toRingHom hmem
      have hx' : μ.toRingHom ((1 : A) ⊗ₜ[A] x) = x := by simp [μ]
      rw [hx'] at hμ
      refine (Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr ?_)) hμ
      intro a ha
      have ha' : a ∈ RingHom.ker (algebraMap A N) := ha
      have hval : μ.toRingHom ((Algebra.TensorProduct.includeLeft : A →ₐ[A] A ⊗[A] E) a) =
          algebraMap A E a := by simp [μ, Algebra.ofId_apply]
      refine Ideal.mem_comap.2 (Ideal.mem_comap.2 ?_)
      rw [hval]
      exact Ideal.mem_map_of_mem _ ha'
    · refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
      refine Ideal.mem_comap.mpr ?_
      rw [RingHom.mem_ker]
      have ha' : algebraMap A N a = 0 := ha
      change ir (algebraMap A E a) = 0
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A N (N ⊗[A] E), ha', map_zero]
  have hker : RingHom.ker π = Ideal.span {algebraMap A E t₀} := by
    have h1 : RingHom.ker π = RingHom.ker ir.toRingHom := by
      ext x
      simp only [RingHom.mem_ker]
      exact EmbeddingLike.map_eq_zero_iff (f := eq)
    have h2 : RingHom.ker (algebraMap A N) = Ideal.span {t₀} := TauCeti.NodeAlgebra.ker_mk h
    rw [h1, hkerIR, h2, Ideal.map_span, Set.image_singleton]
  obtain ⟨hreg, hconormal⟩ := principal_regular_chart π hπ _ ht hker
  have hE1 : Etale (Spec.map (CommRingCat.ofHom (algebraMap A E))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hE)
  have hE2 : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U.1) R'))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  have hA : SmoothOfRelativeDimension 2 (Spec.map (CommRingCat.ofHom (algebraMap R' A))) :=
    CoordinateSubspace.smoothOfRelativeDimension_Spec_map_algebraMap_mvPolynomial R' 2
  have hcO : IsOpenImmersion c := IsAffineOpen.isOpenImmersion_fromSpec U.2
  let c' : Spec (CommRingCat.of Γ(S, U.1)) ⟶ S := c
  have hc0 : SmoothOfRelativeDimension 0 c' := by
    have : IsOpenImmersion c' := hcO
    infer_instance
  let p : Spec (CommRingCat.of E) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap A E)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R' A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U.1) R')) ≫ c'
  have hp : SmoothOfRelativeDimension 2 p := by
    have h34 : SmoothOfRelativeDimension (0 + 0)
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U.1) R')) ≫ c') := inferInstance
    have h234 : SmoothOfRelativeDimension (2 + (0 + 0))
        (Spec.map (CommRingCat.ofHom (algebraMap R' A)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U.1) R')) ≫ c') := inferInstance
    have h1234 : SmoothOfRelativeDimension (0 + (2 + (0 + 0))) p := inferInstance
    exact h1234
  let g' : Spec (CommRingCat.of T) ⟶ Y := g ≫ pullback.fst (q ≫ f) c
  have hge : Etale (g' ≫ q) := by
    have := hg
    have : IsOpenImmersion (pullback.fst (q ≫ f) c) := inferInstance
    infer_instance
  have hr1 : Spec.map (CommRingCat.ofHom π) ≫ Spec.map (CommRingCat.ofHom (algebraMap A E)) =
      ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap A N)) := by
    rw [← hφ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext hπA)
  have hr2 : Spec.map (CommRingCat.ofHom (algebraMap A N)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R' A)) = Spec.algebraMap R' N := by
    rw [← Spec.map_comp]
    change _ = Spec.map (CommRingCat.ofHom (algebraMap R' N))
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r => (TauCeti.NodeAlgebra.mk h).commutes r)
  have hcomm : Spec.map (CommRingCat.ofHom π) ≫ p = (g' ≫ q) ≫ f := by
    calc Spec.map (CommRingCat.ofHom π) ≫ p
        = (Spec.map (CommRingCat.ofHom π) ≫ Spec.map (CommRingCat.ofHom (algebraMap A E))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R' A)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U.1) R')) ≫ c' := by
          simp only [p, Category.assoc]
      _ = ψ ≫ (Spec.map (CommRingCat.ofHom (algebraMap A N)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R' A))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U.1) R')) ≫ c' := by
          rw [hr1]
          simp only [Category.assoc]
      _ = (ψ ≫ Spec.algebraMap R' N ≫ Spec.algebraMap Γ(S, U.1) R') ≫ c' := by
          rw [hr2]
          simp only [Category.assoc]
      _ = (g ≫ pullback.snd (q ≫ f) c) ≫ c := by
          rw [← hbase]
          rfl
      _ = (g' ≫ q) ≫ f := by
          simp only [g', Category.assoc]
          rw [← pullback.condition]
  refine ⟨{ W := Spec (CommRingCat.of T), e := g' ≫ q, etale := hge, P := Spec (CommRingCat.of E),
            p := p, d := 2, positive := by norm_num, smooth := hp,
            i := Spec.map (CommRingCat.ofHom π), regular := hreg, comm := hcomm,
            conormalRank := hconormal }, g', rfl, y₀, ?_⟩
  change (pullback.fst (q ≫ f) c) (g y₀) = y
  rw [hgy, hxy]

end HodgeAtoms
