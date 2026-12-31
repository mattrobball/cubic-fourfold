module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- The span of the weight-`w` monomials of degree `n` in the symmetric algebra of the sections
of `E` over an affine open `W`: products of generators `ι (s_i)` where `s_i` is a section of the
character weight summand of weight `b_i` and the weights sum to `w`. -/
@[blueprint "weight_monomial_span"]
def weightMonomialSpan {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R])
    [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite) (n : ℕ) (w : ℤ) :
    Submodule Γ(X, W.toOpens) (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) :=
  Submodule.span Γ(X, W.toOpens)
    {x | ∃ l : List (Σ b : ℤ, Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
      l.length = n ∧ (l.map Sigma.fst).sum = w ∧
      (l.map fun a ↦ SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
        (Scheme.Modules.Hom.app (Wd.summand a.1).ι W.toOpens a.2)).prod = x}

/-- The weight monomial span is the span of the weight-`w` monomials of degree `n`. -/
theorem weightMonomialSpan_eq_span {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R])
    [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite) (n : ℕ) (w : ℤ) :
    weightMonomialSpan p E L haq Wd W n w =
      Submodule.span Γ(X, W.toOpens)
        {x | ∃ l : List (Σ b : ℤ, Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
          l.length = n ∧ (l.map Sigma.fst).sum = w ∧
          (l.map fun a ↦ SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
            (Scheme.Modules.Hom.app (Wd.summand a.1).ι W.toOpens a.2)).prod = x} := by
  unfold weightMonomialSpan
  rfl

/-- Decomposition of a homogeneous element into weight parts: every element of the degree-`n`
homogeneous submodule of the symmetric algebra of the sections of `E` over an affine open is a
finite sum of elements of the weight monomial spans. -/
@[blueprint "weight_monomial_decomposition"]
theorem exists_weightMonomial_decomposition {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite)
    {n : ℕ} {x : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)}
    (hx : x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, W.toOpens)
      Γ(E, W.toOpens) n) :
    ∃ (s : Finset ℤ) (Tw : ℤ → SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)),
      x = ∑ w ∈ s, Tw w ∧ (∀ w, Tw w ∈ weightMonomialSpan p E L haq Wd W n w) ∧
        ∀ w ∉ s, Tw w = 0 := by
  obtain ⟨ρ, κ, hκ1, hκ2, hκ3, hκ4⟩ := Wd.on_affines
  -- Sections over `W` decompose into weight summand pieces.
  have hmdecomp : ∀ s0 : Γ(E, W.toOpens), ∃ t : Finset ℤ,
      s0 = ∑ b ∈ t, Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens
        (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens s0) := by
    intro s0
    letI : X.Over (S[R]) := ⟨p⟩
    letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U ↦
      letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
    letI : TauCeti.Comodule R (MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ)))
        ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
          ⟨W.toOpens, W.property⟩) :=
      ρ ⟨W.toOpens, W.property⟩
    obtain ⟨t, -, ht⟩ := comodule_eq_sum_weightProj_rankOne (R := R)
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩)
      (s0 : (fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩)
    refine ⟨t, ht.trans ?_⟩
    apply Finset.sum_congr rfl
    intro b _
    have hb := hκ4 b ⟨W.toOpens, W.property⟩
      (s0 : (fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩)
    exact hb.symm
  -- Appending a summand generator raises the span degree and weight.
  have happend : ∀ {n : ℕ} {w : ℤ}
      {y : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)}
      (hy : y ∈ weightMonomialSpan p E L haq Wd W n w) (b : ℤ)
      (s0 : Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
      SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
          (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s0) * y ∈
        weightMonomialSpan p E L haq Wd W (n + 1) (b + w) := by
    intro n w y hy b s0
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l, hl1, hl2, hl3⟩ := hz
      apply Submodule.subset_span
      refine ⟨⟨b, s0⟩ :: l, ?_, ?_, ?_⟩
      · simp [hl1]
      · simp [hl2, add_comm]
      · simp [hl3]
    | zero => simp
    | add z1 z2 _ _ ih1 ih2 =>
      rw [mul_add]
      exact Submodule.add_mem _ ih1 ih2
    | smul r z _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r ih
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    refine ⟨{0}, fun w ↦ if w = 0 then algebraMap Γ(X, W.toOpens)
      (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) r else 0, ?_, ?_, ?_⟩
    · simp
    · intro w
      by_cases hw : w = 0
      · subst hw
        simp only [if_pos rfl]
        have h1mem : (1 : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) ∈
            weightMonomialSpan p E L haq Wd W 0 0 := by
          apply Submodule.subset_span
          exact ⟨[], rfl, rfl, rfl⟩
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r h1mem
      · simp only [hw, if_false]
        exact Submodule.zero_mem _
    · intro w hw
      have hw0 : w ≠ 0 := by
        simp only [Finset.mem_singleton] at hw
        exact hw
      simp [hw0]
  | add z1 z2 i _ _ ih1 ih2 =>
    obtain ⟨s1, T1, h1eq, h1mem, h1zero⟩ := ih1
    obtain ⟨s2, T2, h2eq, h2mem, h2zero⟩ := ih2
    refine ⟨s1 ∪ s2, fun w ↦ T1 w + T2 w, ?_, ?_, ?_⟩
    · rw [h1eq, h2eq]
      simp only [Finset.sum_add_distrib]
      have e1 : ∑ w ∈ s1 ∪ s2, T1 w = ∑ w ∈ s1, T1 w :=
        (Finset.sum_subset Finset.subset_union_left fun w _ hw ↦ h1zero w hw).symm
      have e2 : ∑ w ∈ s1 ∪ s2, T2 w = ∑ w ∈ s2, T2 w :=
        (Finset.sum_subset Finset.subset_union_right fun w _ hw ↦ h2zero w hw).symm
      rw [e1, e2]
    · intro w
      exact Submodule.add_mem _ (h1mem w) (h2mem w)
    · intro w hw
      rw [Finset.mem_union] at hw
      push_neg at hw
      simp [h1zero w hw.1, h2zero w hw.2]
  | mem_mul m hm i z hz ih =>
    obtain ⟨m0, rfl⟩ := hm
    obtain ⟨s, Tw, hzeq, hTwmem, hTwzero⟩ := ih
    obtain ⟨t, hmt⟩ := hmdecomp m0
    set term : ℤ → ℤ → SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) :=
      fun w b ↦ SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
        (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens
          (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens m0)) * Tw w with hterm
    refine ⟨(s ×ˢ t).image (fun p ↦ p.1 + p.2),
      fun u ↦ ∑ p ∈ (s ×ˢ t).filter (fun p ↦ p.1 + p.2 = u), term p.1 p.2, ?_, ?_, ?_⟩
    · have hsum : ∑ u ∈ (s ×ˢ t).image (fun p ↦ p.1 + p.2),
          ∑ p ∈ (s ×ˢ t).filter (fun p ↦ p.1 + p.2 = u), term p.1 p.2 =
          ∑ p ∈ s ×ˢ t, term p.1 p.2 := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_ite_eq _ (p.1 + p.2) (fun _ ↦ term p.1 p.2)]
        simp [Finset.mem_image.mpr ⟨p, hp, rfl⟩]
      rw [hsum, Finset.sum_product]
      have ei : SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) m0 =
          ∑ b ∈ t, SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
            (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens
              (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens m0)) := by
        rw [← map_sum]
        congr 1
      rw [show SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) m0 * z =
          (∑ b ∈ t, SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
            (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens
              (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens m0))) *
          (∑ w ∈ s, Tw w) by rw [ei, hzeq]]
      rw [Finset.sum_mul_sum, Finset.sum_comm]
    · intro u
      apply Submodule.sum_mem
      intro p hp
      rw [Finset.mem_filter] at hp
      have htermem := happend (hTwmem p.1) p.2
        (Scheme.Modules.Hom.app (Wd.projection p.2) W.toOpens m0)
      have hpeq : p.2 + p.1 = u := by rw [add_comm]; exact hp.2
      rw [hpeq] at htermem
      show SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
          (Scheme.Modules.Hom.app (Wd.summand p.2).ι W.toOpens
            (Scheme.Modules.Hom.app (Wd.projection p.2) W.toOpens m0)) * Tw p.1 ∈ _
      exact htermem
    · intro u hu
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_filter] at hp
      have hmem : u ∈ (s ×ˢ t).image (fun p ↦ p.1 + p.2) :=
        Finset.mem_image.mpr ⟨p, hp.1, hp.2⟩
      exact absurd hmem hu

/-- The coaction on a symmetric algebra induced by an `R`-linear coaction `ρ` on the module
which is linear over the base ring `B` acting on the first tensor factor. -/
@[blueprint "symmetric_weight_coaction"]
noncomputable def symmetricWeightCoaction {R B H : Type} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing H] [Algebra R H] {M : Type} [AddCommGroup M] [Module B M]
    [Module R M] [IsScalarTower R B M]
    (ρ : M →ₗ[R] M ⊗[R] H) (hρB : ∀ (b : B) (m : M), ρ (b • m) = b • ρ m) :
    SymmetricAlgebra B M →ₐ[B] SymmetricAlgebra B M ⊗[R] H :=
  SymmetricAlgebra.lift
    { toFun := fun m ↦ TensorProduct.map ((SymmetricAlgebra.ι B M).restrictScalars R) LinearMap.id (ρ m)
      map_add' := fun m₁ m₂ ↦ by simp [map_add]
      map_smul' := fun b m ↦ by
        have h1 : ∀ t : M ⊗[R] H,
            TensorProduct.map ((SymmetricAlgebra.ι B M).restrictScalars R) LinearMap.id (b • t) =
              b • TensorProduct.map ((SymmetricAlgebra.ι B M).restrictScalars R) LinearMap.id t := by
          intro t
          induction t using TensorProduct.inductionOn with
          | tmul x z =>
            simp [TensorProduct.map_tmul, TensorProduct.smul_tmul', map_smul]
          | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
        simp only [RingHom.id_apply]
        rw [hρB b m, h1] }


/-- The symmetric weight coaction on a generator is the tensor product map applied to
the coaction on the generator. -/
theorem symmetricWeightCoaction_ι {R B H : Type} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing H] [Algebra R H] {M : Type} [AddCommGroup M] [Module B M]
    [Module R M] [IsScalarTower R B M]
    (ρ : M →ₗ[R] M ⊗[R] H) (hρB : ∀ (b : B) (m : M), ρ (b • m) = b • ρ m) (m : M) :
    symmetricWeightCoaction ρ hρB (SymmetricAlgebra.ι B M m) =
      TensorProduct.map ((SymmetricAlgebra.ι B M).restrictScalars R) LinearMap.id (ρ m) := by
  simp [symmetricWeightCoaction]

/-- The coaction of a monomial is the tensor product of the monomial with the product of the
classical factors of its factors, when each factor is a weight vector. -/
@[blueprint "symmetric_weight_coaction_monomial"]
theorem symmetricWeightCoaction_prod_ι {R B H : Type} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing H] [Algebra R H] {M : Type} [AddCommGroup M] [Module B M]
    [Module R M] [IsScalarTower R B M]
    (ρ : M →ₗ[R] M ⊗[R] H) (hρB : ∀ (b : B) (m : M), ρ (b • m) = b • ρ m)
    {α : Type} (l : List α) (m : α → M) (χ : α → H)
    (hρm : ∀ i, ρ (m i) = m i ⊗ₜ[R] χ i) :
    symmetricWeightCoaction ρ hρB ((l.map fun i ↦ SymmetricAlgebra.ι B M (m i)).prod) =
      ((l.map fun i ↦ SymmetricAlgebra.ι B M (m i)).prod) ⊗ₜ[R] (l.map χ).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one]
    exact Algebra.TensorProduct.one_def
  | cons i l ih =>
    have hι : symmetricWeightCoaction ρ hρB (SymmetricAlgebra.ι B M (m i)) =
        SymmetricAlgebra.ι B M (m i) ⊗ₜ[R] χ i := by
      simp [symmetricWeightCoaction, hρm i, TensorProduct.map_tmul]
    simp only [List.map_cons, List.prod_cons, map_mul, ih, hι, Algebra.TensorProduct.tmul_mul_tmul]

/-- The coaction of an element of a weight monomial span is the tensor product of the element
with the rank-one character of its weight, when the coaction on sections sends each weight
summand section tensored with the corresponding character. -/
@[blueprint "weight_monomial_span_coaction"]
theorem symmetricWeightCoaction_eq_tmul_of_mem_weightMonomialSpan {R : Type} [CommRing R]
    {X : Scheme} (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules)
    [E.IsQuasicoherent] (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite) :
    letI : X.Over (S[R]) := { hom := p }
    letI : Algebra R Γ(X, W.toOpens) :=
      RingHom.toAlgebra ((X.baseRingToStructurePresheaf R).app (op W.toOpens)).hom
    letI : Module R Γ(E, W.toOpens) :=
      Module.compHom _ ((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
        (op W.toOpens)).hom
    letI : IsScalarTower R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
      ⟨fun r b m ↦ by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_smul]
        rfl⟩
    letI : SMulCommClass R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
      ⟨fun r b m ↦ smul_comm (algebraMap R Γ(X, W.toOpens) r) b m⟩
    ∀ (ρ : Γ(E, W.toOpens) →ₗ[R] Γ(E, W.toOpens) ⊗[R]
      MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))
    (hρB : ∀ (b : Γ(X, W.toOpens)) (m : Γ(E, W.toOpens)), ρ (b • m) = b • ρ m)
    (hρincl : ∀ (b : ℤ) (s : Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
      ρ (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s) =
        Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s ⊗ₜ[R]
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R))
    {n : ℕ} {w : ℤ} {x : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)}
    (hx : x ∈ weightMonomialSpan p E L haq Wd W n w),
    symmetricWeightCoaction ρ hρB x =
      x ⊗ₜ[R] MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w))
        (1 : R) := by
  intro ρ hρB hρincl n w x hx
  letI : X.Over (S[R]) := { hom := p }
  letI : Algebra R Γ(X, W.toOpens) :=
    RingHom.toAlgebra ((X.baseRingToStructurePresheaf R).app (op W.toOpens)).hom
  letI : Module R Γ(E, W.toOpens) :=
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op W.toOpens)).hom
  letI : IsScalarTower R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    ⟨fun r b m ↦ by
      show (((X.baseRingToStructurePresheaf R).app (Opposite.op W.toOpens)).hom r * b) • m =
        ((X.baseRingToStructurePresheaf R).app (Opposite.op W.toOpens)).hom r • (b • m)
      rw [mul_smul]⟩
  letI : SMulCommClass R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    ⟨fun r b m ↦ by
      show ((X.baseRingToStructurePresheaf R).app (Opposite.op W.toOpens)).hom r • (b • m) =
        b • (((X.baseRingToStructurePresheaf R).app (Opposite.op W.toOpens)).hom r • m)
      rw [← mul_smul, ← mul_smul, mul_comm]⟩
  letI : Module R (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) :=
    Algebra.toModule
  classical
  have hχprod : ∀ l : List (Σ b : ℤ, Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
      (l.map fun a ↦ (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) a.1)) (1 : R) :
        MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))).prod =
      (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (l.map Sigma.fst).sum)) (1 : R) :
        MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, Finsupp.single_zero, ofAdd_zero]
      exact MonoidAlgebra.one_def.symm
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.sum_cons]
      exact (MonoidAlgebra.single_mul_single _ _ _ _).trans
        ((congrArg (fun g ↦ MonoidAlgebra.single g (1 * 1))
          ((ofAdd_add _ _).symm.trans (congrArg Multiplicative.ofAdd (Finsupp.single_add _ _ _).symm))).trans
          (congrArg _ (mul_one (1 : R))))
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, -, hl2, hl3⟩ := hz
    rw [← hl3]
    rw [symmetricWeightCoaction_prod_ι ρ hρB l
      (fun a ↦ Scheme.Modules.Hom.app (Wd.summand a.1).ι W.toOpens a.2)
      (fun a ↦ MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) a.1))
        (1 : R)) fun a ↦ hρincl a.1 a.2]
    simp only [hχprod l, hl2]
    rfl
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add z1 z2 _ _ ih1 ih2 =>
    rw [map_add, ih1, ih2, TensorProduct.add_tmul]
  | smul r z _ ih =>
    rw [map_smul, ih, TensorProduct.smul_tmul']

/-- The comodule coaction on the sections of `E` over an affine open from a character weight
decomposition is linear over the coordinate ring of the open (acting on the first tensor
factor), sends each weight summand section tensored with its character, and is intertwined with
the linearization by the comparison isomorphism `κ`. -/
@[blueprint "symmetric_weight_coaction_data"]
theorem exists_symmetricWeightCoaction_data {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite) :
    let q : (G[R] ⊗ Over.mk p).left ⟶ X :=
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
    let π : (G[R] ⊗ Over.mk p).left ⟶ (G[R]).left :=
      (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))
    let hG : (G[R]).left = Spec (CommRingCat.of
        (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left R
        (TauCeti.SplitTorus.characterGroup (Fin 1))
    letI : Module R ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩) :=
      (fun U : X.Opens ↦
        letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
        (Module.compHom (E.val.obj (op U))
          ((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app (op U)).hom :
          Module R (E.val.obj (op U)))) W.toOpens
    letI : Module R Γ(E, W.toOpens) :=
      Module.compHom _ ((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
        (op W.toOpens)).hom
    letI : Module R (((fun U : {U : X.Opens // IsAffineOpen U} ↦
            ((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U.1)))
          ⟨W.toOpens, W.property⟩)) :=
      (fun U : X.Opens ↦
        letI : Module Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ U)
            (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) :=
          (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))).isModule
        (Module.compHom (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U)))
          ((@Scheme.baseRingToStructurePresheaf R _ (G[R] ⊗ Over.mk p).left
            { hom := (G[R] ⊗ Over.mk p).hom }).app (op (q ⁻¹ᵁ U))).hom :
          Module R (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))))) W.toOpens
    letI : Algebra R Γ(X, W.toOpens) :=
      RingHom.toAlgebra (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
        (op W.toOpens)).hom)
    letI : SMulCommClass R Γ(X, W.toOpens)
        ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
          ⟨W.toOpens, W.property⟩) :=
      ⟨fun r b m ↦ smul_comm (algebraMap R Γ(X, W.toOpens) r) b m⟩
    ∃ (ρ : ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
          ⟨W.toOpens, W.property⟩) →ₗ[R]
        ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
          ⟨W.toOpens, W.property⟩) ⊗[R]
        MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))
      (κ : (((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
            ⟨W.toOpens, W.property⟩) ⊗[R]
          MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) ≃ₗ[R]
        (((fun U : {U : X.Opens // IsAffineOpen U} ↦
            ((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U.1)))
          ⟨W.toOpens, W.property⟩))),
      (∀ (b : Γ(X, W.toOpens)) (m : Γ(E, W.toOpens)), ρ (b • m) = b • ρ m) ∧
      (∀ (b : ℤ) (s : Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
        ρ ((Scheme.Modules.sectionsFunctor W.toOpens).map (Wd.summand b).ι s) =
          (show ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
              ⟨W.toOpens, W.property⟩) from
            (Scheme.Modules.sectionsFunctor W.toOpens).map (Wd.summand b).ι s) ⊗ₜ[R]
            MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b))
              (1 : R)) ∧
      (∀ (s : Γ(E, W.toOpens))
        (z : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))),
        κ ((s : ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
            ⟨W.toOpens, W.property⟩)) ⊗ₜ[R] z) =
          (((G[R] ⊗ Over.mk p).left).presheaf.map ((q ⁻¹ᵁ W.toOpens).leTop.op)
            (π.appTop (hG.symm ▸
              (Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv z))) •
            (q.pullbackSections E W.toOpens s)) ∧
      (∀ s : Γ(E, W.toOpens),
        κ (ρ s) =
          L.pullbackIso.hom.app (q ⁻¹ᵁ W.toOpens)
            (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ W.toOpens)
              (q.pullbackSections E W.toOpens s))) := by
  obtain ⟨ρ, κ, hκ1, hκ2, hκ3, hκ4⟩ := Wd.on_affines
  letI : X.Over (S[R]) := { hom := p }
  letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U ↦
    letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  letI : TauCeti.Comodule R (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩) :=
    ρ ⟨W.toOpens, W.property⟩
  letI : SMulCommClass R Γ(X, W.toOpens)
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩) :=
    ⟨fun r b m ↦ by
      show (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
          (Opposite.op W.toOpens)).hom r) • (b • m) =
        b • (((( @Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
          (Opposite.op W.toOpens)).hom r) • m)
      rw [← mul_smul, ← mul_smul, mul_comm]⟩
  letI : (G[R] ⊗ Over.mk p).left.Over (S[R]) := { hom := (G[R] ⊗ Over.mk p).hom }
  letI : ∀ U : X.Opens, Module R
      (((Scheme.Modules.pullback
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E).val.obj
        (op (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U))) := fun U ↦
    letI : Module Γ((G[R] ⊗ Over.mk p).left,
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U)
        (((Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E).val.obj
          (op (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U))) :=
      (((Scheme.Modules.pullback
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E).val.obj
        (op (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U))).isModule
    Module.compHom _ (((G[R] ⊗ Over.mk p).left.baseRingToStructurePresheaf R).app
      (op (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U))).hom
  refine ⟨(ρ ⟨W.toOpens, W.property⟩).coact, ?_, ?_, ?_, ?_, ?_⟩
  · convert κ ⟨W.toOpens, W.property⟩ using 2
  · -- The coaction is linear over the coordinate ring, via the weight projections.
    intro b s0
    letI : Module R Γ(E, W.toOpens) :=
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op W.toOpens)).hom
    letI : TauCeti.Comodule R (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))
        Γ(E, W.toOpens) :=
      ρ ⟨W.toOpens, W.property⟩
    letI : SMulCommClass R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
      ⟨fun r b₁ m ↦ by
        show ((X.baseRingToStructurePresheaf R).app (Opposite.op W.toOpens)).hom r • (b₁ • m) =
          b₁ • (((X.baseRingToStructurePresheaf R).app (Opposite.op W.toOpens)).hom r • m)
        rw [← mul_smul, ← mul_smul, mul_comm]⟩
    apply (TauCeti.Comodule.tensorCoeffEquiv R (TauCeti.SplitTorus.characterGroup (Fin 1))
      Γ(E, W.toOpens)).injective
    ext g
    simp only [TauCeti.Comodule.tensorCoeffEquiv_apply]
    have hwp : ∀ v : Γ(E, W.toOpens),
        LinearMap.tensorComponent (TauCeti.Comodule.monoidCoeff R
          (TauCeti.SplitTorus.characterGroup (Fin 1)) g) (TauCeti.Comodule.coact v) =
        TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
          Γ(E, W.toOpens) g v :=
      fun v ↦ (TauCeti.Comodule.weightProj_apply g v).symm
    have htc : ∀ t : Γ(E, W.toOpens) ⊗[R]
        MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)),
        LinearMap.tensorComponent (TauCeti.Comodule.monoidCoeff R
          (TauCeti.SplitTorus.characterGroup (Fin 1)) g) (b • t) =
        b • LinearMap.tensorComponent (TauCeti.Comodule.monoidCoeff R
          (TauCeti.SplitTorus.characterGroup (Fin 1)) g) t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul v z =>
        rw [TensorProduct.smul_tmul', LinearMap.tensorComponent_tmul,
          LinearMap.tensorComponent_tmul, smul_comm]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]
    set b₀ : ℤ := Multiplicative.toAdd g 0 with hb₀def
    have hg : Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b₀) = g := by
      apply Multiplicative.toAdd.injective
      refine Finsupp.ext fun i ↦ ?_
      fin_cases i
      show (Finsupp.single (0 : Fin 1) b₀) 0 = (Multiplicative.toAdd g) 0
      rw [Finsupp.single_eq_same]
    have e1 : TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
        Γ(E, W.toOpens) (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b₀)) (b • s0) =
        Scheme.Modules.Hom.app (Wd.summand b₀).ι W.toOpens
          (Scheme.Modules.Hom.app (Wd.projection b₀) W.toOpens (b • s0)) :=
      (hκ4 b₀ ⟨W.toOpens, W.property⟩ (b • s0)).symm
    have e2 : TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
        Γ(E, W.toOpens) (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b₀)) s0 =
        Scheme.Modules.Hom.app (Wd.summand b₀).ι W.toOpens
          (Scheme.Modules.Hom.app (Wd.projection b₀) W.toOpens s0) :=
      (hκ4 b₀ ⟨W.toOpens, W.property⟩ s0).symm
    calc ((TauCeti.Comodule.tensorCoeffEquiv R (TauCeti.SplitTorus.characterGroup (Fin 1))
            Γ(E, W.toOpens)) (TauCeti.Comodule.coact (b • s0))) g
        = TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
            Γ(E, W.toOpens) g (b • s0) :=
          (TauCeti.Comodule.tensorCoeffEquiv_apply _ _).trans
            (TauCeti.Comodule.weightProj_apply g (b • s0)).symm
      _ = TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
            Γ(E, W.toOpens)
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b₀)) (b • s0) := by
          rw [← hg]
          try rfl
      _ = b • TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
            Γ(E, W.toOpens)
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b₀)) s0 := by
          rw [e1]
          exact (congrArg (Scheme.Modules.Hom.app (Wd.summand b₀).ι W.toOpens)
            (Scheme.Modules.Hom.app_smul (Wd.projection b₀) b s0)).trans
            ((Scheme.Modules.Hom.app_smul (Wd.summand b₀).ι b _).trans
              (congrArg (b • ·) e2.symm))
          try rfl
      _ = b • TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
            Γ(E, W.toOpens) g s0 :=
          congrArg (fun w ↦ b • TauCeti.Comodule.weightProj R
            (TauCeti.SplitTorus.characterGroup (Fin 1)) Γ(E, W.toOpens) w s0) hg
      _ = b • LinearMap.tensorComponent (TauCeti.Comodule.monoidCoeff R
            (TauCeti.SplitTorus.characterGroup (Fin 1)) g)
            (TauCeti.Comodule.coact s0) := by
          rw [TauCeti.Comodule.weightProj_apply]
      _ = ((TauCeti.Comodule.tensorCoeffEquiv R (TauCeti.SplitTorus.characterGroup (Fin 1))
            Γ(E, W.toOpens)) (b • TauCeti.Comodule.coact s0)) g :=
          (htc (TauCeti.Comodule.coact s0)).symm.trans
            (TauCeti.Comodule.tensorCoeffEquiv_apply _ _).symm
  · -- A weight summand section is a weight vector for the coaction.
    intro b s
    have hs_mem : Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s ∈
        TauCeti.DiagonalizableGroup.weightSpace
          ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
            ⟨W.toOpens, W.property⟩)
          (CoalgHom.id R (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) := by
      have hmem : Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s ∈
          Set.range (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens) := ⟨s, rfl⟩
      rw [hκ3 b ⟨W.toOpens, W.property⟩] at hmem
      exact hmem
    have hcoact := (@TauCeti.DiagonalizableGroup.mem_weightSpace R _
      (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) _ _ _ _
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩)
      _ _ _ (CoalgHom.id R (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))
      (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b))
      (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s)).mp hs_mem
    simp at hcoact
    exact hcoact
  · intro s z
    exact hκ1 ⟨W.toOpens, W.property⟩ s z
  · intro s
    exact hκ2 ⟨W.toOpens, W.property⟩ s
