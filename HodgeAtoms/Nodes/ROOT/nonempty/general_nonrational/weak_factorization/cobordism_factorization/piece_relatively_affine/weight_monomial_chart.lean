module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.dt_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.dt_open.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.weight_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_chart_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.occurring
import Hironaka.Algebra.SymmetricAlgebra.Away
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory Opposite
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- Restriction of sections to a smaller affine open sends weight monomials to weight monomials
of the same degree and weight. -/
@[blueprint "HodgeAtoms.hironakaGradedMap_mem_weightMonomialSpan"]
theorem hironakaGradedMap_mem_weightMonomialSpan {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) {T' T : X.affineOpens}
    (h : (T' : X.Opens) ≤ (T : X.Opens)) {n : ℕ} {w : ℤ}
    {x : SymmetricAlgebra Γ(X, T) Γ(E, T)}
    (hx : x ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ n w) :
    SymmetricAlgebra.hironakaGradedMap (X.presheaf.map (homOfLE h).op).hom
        (restrictSectionsSemilinear E h) x ∈
      weightMonomialSpan p E L haq Wd ⟨T'.1, T'.2⟩ n w := by
  rw [weightMonomialSpan_eq_span p E L haq Wd ⟨T.1, T.2⟩ n w] at hx
  rw [weightMonomialSpan_eq_span p E L haq Wd ⟨T'.1, T'.2⟩ n w]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, hw, rfl⟩ := hx
    refine Submodule.subset_span ⟨l.map fun a => ⟨a.1,
      (show X.Modules from (Wd.summand a.1).toSheafOfModules).presheaf.map (homOfLE h).op a.2⟩,
      by simpa using hl, by simpa [Function.comp_def] using hw, ?_⟩
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply]
    rw [SymmetricAlgebra.gradedMap_ι]
    rw [restrictSectionsSemilinear_apply]
    congr 1
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | smul c x _ ih =>
    rw [Algebra.smul_def, map_mul, SymmetricAlgebra.gradedMap_algebraMap, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ ih

/-- A point of `P(E)` over an affine open `T` at which the slope `n / N` lies between two
occurring weights lies in `D_T(t)` for a weight monomial `t` over `T` of slope `n / N`. -/
@[blueprint "HodgeAtoms.exists_weightMonomial_over_chart"]
theorem exists_weightMonomial_over_chart {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (pt : E.projectiveBundle) (T : X.affineOpens)
    (hpt : E.projectiveBundleπ pt ∈ (T : X.Opens)) {N : ℕ} (hN : 0 < N) {n : ℤ}
    (h : ∃ b ∈ occurringCharacterWeights p E L haq Wd pt,
      ∃ b' ∈ occurringCharacterWeights p E L haq Wd pt,
        (N : ℤ) * b ≤ n ∧ n ≤ (N : ℤ) * b') :
    ∃ (e : ℕ) (t : SymmetricAlgebra Γ(X, T) Γ(E, T)), 0 < e ∧
      t ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ (N * e) (n * (e : ℤ)) ∧
        pt ∈ chartBasicOpen E T t := by
  obtain ⟨b, hb, b', hb', h1, h2⟩ := h
  have hbase : E.projectiveBundleπ pt ∈ Set.range (X.directedAffineCover.f T) :=
    ⟨⟨E.projectiveBundleπ pt, hpt⟩, rfl⟩
  obtain ⟨q, rfl⟩ := projectiveBundle_chartRep T pt hbase
  have hmono : ∀ c : ℤ, c ∈ occurringCharacterWeights p E L haq Wd
      ((projectiveBundleGluingData E).cover.f T q) →
      ∃ u : SymmetricAlgebra Γ(X, T) Γ(E, T),
        u ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) 1 ∧
        u ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ 1 c ∧
        u ∉ q.asHomogeneousIdeal.toIdeal := by
    intro c hc
    obtain ⟨sec, hsec⟩ := (occurringCharacterWeights_chart_iff p E L haq Wd T q c).mp hc
    refine ⟨_, TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ _, ?_, hsec⟩
    rw [weightMonomialSpan_eq_span p E L haq Wd ⟨T.1, T.2⟩ 1 c]
    refine Submodule.subset_span ⟨[⟨c, sec⟩], rfl, ?_, ?_⟩
    · simp
    · simp
  obtain ⟨u, hu, huW, huq⟩ := hmono b hb
  obtain ⟨u', hu', huW', huq'⟩ := hmono b' hb'
  obtain ⟨e, t, he, htW, htq⟩ := exists_pow_mul_pow_weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩
    q hN h1 h2 hu hu' huW huW' huq huq'
  exact ⟨e, t, he, htW, (mem_chartBasicOpen_iff E T t _).mpr ⟨q, rfl, htq⟩⟩

end HodgeAtoms
