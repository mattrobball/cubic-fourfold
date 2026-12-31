module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.dt_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory Opposite
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- A chart point over `T` at which only the weight `β` occurs contains every weight monomial of
degree `e` whose weight is not `β * e`. -/
private theorem mem_of_weightMonomialSpan_ne {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (T : X.affineOpens) {β w : ℤ} {e : ℕ}
    (q : affineProjectiveBundle Γ(X, T) Γ(E, T))
    (hocc : occurringCharacterWeights p E L haq Wd
      ((projectiveBundleGluingData E).cover.f T q) = {β})
    (hw : w ≠ β * (e : ℤ))
    (t : SymmetricAlgebra Γ(X, T) Γ(E, T))
    (ht : t ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ e w) :
    t ∈ q.asHomogeneousIdeal.toIdeal := by
  rw [weightMonomialSpan_eq_span p E L haq Wd ⟨T.1, T.2⟩ e w] at ht
  refine Submodule.span_le (p := q.asHomogeneousIdeal.toIdeal.restrictScalars Γ(X, T)) |>.mpr
    ?_ ht
  rintro x ⟨l, hlen, hsum, rfl⟩
  have hex : ∃ a ∈ l, a.1 ≠ β := by
    by_contra hcon
    push Not at hcon
    apply hw
    have h1 : l.map Sigma.fst = List.replicate e β := by
      rw [List.eq_replicate_iff]
      refine ⟨by rw [List.length_map, hlen], fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact hcon a ha
    rw [← hsum, h1, List.sum_replicate, nsmul_eq_mul, mul_comm]
  obtain ⟨a, ha, hne⟩ := hex
  have hmem : SymmetricAlgebra.ι Γ(X, T) Γ(E, T)
      (Scheme.Modules.Hom.app (Wd.summand a.1).ι T a.2) ∈ q.asHomogeneousIdeal.toIdeal := by
    by_contra hnot
    have h : a.1 ∈ occurringCharacterWeights p E L haq Wd
        ((projectiveBundleGluingData E).cover.f T q) :=
      (mem_occurringCharacterWeights_iff p E L haq Wd _ a.1).mpr ⟨T, q, rfl, a.2, hnot⟩
    rw [hocc] at h
    exact hne (Set.mem_singleton_iff.mp h)
  exact Ideal.mem_of_dvd _ (List.dvd_prod (List.mem_map.mpr ⟨a, ha, rfl⟩)) hmem

/-- A weight monomial of degree `n` is homogeneous of degree `n`. -/
theorem weightMonomialSpan_le_grading {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (T : X.affineOpens) (n : ℕ) (w : ℤ)
    (t : SymmetricAlgebra Γ(X, T) Γ(E, T))
    (ht : t ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ n w) :
    t ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) n := by
  rw [weightMonomialSpan_eq_span p E L haq Wd ⟨T.1, T.2⟩ n w] at ht
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hlen, -, rfl⟩ := hx
    have h := SetLike.list_prod_map_mem_graded
      (A := SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) l (fun _ => (1 : ℕ))
      (fun a => SymmetricAlgebra.ι Γ(X, T) Γ(E, T)
        (Scheme.Modules.Hom.app (Wd.summand a.1).ι T a.2))
      (fun a _ => TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ _)
    have hn : (l.map fun _ => (1 : ℕ)).sum = n := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, hlen]
    rw [hn] at h
    exact h
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem (SymmetricAlgebra.grading Γ(X, T) Γ(E, T) n) a hx

/-- Every function on `D_T(s)`, for `s` of degree one, is a ratio `t / s ^ e` with `e > 0`. -/
private theorem exists_eq_chartRatioSection {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    (T : X.affineOpens) (s : SymmetricAlgebra Γ(X, T) Γ(E, T))
    (hs : s ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) 1)
    (F : Γ(E.projectiveBundle, chartBasicOpen E T s)) :
    ∃ (e : ℕ) (_ : 0 < e) (t : SymmetricAlgebra Γ(X, T) Γ(E, T))
      (ht : t ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) e),
      F = chartRatioSection E T one_pos s t hs ht := by
  haveI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
    (projectiveBundleGluingData E).cover.map_prop T
  have hle : Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
      (projectiveBundleGluingData E).cover.f T ⁻¹ᵁ chartBasicOpen E T s := by
    intro q hq
    exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩
  have hinj : Function.Injective (((projectiveBundleGluingData E).cover.f T).appLE
      (chartBasicOpen E T s) _ hle) := by
    have key : ∀ (W : E.projectiveBundle.Opens)
        (_ : W = ((projectiveBundleGluingData E).cover.f T) ''ᵁ
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s))
        (h : Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
          (projectiveBundleGluingData E).cover.f T ⁻¹ᵁ W),
        Function.Injective (((projectiveBundleGluingData E).cover.f T).appLE W _ h) := by
      rintro W rfl h
      have heq := Scheme.Hom.appIso_hom' ((projectiveBundleGluingData E).cover.f T)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
      exact heq ▸ (ConcreteCategory.bijective_of_isIso
        (((projectiveBundleGluingData E).cover.f T).appIso _).hom).injective
    exact key _ (chartBasicOpen_eq_image E T s) hle
  obtain ⟨g, hg⟩ : ∃ g, Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s g =
      ((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s) _ hle F :=
    ⟨(Proj.basicOpenIsoAway (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s hs one_pos).inv
      (((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s) _ hle F),
      Iso.inv_hom_id_apply
        (Proj.basicOpenIsoAway (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s hs one_pos) _⟩
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs g
  have ha' : a * s ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) (n + 1) := by
    have h := SetLike.mul_mem_graded ha hs
    rwa [smul_eq_mul, mul_one] at h
  refine ⟨n + 1, Nat.succ_pos n, a * s, ha', hinj ?_⟩
  rw [appLE_chartRatioSection E T one_pos s (a * s) hs ha', ← hg]
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, pow_one, pow_succ]
  ring

/-- Among functions on `D_T(s)` one can separate a point from a closed set by a weight monomial:
there is a weight-`β e` monomial `t` of degree `e` whose basic open `D_T(t)` contains the point
(if only the weight `β` occurs there) and no point of `Z ∩ D_T(s)` at which only `β` occurs. -/
@[blueprint "HodgeAtoms.exists_weightMonomial_separating"]
theorem exists_weightMonomial_separating {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (T : X.affineOpens)
    (s : SymmetricAlgebra Γ(X, T) Γ(E, T))
    (hs : s ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) 1) (β : ℤ)
    (Z : Set E.projectiveBundle) (hZ : IsClosed Z) (pt : E.projectiveBundle)
    (hpt : pt ∈ chartBasicOpen E T s) (hptZ : pt ∉ Z) :
    ∃ (e : ℕ) (t : SymmetricAlgebra Γ(X, T) Γ(E, T)), 0 < e ∧
      t ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ e (β * (e : ℤ)) ∧
      (occurringCharacterWeights p E L haq Wd pt = {β} → pt ∈ chartBasicOpen E T t) ∧
      ∀ y ∈ Z, y ∈ chartBasicOpen E T s →
        occurringCharacterWeights p E L haq Wd y = {β} → y ∉ chartBasicOpen E T t := by
  haveI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
    (projectiveBundleGluingData E).cover.map_prop T
  have hD : IsAffineOpen (chartBasicOpen E T s) :=
    isAffineOpen_chartBasicOpen E T one_pos s hs
  obtain ⟨F, hFle, hFpt⟩ := hD.exists_basicOpen_le
    (V := ⟨Zᶜ, hZ.isOpen_compl⟩) ⟨pt, hptZ⟩ hpt
  obtain ⟨e, he, a, ha, hF⟩ := exists_eq_chartRatioSection E T s hs F
  rw [hF, chartRatioSection_basicOpen E T one_pos he s a hs ha] at hFle hFpt
  obtain ⟨sW, Tw, hsum, hTw, hvan⟩ :=
    exists_weightMonomial_decomposition p E L haq Wd ⟨T.1, T.2⟩ (n := e) (x := a) ha
  refine ⟨e, Tw (β * (e : ℤ)), he, hTw _, ?_⟩
  have key : ∀ y : E.projectiveBundle, y ∈ chartBasicOpen E T s →
      occurringCharacterWeights p E L haq Wd y = {β} →
      (y ∈ chartBasicOpen E T a ↔ y ∈ chartBasicOpen E T (Tw (β * (e : ℤ)))) := by
    intro y hy hocc
    obtain ⟨q, hq, -⟩ := (mem_chartBasicOpen_iff E T s y).mp hy
    subst hq
    have hmem : ∀ x : SymmetricAlgebra Γ(X, T) Γ(E, T),
        (projectiveBundleGluingData E).cover.f T q ∈ chartBasicOpen E T x ↔
          x ∉ q.asHomogeneousIdeal.toIdeal := by
      intro x
      refine (mem_chartBasicOpen_iff E T x _).trans ?_
      constructor
      · rintro ⟨q', hq', hx⟩
        rwa [((projectiveBundleGluingData E).cover.f T).isOpenEmbedding.injective hq'] at hx
      · exact fun hx => ⟨q, rfl, hx⟩
    have hdiff : a - Tw (β * (e : ℤ)) ∈ q.asHomogeneousIdeal.toIdeal := by
      have hsum' : a = ∑ w ∈ insert (β * (e : ℤ)) sW, Tw w := by
        rw [← Finset.sum_subset (Finset.subset_insert (β * (e : ℤ)) sW) fun w _ hw => hvan w hw]
        exact hsum
      have h2 : a - Tw (β * (e : ℤ)) = ∑ w ∈ (insert (β * (e : ℤ)) sW).erase (β * (e : ℤ)), Tw w := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_insert_self _ _), ← hsum']
      rw [h2]
      exact Ideal.sum_mem _ fun w hw => mem_of_weightMonomialSpan_ne p E L haq Wd T q hocc
        (Finset.ne_of_mem_erase hw) _ (hTw w)
    refine (hmem a).trans (Iff.trans ?_ (hmem (Tw (β * (e : ℤ)))).symm)
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · have h' := Ideal.sub_mem _ h hdiff
      rwa [sub_sub_cancel] at h'
    · have h' := Ideal.add_mem _ hdiff h
      rwa [sub_add_cancel] at h'
  refine ⟨fun hocc => (key pt hpt hocc).mp hFpt.2, fun y hyZ hys hocc hyt => ?_⟩
  exact hFle ⟨hys, (key y hys hocc).mpr hyt⟩ hyZ

end HodgeAtoms
