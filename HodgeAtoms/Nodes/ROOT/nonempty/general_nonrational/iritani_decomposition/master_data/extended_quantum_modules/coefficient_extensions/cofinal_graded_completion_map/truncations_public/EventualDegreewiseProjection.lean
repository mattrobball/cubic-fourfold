module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations

public section

open scoped DirectSum
open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings


section EventualDegreewiseProjection

variable {R P A I T : Type} [CommRing R] [Ring P] [Algebra R P] [Ring A] [Ring T]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg : ∀ a : R, algebraMap R P a ∈ G 0}
  {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}

/-- Agreement with all sufficiently large finite sums, after projection to each
homogeneous quotient of the target completion. -/
def EventualDegreewiseProjection
    (q : QuotientComponentProductData G K J alg mul)
    (asCompletion : T → degreewiseBulkCoordinateCompletion q)
    (terms : A → I → P) (F : A →+* T) : Prop :=
  ∀ x w n, Filter.EventuallyEq Filter.atTop
    (fun _ : Finset I => (q.quotientTower w).limπ n
      (degreewiseCompletionComponent q (asCompletion (F x)) w))
    (fun t : Finset I => (q.quotientTower w).limπ n (degreewiseCompletionComponent q
      (degreewiseCompletionCanonicalMap q (∑ i ∈ t, terms x i)) w))

/-- Evaluate agreement with finite sums degree by degree in the quotient towers. -/
theorem eventualDegreewiseProjection_iff
    (q : QuotientComponentProductData G K J alg mul)
    (asCompletion : T → degreewiseBulkCoordinateCompletion q)
    (terms : A → I → P) (F : A →+* T) :
    EventualDegreewiseProjection q asCompletion terms F ↔
      ∀ x w n, ∃ s : Finset I, ∀ t : Finset I, s ⊆ t →
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q (asCompletion (F x)) w) =
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q
            (degreewiseCompletionCanonicalMap q (∑ i ∈ t, terms x i)) w) := by
  constructor
  · intro h x w n
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (h x w n)
    exact ⟨s, fun t ht => hs t ht⟩
  · intro h x w n
    obtain ⟨s, hs⟩ := h x w n
    exact Filter.eventually_atTop.mpr ⟨s, fun t ht => hs t ht⟩

end EventualDegreewiseProjection

/-- An eventual formula in every quotient determines at most one ring map.
The same characterization holds after transporting the completion along an
equality of algebra objects. -/
theorem existsUnique_eventualDegreewiseProjection
    {R P A I : Type} [CommRing R] [Ring P] [Algebra R P] [Ring A]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg : ∀ a : R, algebraMap R P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg mul)
    (T : AlgCat R) (hT : degreewiseBulkCoordinateCompletion q = T)
    (terms : A → I → P) :
    (∃ F : A →+* degreewiseBulkCoordinateCompletion q,
      EventualDegreewiseProjection q id terms F) →
    ∃! F : A →+* T,
      EventualDegreewiseProjection q (fun y => hT.symm ▸ y) terms F := by
  subst T
  intro hex
  obtain ⟨F, hF⟩ := hex
  refine ⟨F, hF, ?_⟩
  intro H hH
  apply RingHom.ext
  intro x
  apply degreewiseCompletion_ext_of_limπ q
  intro w n
  obtain ⟨sF, hsF⟩ := (eventualDegreewiseProjection_iff q id terms F).mp hF x w n
  obtain ⟨sH, hsH⟩ := (eventualDegreewiseProjection_iff q id terms H).mp hH x w n
  classical
  exact (hsH (sF ∪ sH) Finset.subset_union_right).trans
    (hsF (sF ∪ sH) Finset.subset_union_left).symm

/-- Extend a graded, cofinally filtered algebra map to a series input with specified
finite quotient representatives. The resulting projections are the eventual images
of the finite sums in the raw target algebra. -/
theorem cofinalGradedCompletionMap_truncations
    {R : Type} [CommRing R]
    {P Q : Type} [Ring P] [Ring Q] [Algebra R P] [Algebra R Q]
    {GP : ℤ → Submodule R P} {GQ : ℤ → Submodule R Q}
    {KP : ∀ w : ℤ, ℕ → Submodule R (GP w)} {KQ : ∀ w : ℤ, ℕ → Submodule R (GQ w)}
    {JP : ℕ → Ideal P} {JQ : ℕ → Ideal Q}
    {algP : ∀ a : R, algebraMap R P a ∈ GP 0}
    {algQ : ∀ a : R, algebraMap R Q a ∈ GQ 0}
    {mulP : ∀ u v (x : GP u) (y : GP v), (x : P) * y ∈ GP (u + v)}
    {mulQ : ∀ u v (x : GQ u) (y : GQ v), (x : Q) * y ∈ GQ (u + v)}
    (sQ : QuotientComponentProductData GP KP JP algP mulP)
    (tQ : QuotientComponentProductData GQ KQ JQ algQ mulQ)
    (φ : P →ₐ[R] Q) (hφ : ∀ w (a : GP w), φ a.1 ∈ GQ w)
    (hcontrol : ∀ N, ∃ K, ∀ a ∈ JP K, φ a ∈ JQ N)
    {A I : Type} [Ring A]
    (series : A →+* degreewiseBulkCoordinateCompletion sQ)
    (monomial : I → P) (degree : I → ℤ) (hmono : ∀ i, monomial i ∈ GP (degree i))
    (survives : ℕ → I → Prop)
    (hvanish : ∀ n i, ¬survives n i → monomial i ∈ JP n)
    (coeff : I → A → R)
    (htrunc : ∀ w n x, ∃ s : Finset I,
      (∀ i, i ∈ s ↔ degree i = w ∧ survives n i) ∧
      ∃ a : GP w, a.val = ∑ i ∈ s, coeff i x • monomial i ∧
        (sQ.quotientTower w).limπ n (degreewiseCompletionComponent sQ (series x) w) =
          TauCeti.ModuleTower.quotientsπ (KP w) (sQ.kernel_antitone w) n a) :
    ∃ F : A →+* degreewiseBulkCoordinateCompletion tQ,
      EventualDegreewiseProjection tQ id (fun x i => coeff i x • φ (monomial i)) F := by
  obtain ⟨G, hGS, hGM, hGF, hGP⟩ := cofinalGradedCompletionMap φ sQ tQ hφ
    (fun _ N => by
      obtain ⟨K, hK⟩ := hcontrol N
      exact ⟨K, fun u hu => hK u.1 hu⟩)
  let lift := (degreewiseCompletionAlgHom sQ tQ G hGS hGM).hom
  have hLift : lift.toLinearMap = DirectSum.lmap (R := R) G := by
    apply DirectSum.linearMap_ext R
    intro i
    apply LinearMap.ext
    intro x
    change DirectSum.toModule R ℤ _
      (fun w => (DirectSum.lof R ℤ (fun j => ↥((tQ.quotientTower j).lim)) w).comp (G w))
      (DirectSum.lof R ℤ (fun j => ↥((sQ.quotientTower j).lim)) i x) =
      DirectSum.lmap (R := R) G (DirectSum.lof R ℤ (fun j => ↥((sQ.quotientTower j).lim)) i x)
    simp only [DirectSum.toModule_lof, DirectSum.lmap_lof, LinearMap.comp_apply]
  have hLiftComponent (x : degreewiseBulkCoordinateCompletion sQ) (w : ℤ) :
      degreewiseCompletionComponent tQ (lift x) w =
        G w (degreewiseCompletionComponent sQ x w) := by
    change DirectSum.component R ℤ (fun i => ↥((tQ.quotientTower i).lim)) w (lift x) = _
    rw [show lift x = DirectSum.lmap (R := R) G x from LinearMap.congr_fun hLift x]
    exact DirectSum.lmap_apply G x w
  refine ⟨lift.toRingHom.comp series, (eventualDegreewiseProjection_iff tQ id _ _).mpr ?_⟩
  intro x w N
  obtain ⟨K₀, hK⟩ := hGF w (N + 1)
  obtain ⟨K₁, hK₁⟩ := hcontrol N
  let K := max K₀ K₁
  let sx := degreewiseCompletionComponent sQ (series x) w
  obtain ⟨s, hs, a, haSum, haProj⟩ := htrunc w K x
  let aLim : (sQ.quotientTower w).lim :=
    TauCeti.ModuleTower.toLimQuotients (KP w) (sQ.kernel_antitone w) a
  have hsource : sx - aLim ∈
      (sQ.quotientTower w).limFiltration K₀ := by
    apply (sQ.quotientTower w).limFiltration_antitone ((le_max_left K₀ K₁).trans (Nat.le_succ K))
    rw [TauCeti.ModuleTower.limFiltration_succ, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact haProj.trans (LinearMap.congr_fun
      (TauCeti.ModuleTower.limπ_comp_toLimQuotients (KP w) (sQ.kernel_antitone w) K) a).symm
  obtain ⟨b, hb, hbLim⟩ := hGP w a
  let toLim (u : ℤ) : GQ u →ₗ[R] (tQ.quotientTower u).lim :=
    TauCeti.ModuleTower.toLimQuotients (KQ u) (tQ.kernel_antitone u)
  have htargetProj : (tQ.quotientTower w).limπ N (G w sx) =
      (tQ.quotientTower w).limπ N (toLim w b) := by
    have hd := hK hsource
    rw [Submodule.mem_comap, TauCeti.ModuleTower.limFiltration_succ, LinearMap.mem_ker,
      map_sub, map_sub, sub_eq_zero, hbLim] at hd
    exact hd
  have hsum : b.val = ∑ i ∈ s, coeff i x • φ (monomial i) := by
    rw [hb, haSum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => map_smul φ (coeff i x) (monomial i))
  refine ⟨s, fun t hst => ?_⟩
  let πraw := ((tQ.quotientTower w).limπ N).comp
    ((DirectSum.component R ℤ (fun i => ↥((tQ.quotientTower i).lim)) w).comp
      (degreewiseCompletionCanonicalMap tQ).toLinearMap)
  change (tQ.quotientTower w).limπ N (degreewiseCompletionComponent tQ (lift (series x)) w) =
    πraw (∑ i ∈ t, coeff i x • φ (monomial i))
  have hbase : (tQ.quotientTower w).limπ N (degreewiseCompletionComponent tQ (lift (series x)) w) =
      πraw (∑ i ∈ s, coeff i x • φ (monomial i)) := by
    rw [hLiftComponent, ← hsum]
    change (tQ.quotientTower w).limπ N (G w sx) =
      (tQ.quotientTower w).limπ N
        (DirectSum.component R ℤ (fun i => ↥((tQ.quotientTower i).lim)) w
          (degreewiseCompletionCanonicalMap tQ b.val))
    rw [degreewiseCompletionCanonicalMap_of_mem tQ w b]
    have hof := DirectSum.of_eq_same
      (β := fun u => ↥((tQ.quotientTower u).lim)) w (toLim w b)
    exact htargetProj.trans (congrArg ((tQ.quotientTower w).limπ N) hof).symm
  rw [hbase]
  simp only [map_sum]
  apply Finset.sum_subset hst
  intro i _ hi
  rw [map_smul]
  suffices hzero : πraw (φ (monomial i)) = 0 by rw [hzero, smul_zero]
  let v : GQ (degree i) := ⟨φ (monomial i), hφ (degree i) ⟨monomial i, hmono i⟩⟩
  change (tQ.quotientTower w).limπ N
    (DirectSum.component R ℤ (fun j => ↥((tQ.quotientTower j).lim)) w
      (degreewiseCompletionCanonicalMap tQ v.val)) = 0
  rw [degreewiseCompletionCanonicalMap_of_mem tQ (degree i) v]
  by_cases hd : degree i = w
  · subst w
    have hof := DirectSum.of_eq_same
      (β := fun u => ↥((tQ.quotientTower u).lim)) (degree i) (toLim (degree i) v)
    have hm : monomial i ∈ JP K := hvanish K i (fun h => hi ((hs i).mpr ⟨rfl, h⟩))
    have hv : v ∈ KQ (degree i) N :=
      (tQ.kernel_iff (degree i) N v).mpr
        (hK₁ _ ((antitone_nat_of_succ_le sQ.descending (le_max_right K₀ K₁)) hm))
    have hzero : (tQ.quotientTower (degree i)).limπ N (toLim (degree i) v) = 0 :=
      (LinearMap.congr_fun (TauCeti.ModuleTower.limπ_comp_toLimQuotients
        (KQ (degree i)) (tQ.kernel_antitone (degree i)) N) v).trans
          ((TauCeti.ModuleTower.quotientsπ_eq_zero_iff
            (KQ (degree i)) (tQ.kernel_antitone (degree i))).mpr hv)
    exact (congrArg ((tQ.quotientTower (degree i)).limπ N) hof).trans hzero
  · have hf := DirectSum.component.of (R := R) (M := fun u => ↥((tQ.quotientTower u).lim))
      w (degree i) (toLim (degree i) v)
    have hz : DirectSum.component R ℤ (fun u => ↥((tQ.quotientTower u).lim)) w
        (DirectSum.of (fun u => ↥((tQ.quotientTower u).lim)) (degree i) (toLim (degree i) v)) = 0 := by
      simpa only [DirectSum.lof_eq_of, dif_neg hd] using hf
    exact (congrArg ((tQ.quotientTower w).limπ N) hz).trans (map_zero _)

end HodgeAtoms
