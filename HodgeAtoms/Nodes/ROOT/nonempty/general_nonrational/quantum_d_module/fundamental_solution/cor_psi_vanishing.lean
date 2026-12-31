module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api

public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Transport of a family element along an equality of indices. The motive inference is
pinned to the generic family `F`, away from the concrete cohomology family. -/
private def transportFam {F : ℕ → Type*} {a b : ℕ} (h : a = b) (x : F a) : F b :=
  h ▸ x

/-- Transport of `DirectSum.of` along an equality of indices: substituting the equality
collapses the transport to the identity. Parametric in the family so that the proof body
never mentions the concrete cohomology family. -/
private theorem directSum_of_mpr_transport {F : ℕ → Type*} [∀ i, AddCommMonoid (F i)]
    {a b : ℕ} (h : a = b) (x : F a) :
    DirectSum.of F b (transportFam (F := F) h x) = DirectSum.of F a x := by
  subst h; rfl

/-- A descendant correlator with descendant power only on the last mark, evaluated on a
tuple of homogeneous complex classes whose total degree is not the virtual dimension,
vanishes. Transfers the rational degree-vanishing theorem
`descendantCorrelators_eq_zero_of_homogeneous_degree` to complex insertions through the
uniqueness of the complex multilinear extension
`existsUnique_complexDescendantCorrelator`; no surjectivity of the rational-to-complex
coefficient map is needed. -/
@[blueprint "HodgeAtoms.cor_homogeneous_psi_mismatch"]
theorem cor_eq_zero_of_homogeneous_psi_mismatch
    (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    [SmoothOfRelativeDimension N Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of Complex))]
    {B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (n k : ℕ)
    {e : Fin (n + 1) → ℕ}
    (v : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (e i)))
    (hdeg : ((∑ i, e i : ℕ) : Int) ≠
      2 * ((N : Int) + numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left) N d +
        ((n + 1 : ℕ) : Int) - 3 - (k : Int))) :
    cor d k (List.ofFn (fun i : Fin n => DirectSum.of _ (e i.castSucc) (v i.castSucc)))
      (DirectSum.of _ (e (Fin.last n)) (v (Fin.last n))) = 0 := by
  classical
  obtain ⟨Bmap, hBmap⟩ := hIn.2.1 d k n
  set change : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ →+
    OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) with hchange
  let powers : Fin (n + 1) → ℕ := fun i => if i.val = n then k else 0
  have hadd : ∀ (m : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (i : Fin (n + 1)) (x y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      Bmap (fun j : Fin n => Function.update m i (x + y) j.castSucc)
          (Function.update m i (x + y) (Fin.last n)) =
        Bmap (fun j : Fin n => Function.update m i x j.castSucc)
            (Function.update m i x (Fin.last n)) +
          Bmap (fun j : Fin n => Function.update m i y j.castSucc)
            (Function.update m i y (Fin.last n)) := by
    intro m i x y
    by_cases hi : i = Fin.last n
    · subst hi
      have hcastx : ∀ z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
          (fun j : Fin n => Function.update m (Fin.last n) z j.castSucc) =
            (fun j : Fin n => m j.castSucc) := by
        intro z; funext j; rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
      simp only [hcastx, Function.update_self]
      exact map_add (Bmap (fun j : Fin n => m j.castSucc)) x y
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      have hupd' : ∀ z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
          (fun l : Fin n => Function.update m j.castSucc z l.castSucc) =
            Function.update (fun l : Fin n => m l.castSucc) j z := by
        intro z; funext l
        by_cases hlj : l = j
        · subst hlj; simp only [Function.update_self]
        · rw [Function.update_of_ne (fun h => hlj (Fin.castSucc_inj.mp h)),
            Function.update_of_ne hlj]
      have hlast' : ∀ z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
          Function.update m j.castSucc z (Fin.last n) = m (Fin.last n) :=
        fun z => Function.update_of_ne (Fin.castSucc_ne_last j).symm z m
      rw [hupd' (x + y), hupd' x, hupd' y, hlast' (x + y), hlast' x, hlast' y]
      rw [MultilinearMap.map_update_add Bmap (fun l => m l.castSucc) j x y,
        LinearMap.add_apply]
  have hsmul : ∀ (m : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (i : Fin (n + 1)) (c : ℂ) (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      Bmap (fun j : Fin n => Function.update m i (c • x) j.castSucc)
          (Function.update m i (c • x) (Fin.last n)) =
        c • Bmap (fun j : Fin n => Function.update m i x j.castSucc)
          (Function.update m i x (Fin.last n)) := by
    intro m i c x
    by_cases hi : i = Fin.last n
    · subst hi
      have hcastx : ∀ z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
          (fun j : Fin n => Function.update m (Fin.last n) z j.castSucc) =
            (fun j : Fin n => m j.castSucc) := by
        intro z; funext j; rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
      simp only [hcastx, Function.update_self]
      exact map_smul (Bmap (fun j : Fin n => m j.castSucc)) c x
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      have hupd' : ∀ z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
          (fun l : Fin n => Function.update m j.castSucc z l.castSucc) =
            Function.update (fun l : Fin n => m l.castSucc) j z := by
        intro z; funext l
        by_cases hlj : l = j
        · subst hlj; simp only [Function.update_self]
        · rw [Function.update_of_ne (fun h => hlj (Fin.castSucc_inj.mp h)),
            Function.update_of_ne hlj]
      have hlast' : ∀ z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
          Function.update m j.castSucc z (Fin.last n) = m (Fin.last n) :=
        fun z => Function.update_of_ne (Fin.castSucc_ne_last j).symm z m
      rw [hupd' (c • x), hupd' x, hlast' (c • x), hlast' x]
      rw [MultilinearMap.map_update_smul Bmap (fun l => m l.castSucc) j c x]
      rfl
  set S : _root_.MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin (n + 1) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ :=
    MultilinearMap.mk' (fun t => Bmap (fun i : Fin n => t i.castSucc) (t (Fin.last n)))
      hadd hsmul with hSdef
  have hEq : ∀ t : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
      S t = cor d k (List.ofFn (fun i : Fin n => t i.castSucc)) (t (Fin.last n)) := by
    intro t
    have h1 : S t = Bmap (fun i : Fin n => t i.castSucc) (t (Fin.last n)) := rfl
    rw [h1, hBmap]
  have hsum : (∑ i : Fin (n + 1), ((powers i : ℕ) : Int)) = (k : Int) := by
    rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
    · simp only [powers, ite_true, Fin.val_last]
    · intro i _ hi
      have hne : i.val ≠ n := fun h => hi (Fin.ext h)
      simp only [powers, hne, ite_false, Nat.cast_zero]
  have hagree : ∀ t : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      S (change ∘ t) = ((descendantCorrelators Y (n + 1) powers).2 d t : ℚ) := by
    intro t
    rw [hEq]
    have hmarks : List.ofFn (t ∘ Fin.castSucc) ++ [t (Fin.last n)] = List.ofFn t := by
      rw [show (t ∘ Fin.castSucc) = fun i => t i.castSucc from rfl]
      exact (List.ofFn_succ_last (f := t)).symm
    have hval := hIn.2.2 d k (List.ofFn (t ∘ Fin.castSucc)) (t (Fin.last n))
    dsimp only at hval
    rw [List.map_ofFn, hmarks] at hval
    simp only [List.length_ofFn] at hval
    have hu2 : (List.ofFn t).get = t ∘ Fin.cast (List.length_ofFn) := by
      funext i
      simp only [Function.comp_apply]
      rw [List.get_eq_getElem, List.getElem_ofFn]
      exact congrArg t (Fin.ext rfl)
    have hcorr : ∀ (m : ℕ) (hm : m = n + 1) (u : Fin m → OrdinaryCohomologyRing
          (ComplexPoint Y.over) ℚ),
        u = t ∘ Fin.cast hm →
        (descendantCorrelators Y m (fun i => if i.val = n then k else 0)).2 d u =
        (descendantCorrelators Y (n + 1) (fun i => if i.val = n then k else 0)).2 d t := by
      intro m hm u hu
      subst hm
      have ht : u = t := by
        rw [hu]
        funext i
        simp only [Function.comp_apply]
        exact congrArg t (Fin.ext rfl)
      rw [ht]
    rw [hcorr _ (List.length_ofFn) _ hu2] at hval
    exact hval
  obtain ⟨G', hG'prop, hG'uniq⟩ := existsUnique_complexDescendantCorrelator Y (n + 1) powers d
  have hSG : S = complexDescendantCorrelator Y (n + 1) powers d := by
    have h1 : S = G' := hG'uniq S hagree
    have h2 : complexDescendantCorrelator Y (n + 1) powers d = G' :=
      hG'uniq _ (complexDescendantCorrelator_rational Y (n + 1) powers d)
    rw [h1, ← h2]
  have hrat : ∀ a : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (e i)),
        (descendantCorrelators Y (n + 1) powers).2 d
          (fun i => DirectSum.of _ (e i) (a i)) = 0 := by
    intro a
    exact descendantCorrelators_eq_zero_of_homogeneous_degree Y N (n + 1) powers d e a
      (by rw [hsum]; exact hdeg)
  have hzero := complexDescendantCorrelator_eq_zero_of_rational_homogeneous_vanishing
    Y (n + 1) powers d e hrat v
  have hfin : cor d k (List.ofFn (fun i : Fin n => DirectSum.of _ (e i.castSucc) (v i.castSucc)))
        (DirectSum.of _ (e (Fin.last n)) (v (Fin.last n)))
      = S (fun i => DirectSum.of _ (e i) (v i)) := by
    exact (hEq (fun i => DirectSum.of _ (e i) (v i))).symm
  rw [hfin, hSG]
  exact hzero

/-- A descendant correlator with descendant power only on the last mark, evaluated on a
homogeneous tuple of complex primary classes and an arbitrary final class, vanishes once the
power exceeds the degree bound forced by the dimension constraint. Linear in the last class:
split it into its homogeneous components and apply the degree-vanishing theorem to each. -/
@[blueprint "HodgeAtoms.cor_psi_vanishing_homogeneous"]
theorem cor_eq_zero_of_psi_gt_homogeneous
    (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    [SmoothOfRelativeDimension N Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of Complex))]
    {B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) {n : ℕ} {eXs : Fin n → ℕ}
    (vXs : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (eXs i)))
    {k : ℕ}
    (hk : 2 * (k : Int) > 2 * ((N : Int) +
      numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left) N d + (n : Int) - 2) -
        ((∑ i, eXs i : ℕ) : Int))
    (b : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor d k (List.ofFn (fun i : Fin n => DirectSum.of _ (eXs i) (vXs i))) b = 0 := by
  classical
  rw [show b = ∑ e ∈ b.support, DirectSum.of _ e (b e) from (DirectSum.sum_support_of b).symm]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro q _
  have hsum : ((∑ i : Fin (n + 1), Fin.snoc (α := fun _ => ℕ) eXs q i : ℕ) : Int) =
      ((∑ i, eXs i : ℕ) : Int) + (q : Int) := by
    rw [Fin.sum_snoc]; push_cast; ring
  have hdeg : ((∑ i : Fin (n + 1), Fin.snoc (α := fun _ => ℕ) eXs q i : ℕ) : Int) ≠
      2 * ((N : Int) + numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left) N d +
        ((n + 1 : ℕ) : Int) - 3 - (k : Int)) := by
    rw [hsum]; intro hcontra; omega
  set vcast : ∀ j : Fin n, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Fin.snoc (α := fun _ : Fin (n + 1) => ℕ) eXs q j.castSucc)) :=
    fun j => transportFam (F := fun a : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)) ((Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => ℕ) q eXs j).symm) (vXs j)
    with hvcastdef
  set vlast : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Fin.snoc (α := fun _ : Fin (n + 1) => ℕ) eXs q (Fin.last n))) :=
    transportFam (F := fun a : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)) ((Fin.snoc_last (α := fun _ : Fin (n + 1) => ℕ) q eXs).symm) (b q)
    with hvlastdef
  set v : ∀ i : Fin (n + 1), ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Fin.snoc (α := fun _ : Fin (n + 1) => ℕ) eXs q i)) :=
    Fin.snoc vcast vlast with hvdef
  have key := cor_eq_zero_of_homogeneous_psi_mismatch Y N cor hIn d n k (e := Fin.snoc (α := fun _ : Fin (n + 1) => ℕ) eXs q)
    (v := v) hdeg
  have hvcast : ∀ j : Fin n, v j.castSucc =
      transportFam (F := fun a : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)) ((Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => ℕ) q eXs j).symm)
        (vXs j) := by
    intro j; rw [hvdef, hvcastdef]; simp only [Fin.snoc_castSucc]
  have hlist : List.ofFn (fun i : Fin n =>
        DirectSum.of (fun n' : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n'))
          (Fin.snoc (α := fun _ : Fin (n + 1) => ℕ) eXs q i.castSucc) (v i.castSucc)) =
      List.ofFn (fun i : Fin n => DirectSum.of
        (fun n' : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n'))
        (eXs i) (vXs i)) := by
    congr 1; funext j
    rw [hvcast j]
    exact directSum_of_mpr_transport (F := fun a : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)) (Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => ℕ) q eXs j).symm (vXs j)
  have hvlast : v (Fin.last n) =
      transportFam (F := fun a : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)) ((Fin.snoc_last (α := fun _ : Fin (n + 1) => ℕ) q eXs).symm) (b q) := by
    rw [hvdef, hvlastdef]; simp only [Fin.snoc_last]
  have hfinElem : DirectSum.of (fun n => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (Fin.snoc (α := fun _ : Fin (n + 1) => ℕ) eXs q (Fin.last n))
      (v (Fin.last n)) =
      DirectSum.of (fun n' : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n')) q (b q) := by
    rw [hvlast]
    exact directSum_of_mpr_transport (F := fun a : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)) (Fin.snoc_last (α := fun _ : Fin (n + 1) => ℕ) q eXs).symm (b q)
  rw [hlist, hfinElem] at key
  exact key

