module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_commute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_slots
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_extend
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_betti.api
public section
open TauCeti.AlgebraicGeometry AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms
open QRR Stack AlgebraicTopology
local notation "Laur" => LaurentPolynomial ℂ

/-- The ordered test on the central twisted evaluation cycles supplies the
central sum in the matching tower, with the last insertion after all flags. -/
theorem bigJFixed_central_endpoint (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (e : Polynomial (CohomologyRing F)) (he : e.toLaurent = gradedBundleEquivariantEulerClass F W V)
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
    {Γ : Type} [AddCommMonoid Γ] {N m s n : ℕ}
    (δ : Fin N → ℕ) (src : Fin N → Polynomial (CohomologyRing F)) (dual : Fin N → ν → Laur)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)
    (w : Fin m → Fin N) (k : Fin m → ℕ) (σ : Fin m → Fin s) (d : Fin s → Γ)
    (u : Fin n ↪ Fin s) (k₀ : Fin s → ℕ) (j : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    (out : Polynomial (CohomologyRing F))
    (src₀ : Fin (s+1) → Polynomial (CohomologyRing F))
    {X K : Type*} [CommRing K] [AddCommGroup X] [Module K X]
    (Y : TopCat.{0}) (test : X → Polynomial (OrdinaryCohomologyRing Y ℂ) → Laur)
    (cap : Fin n → Module.End K X) (good : X → Prop) (y : X) (hy : good y)
    (xH : Fin n → Polynomial (OrdinaryCohomologyRing Y ℂ)) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let free := (Finset.univ.map u)ᶜ
    let coord := fun (a : Polynomial (CohomologyRing F)) j =>
      TensorProduct.rid ℂ Laur ((φ.coord j).lTensor Laur (TauCeti.toLaurentTensor ℂ _ a))
    let E := fun l j => TensorProduct.rid ℂ Laur ((φ.coord j).lTensor Laur
      (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ l)))
    (∀ i, i ∉ Set.range u ↔ (L i).card = 1 ∧ d i = 0) →
    (∀ a, σ a ∈ free → k₀ (σ a) = k a) →
    (∀ a, σ a ∈ free → src₀ (σ a).castSucc = src (w a)) →
    src₀ (Fin.last s) = out →
    let P := schemePower F.over (s+1)
    let h := schemePower_projective_integral F (s+1)
    letI : AlgebraicGeometry.IsIntegral P.left := h.1
    letI : IsLocallyNoetherian P.left := h.2.1
    letI : IsProjective P.hom := h.2.2.1
    letI : P.left.Over (Spec (.of ℂ)) := ⟨P.hom⟩
    letI : LocallyOfFiniteType (P.left ↘ Spec (CommRingCat.of ℂ)) := h.2.2.2.1
    let M := TopCat.of (ComplexPoint P)
    let g := fun i => ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over (s+1) i).hom
    ∀ t : Fin s → ℕ,
    let b := Fin.snoc (α := fun _ => ℕ) t j
    let m := gwVirtualDimension F (s+1) β - ∑ i, (b i : ℤ)
    let lift := DirectSum.lmap (fun i : ℕ => TensorProduct.mk ℚ Laur (Homology ℚ M i : Type) 1)
    let rank := ∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F (s+1) β (V α)))
    let z := rank • ∑ j ∈ Finset.range (m.toNat + 1), (LaurentPolynomial.T (-(j : ℤ)) : Laur) •
      lift (projectiveCycleClassTotal P (m - (j : ℤ)) (qrrTwistedEvaluationCycle F W hw V (s+1) β b j))
    ∀ (π : C(Y,ComplexPoint P)) (c : Fin (s+1) → C(Y,ComplexPoint F.over)),
    (∀ i, c i = (schemePowerProjTop F.over (s+1) i).hom.comp π) →
    let ev := fun x (a : Polynomial (OrdinaryCohomologyRing M ℂ)) =>
      test x (a.map (ordinaryCohomologyPullback ℂ π).toRingHom)
    (∀ j x, good x → good (cap j x) ∧ ∀ a, ev (cap j x) a =
      ev x (a * e.map (g (u j).castSucc).toRingHom)) →
    (∀ a, ev y a = bigJFixed_componentScalar M z a) →
    let U : Fin n ↪ Fin (s+1) := u.trans Fin.castSuccEmb
    ∀ r : Fin n → ν,
    let word := Function.extend U
      (fun j : Fin n => Option.elim (getElem? (List.ofFn r) j.val) (xH j) (fun i =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (c (U j)) (dualVectors F φ i))))
      (fun i => (src₀ i).map (ordinaryCohomologyPullback ℂ (c i)).toRingHom)
    (∏ i ∈ free, if t i = k₀ i then (1 : Laur) else 0) *
      test ((List.ofFn cap).prod y) (List.ofFn word).prod =
    ∑ v : Fin (s+1) → ν, (∏ l, E (r l) (v (u l).castSucc)) *
      (∏ i ∈ free, bigJFixed_leg δ (fun a => coord (src a)) dual D (L i).card (d i)
        (fun a => k (f i a)) (t i) (fun a => w (f i a)) (v i.castSucc)) *
      coord out (v (Fin.last s)) *
      eulerTwistedCorrelatorFixedClass F hw V (s+1) β (fun i => φ (v i)) b := by
  intro L f free coord E h hk hf hl P hp M g t b m' lift rank z π c hc ev hcap hev U r word
  let p := Function.extend U (fun j => Polynomial.C (dualVectors F φ (r j))) src₀
  let q := fun i => if i ∈ (List.finRange n).map U then e * p i else p i
  have hword := bigJFixed_central_extend U π (fun i => (schemePowerProjTop F.over (s+1) i).hom)
    c hc (dualVectors F φ) src₀ xH r
  unfold word
  rw [hword]
  have hh := bigJFixed_central_slots U (fun i => e.map (g i).toRingHom) cap good ev
    (fun i => bigJFixed_central_commute F W V e he M (schemePowerProjTop F.over (s+1) i))
    hcap (List.finRange n) (List.nodup_finRange n) y hy (fun i => (p i).map (g i).toRingHom)
  have hm : (List.finRange n).map cap = List.ofFn cap := by
    rw [List.finRange, List.map_ofFn]; rfl
  rw [hm] at hh
  have ht : ev ((List.ofFn cap).prod y) (List.ofFn fun i => (p i).map (g i).toRingHom).prod =
      bigJFixed_componentScalar M z (List.ofFn fun i => (q i).map (g i).toRingHom).prod := by
    refine hh.trans ((hev _).trans ?_)
    congr 3
    funext i
    unfold q
    split <;> simp only [Polynomial.map_mul]
  refine (congrArg (HMul.hMul _) ht).trans ?_
  have ho (j : Fin n) : q (u j).castSucc = e * Polynomial.C (dualVectors F φ (r j)) := by
    change q (U j) = _
    unfold q p
    have hj : U j ∈ (List.finRange n).map U := List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
    simp only [hj, ↓reduceIte, U.injective.extend_apply]
  have hu (i : Fin (s+1)) (hi : ¬∃ j, U j = i) : q i = src₀ i := by
    unfold q p
    rw [Function.extend_apply' _ _ _ hi]
    split
    · rename_i hn
      exact False.elim (hi (by obtain ⟨j,_,hj⟩ := List.mem_map.mp hn; exact ⟨j,hj⟩))
    · rfl
  have hfree (a : Fin m) (ha : σ a ∈ free) : q (σ a).castSucc = src (w a) := by
    refine (hu _ ?_).trans (hf a ha)
    rintro ⟨j,hj⟩
    exact (Finset.mem_compl.mp ha) (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,Fin.castSucc_injective _ hj⟩)
  have hlast : q (Fin.last s) = out := (hu _ (by
    rintro ⟨j,hj⟩
    exact Fin.castSucc_ne_last (u j) hj)).trans hl
  refine (bigJFixed_central_metric F hw V e he φ δ src dual D w k σ d u k₀ t r out
    q M z g h hk ho hfree hlast).trans ?_
  refine Finset.sum_congr rfl fun v _ => congrArg (HMul.hMul _) ?_
  exact bigJFixed_central_betti F hw V (s+1) β (fun i => φ (v i)) b
end HodgeAtoms
