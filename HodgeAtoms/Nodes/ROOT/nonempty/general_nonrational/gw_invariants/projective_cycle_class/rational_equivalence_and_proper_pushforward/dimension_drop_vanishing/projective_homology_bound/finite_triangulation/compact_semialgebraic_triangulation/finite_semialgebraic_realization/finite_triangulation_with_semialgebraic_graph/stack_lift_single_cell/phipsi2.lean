module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.matching_closure_triangulations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.compatible_semialgebraic_triangulation
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.SimplicialComplex.Barycentric
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Analysis.Normed.Affine.Interpolation
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.OpenSimplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.vertinterp.api

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftPhiPsi2 {n : ℕ} {N0 : ℕ}
    {𝒟 : Set (Set (Fin n → ℝ))} {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ}
    {L0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    {K0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    {Sfam : Set (Finset (EuclideanSpace ℝ (Fin N0)) × (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ))}
    {C0 M : ℝ}
    (hstack : BoundaryMatchingSemialgebraicStacks 𝒟 k θ)
    (hL0space : L0.space = K0.space)
    (bpS : K0.space → (Fin n → ℝ))
    (cellOf : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))), t ∈ L0.faces → Set (Fin n → ℝ))
    (hcellOf_spec : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces),
      cellOf t ht ∈ 𝒟 ∧ ∀ x : K0.space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) → bpS x ∈ cellOf t ht)
    (σfun : ∀ (C : Set (Fin n → ℝ)), C ∈ 𝒟 → ∀ (B : Set (Fin n → ℝ)), B ∈ 𝒟 →
      B ⊆ closure C → Fin (k C) → Fin (k B))
    (hσsurj : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C), Function.Surjective (σfun C hC B hB hsub))
    (Ffun : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces) (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
      (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)), EuclideanSpace ℝ (Fin N0) → ℝ)
    (hFint : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces) (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
      (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)) (x : K0.space),
      (hx : x.val ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))) →
      Ffun t ht D hD hBD i x.val = θ (cellOf t ht) (σfun D hD (cellOf t ht) (hcellOf_spec t ht).1 hBD i)
        ⟨bpS x, (hcellOf_spec t ht).2 x hx⟩)
    (hFval : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces) (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
      (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)) (x : K0.space) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure (cellOf t ht)) (hxB : bpS x ∈ B)
      (hxhull : x.val ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
      Ffun t ht D hD hBD i x.val = θ B
        (σfun (cellOf t ht) (hcellOf_spec t ht).1 B hB hsub (σfun D hD (cellOf t ht) (hcellOf_spec t ht).1 hBD i))
        ⟨bpS x, hxB⟩)
    (hFcont : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces) (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
      (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
      ContinuousOn (Ffun t ht D hD hBD i) (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
    (aff : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces) (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
      (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)), EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)
    (haff : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces) (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)), Set.EqOn (⇑(aff t ht D hD hBD i)) (Ffun t ht D hD hBD i) (t : Set (EuclideanSpace ℝ (Fin N0))))
    (hM : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces) (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)) (x : EuclideanSpace ℝ (Fin N0)), x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) → |Ffun t ht D hD hBD i x| ≤ M)
    (sC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ), C ∈ TauCeti.rectilinearCells Sfam → Finset (EuclideanSpace ℝ (Fin N0)))
    (hsC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) (hC : C ∈ TauCeti.rectilinearCells Sfam), sC C hC ∈ L0.faces)
    (F1C F2C : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ), C ∈ TauCeti.rectilinearCells Sfam → EuclideanSpace ℝ (Fin N0) → ℝ)
    (aC bC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ), C ∈ TauCeti.rectilinearCells Sfam → EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)
    (hCeqC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) (hC : C ∈ TauCeti.rectilinearCells Sfam), C = TauCeti.closedRegionBetween (⇑(aC C hC)) (⇑(bC C hC)) (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hF1contC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) (hC : C ∈ TauCeti.rectilinearCells Sfam), ContinuousOn (F1C C hC) (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hF2contC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) (hC : C ∈ TauCeti.rectilinearCells Sfam), ContinuousOn (F2C C hC) (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hFleC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) (hC : C ∈ TauCeti.rectilinearCells Sfam), (∀ x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))), (F1C C hC) x ≤ (F2C C hC) x))
    (hrep1C : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) (hC : C ∈ TauCeti.rectilinearCells Sfam), ((∃ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf (sC C hC) (hsC C hC) ⊆ closure D) (i : Fin (k D)),
          (F1C C hC) = Ffun (sC C hC) (hsC C hC) D hD hBDs i ∧ (aC C hC) = aff (sC C hC) (hsC C hC) D hD hBDs i) ∨
          ((F1C C hC) = (fun _ => C0) ∧ (aC C hC) = ContinuousAffineMap.const ℝ _ C0) ∨
          ((F1C C hC) = (fun _ => -C0) ∧ (aC C hC) = ContinuousAffineMap.const ℝ _ (-C0))))
    (hrep2C : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) (hC : C ∈ TauCeti.rectilinearCells Sfam), ((∃ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf (sC C hC) (hsC C hC) ⊆ closure D) (i : Fin (k D)),
          (F2C C hC) = Ffun (sC C hC) (hsC C hC) D hD hBDs i ∧ (bC C hC) = aff (sC C hC) (hsC C hC) D hD hBDs i) ∨
          ((F2C C hC) = (fun _ => C0) ∧ (bC C hC) = ContinuousAffineMap.const ℝ _ C0) ∨
          ((F2C C hC) = (fun _ => -C0) ∧ (bC C hC) = ContinuousAffineMap.const ℝ _ (-C0))))
    (hidxC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) (hC : C ∈ TauCeti.rectilinearCells Sfam), ((∃ (D1 : Set (Fin n → ℝ)) (hD1 : D1 ∈ 𝒟) (hBD1s : cellOf (sC C hC) (hsC C hC) ⊆ closure D1) (i1 : Fin (k D1))
          (D2 : Set (Fin n → ℝ)) (hD2 : D2 ∈ 𝒟) (hBD2s : cellOf (sC C hC) (hsC C hC) ⊆ closure D2) (i2 : Fin (k D2)),
          (F1C C hC) = Ffun (sC C hC) (hsC C hC) D1 hD1 hBD1s i1 ∧ (F2C C hC) = Ffun (sC C hC) (hsC C hC) D2 hD2 hBD2s i2 ∧
          (aC C hC) = aff (sC C hC) (hsC C hC) D1 hD1 hBD1s i1 ∧ (bC C hC) = aff (sC C hC) (hsC C hC) D2 hD2 hBD2s i2 ∧
          (σfun D2 hD2 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1 hBD2s i2).val ≤
            (σfun D1 hD1 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1 hBD1s i1).val + 1) ∨
        (∃ (D2 : Set (Fin n → ℝ)) (hD2 : D2 ∈ 𝒟) (hBD2s : cellOf (sC C hC) (hsC C hC) ⊆ closure D2) (i2 : Fin (k D2)),
          (F1C C hC) = (fun _ => -C0) ∧ (F2C C hC) = Ffun (sC C hC) (hsC C hC) D2 hD2 hBD2s i2 ∧
          (aC C hC) = ContinuousAffineMap.const ℝ _ (-C0) ∧ (bC C hC) = aff (sC C hC) (hsC C hC) D2 hD2 hBD2s i2 ∧
          σfun D2 hD2 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1 hBD2s i2 =
            ⟨0, lt_of_le_of_lt (Nat.zero_le _)
              (σfun D2 hD2 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1 hBD2s i2).isLt⟩) ∨
        (∃ (D1 : Set (Fin n → ℝ)) (hD1 : D1 ∈ 𝒟) (hBD1s : cellOf (sC C hC) (hsC C hC) ⊆ closure D1) (i1 : Fin (k D1)),
          (F1C C hC) = Ffun (sC C hC) (hsC C hC) D1 hD1 hBD1s i1 ∧ (F2C C hC) = (fun _ => C0) ∧
          (aC C hC) = aff (sC C hC) (hsC C hC) D1 hD1 hBD1s i1 ∧ (bC C hC) = ContinuousAffineMap.const ℝ _ C0 ∧
          (σfun D1 hD1 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1 hBD1s i1).val + 1 =
            k (cellOf (sC C hC) (hsC C hC))) ∨
        (((F1C C hC) = (fun _ => C0) ∧ (F2C C hC) = (fun _ => C0)) ∨
          ((F1C C hC) = (fun _ => -C0) ∧ (F2C C hC) = (fun _ => -C0)) ∨
          ((F1C C hC) = (fun _ => -C0) ∧ (F2C C hC) = (fun _ => C0)))))
    (Fext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      Fin (k (cellOf τ hτ) + 2) → EuclideanSpace ℝ (Fin N0) → ℝ)
    (Aext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      Fin (k (cellOf τ hτ) + 2) → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ))
    (hEqOnInt : ∀ {f g : EuclideanSpace ℝ (Fin N0) → ℝ}
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hf : ContinuousOn f (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (hg : ContinuousOn g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (h : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
        f x = g x),
      Set.EqOn f g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
    (hcellMono : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0)))),
      cellOf s hs ⊆ closure (cellOf t ht))
    (hcellTrans : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D),
      cellOf s hs ⊆ closure D)
    (hC0nn : 0 ≤ C0)
    (hC0M : M ≤ C0)
    (haffEqOn : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hsub : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D)
      (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff t ht D hD hBD i)) (⇑(aff s hs D hD hBDs i))
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))))
    (hC0pos : 1 ≤ C0)
    (hC0gt : M < C0)
    (hcentVertex : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      ∃ v ∈ τ, ∃ hv : v ∈ K0.space, bpS ⟨v, hv⟩ ∈ cellOf τ hτ)
    (haffleHull : ∀ {f g : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ}
      {s : Finset (EuclideanSpace ℝ (Fin N0))} (h : ∀ v ∈ s, f v ≤ g v)
      {x : EuclideanSpace ℝ (Fin N0)},
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → f x ≤ g x)
    (haffAbsHull : ∀ {f : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ}
      {s : Finset (EuclideanSpace ℝ (Fin N0))} (h : ∀ v ∈ s, |f v| ≤ M)
      {x : EuclideanSpace ℝ (Fin N0)},
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → |f x| ≤ M)
    (hFvalτ : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space) (hyhull : y.val ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))
      (hyB : bpS y ∈ cellOf τ hτ),
      Ffun s hs D hD hBDs i y.val = θ (cellOf τ hτ)
        (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) ⟨bpS y, hyB⟩)
    (hσself : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)) (x : B),
      σfun B hB B hB subset_closure j = j)
    (hσcoh : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (Bs : Set (Fin n → ℝ)) (hBs : Bs ∈ 𝒟)
      (hsubD : Bs ⊆ closure D) (Bτ : Set (Fin n → ℝ)) (hBτ : Bτ ∈ 𝒟)
      (hsubBs : Bτ ⊆ closure Bs) (hsubDτ : Bτ ⊆ closure D) (i : Fin (k D)) (x : Bτ),
      σfun D hD Bτ hBτ hsubDτ i = σfun Bs hBs Bτ hBτ hsubBs (σfun D hD Bs hBs hsubD i))
    (haffNorm : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff s hs D hD hBDs i))
        (⇑(aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure
          (σfun D hD (cellOf s hs) (hcellOf_spec s hs).1 hBDs i)))
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))))
    (haffMonoτ : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j1 j2 : Fin (k (cellOf τ hτ))), j1 ≤ j2 →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1 x ≤
          aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2 x)
    (hFext0 : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = 0) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = -C0)
    (hFextTop : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)), Fext τ hτ i x = C0)
    (hFextMid : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val ≠ 0) (hi2 : i.val ≠ k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x)
    (hAext0 : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = 0) (x : EuclideanSpace ℝ (Fin N0)),
      Aext τ hτ i x = -C0)
    (hAextTop : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)), Aext τ hτ i x = C0)
    (hAextMid : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val ≠ 0) (hi2 : i.val ≠ k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)),
      Aext τ hτ i x = aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x)
    (hAextStrict : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (x : EuclideanSpace ℝ (Fin N0))
      (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
      (i j : Fin (k (cellOf τ hτ) + 2)), i < j → Aext τ hτ i x < Aext τ hτ j x)
    (hFextStrict : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (y : K0.space)
      (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
      (i j : Fin (k (cellOf τ hτ) + 2)), i < j → Fext τ hτ i y.val < Fext τ hτ j y.val)
    (hbracket : ∀ (m : ℕ) (V : Fin (m + 2) → ℝ),
      (∀ i j : Fin (m + 2), i < j → V i < V j) →
      V ⟨0, by omega⟩ = -C0 → V ⟨m + 1, by omega⟩ = C0 →
      ∀ t ∈ Set.Icc (-C0) C0, ∃ l : Fin (m + 1),
        V ⟨l.val, by have h1 := l.isLt; omega⟩ ≤ t ∧
          t ≤ V ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
    (hcollapseCanon : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (l : Fin (k (cellOf τ hτ) + 1)) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) →
      (Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ x =
        Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ x ↔
      Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ x =
        Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ x))
    (hPLuniqGen : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (x : EuclideanSpace ℝ (Fin N0))
      (F G : Fin (k (cellOf τ hτ) + 2) →
        EuclideanSpace ℝ (Fin N0) → ℝ)
      (hGstrict : ∀ i j : Fin (k (cellOf τ hτ) + 2), i < j → G i x < G j x)
      (t : ℝ) (l1 l2 l3 l4 : Fin (k (cellOf τ hτ) + 2))
      (hl12 : l1.val ≤ l2.val ∧ l2.val ≤ l1.val + 1)
      (hl34 : l3.val ≤ l4.val ∧ l4.val ≤ l3.val + 1)
      (ht1 : t ∈ Set.Icc (G l1 x) (G l2 x))
      (ht2 : t ∈ Set.Icc (G l3 x) (G l4 x)),
      vertInterp (F l1) (F l2) (G l1) (G l2) (x, t) =
        vertInterp (F l3) (F l4) (G l3) (G l4) (x, t))
    (hσmonoPt : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (i j : Fin (k C)), i ≤ j →
      σfun C hC B hB hsub i ≤ σfun C hC B hB hsub j)
    (hFmonoτ : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j1 j2 : Fin (k (cellOf τ hτ))), j1 ≤ j2 →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1 x ≤
          Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2 x)
    (hσsucc : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (j : Fin (k C)) (hj : j.val + 1 < k C),
      (σfun C hC B hB hsub ⟨j.val + 1, hj⟩).val ≤ (σfun C hC B hB hsub j).val + 1)
    (hS1 : ∀ p ∈ Sfam, p.1 ∈ L0.faces)
    (hSfamdef : Sfam = {p | (p.1 ∈ L0.faces ∧ ∃ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
        (p.1 : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))) ∧
          p = (p.1, aff t ht D hD hBD i)) ∨
      (p.1 ∈ L0.faces ∧ (p.2 = ContinuousAffineMap.const ℝ _ C0 ∨
        p.2 = ContinuousAffineMap.const ℝ _ (-C0)))})
    (Φ Ψ : EuclideanSpace ℝ (Fin N0) × ℝ → EuclideanSpace ℝ (Fin N0) × ℝ)
    (hFcanon : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space)
      (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))),
      Ffun s hs D hD hBDs i y.val =
        Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) y.val)
    (haffCanon : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space)
      (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))),
      aff s hs D hD hBDs i y.val =
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) y.val)
    (hBpos : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (hC0 : 0 < k C), 0 < k B)
    (hσfirst : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (hC0 : 0 < k C),
      σfun C hC B hB hsub ⟨0, hC0⟩ = ⟨0, (Nat.lt_of_le_of_lt (Nat.zero_le _) (σfun C hC B hB hsub ⟨0, hC0⟩).isLt)⟩)
    (hσlastfirst : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (hC0 : 0 < k C),
      σfun C hC B hB hsub ⟨k C - 1, by omega⟩ =
        ⟨k B - 1, by have h1 := (Nat.lt_of_le_of_lt (Nat.zero_le _) (σfun C hC B hB hsub ⟨0, hC0⟩).isLt); omega⟩)
    :
    (∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j : Fin (k (cellOf τ hτ))) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ ⟨j.val + 1, by have h1 := j.isLt; omega⟩ x =
        Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j x) ∧
        (∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j : Fin (k (cellOf τ hτ))) (x : EuclideanSpace ℝ (Fin N0)),
      Aext τ hτ ⟨j.val + 1, by have h1 := j.isLt; omega⟩ x =
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j x) ∧
        (∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      (F1C C hC = (fun _ => C0) → aC C hC = ContinuousAffineMap.const ℝ _ C0) ∧
      (F1C C hC = (fun _ => -C0) → aC C hC = ContinuousAffineMap.const ℝ _ (-C0)) ∧
      (F2C C hC = (fun _ => C0) → bC C hC = ContinuousAffineMap.const ℝ _ C0) ∧
      (F2C C hC = (fun _ => -C0) → bC C hC = ContinuousAffineMap.const ℝ _ (-C0))) ∧
        (∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ sC C hC),
      ∃ L1 L2 : Fin (k (cellOf τ hτ) + 2),
        L1.val ≤ L2.val ∧ L2.val ≤ L1.val + 1 ∧
        Set.EqOn (F1C C hC) (Fext τ hτ L1) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (F2C C hC) (Fext τ hτ L2) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (⇑(aC C hC)) (⇑(Aext τ hτ L1)) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (⇑(bC C hC)) (⇑(Aext τ hτ L2)) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) := by
  classical
  have hFextSucc : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j : Fin (k (cellOf τ hτ))) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ ⟨j.val + 1, by have h1 := j.isLt; omega⟩ x =
        Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j x := by
    intro τ hτ j x
    have hi0 : (⟨j.val + 1, by have h1 := j.isLt; omega⟩ :
        Fin (k (cellOf τ hτ) + 2)).val ≠ 0 := by
      show j.val + 1 ≠ 0
      omega
    have hitop : (⟨j.val + 1, by have h1 := j.isLt; omega⟩ :
        Fin (k (cellOf τ hτ) + 2)).val ≠ k (cellOf τ hτ) + 1 := by
      show j.val + 1 ≠ k (cellOf τ hτ) + 1
      have h1 := j.isLt
      omega
    rw [hFextMid τ hτ _ hi0 hitop x]
    exact congrArg (fun ii => Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure ii x)
      (Fin.eq_of_val_eq (by show j.val + 1 - 1 = j.val; omega))
  have hAextSucc : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j : Fin (k (cellOf τ hτ))) (x : EuclideanSpace ℝ (Fin N0)),
      Aext τ hτ ⟨j.val + 1, by have h1 := j.isLt; omega⟩ x =
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j x := by
    intro τ hτ j x
    have hi0 : (⟨j.val + 1, by have h1 := j.isLt; omega⟩ :
        Fin (k (cellOf τ hτ) + 2)).val ≠ 0 := by
      show j.val + 1 ≠ 0
      omega
    have hitop : (⟨j.val + 1, by have h1 := j.isLt; omega⟩ :
        Fin (k (cellOf τ hτ) + 2)).val ≠ k (cellOf τ hτ) + 1 := by
      show j.val + 1 ≠ k (cellOf τ hτ) + 1
      have h1 := j.isLt
      omega
    rw [hAextMid τ hτ _ hi0 hitop x]
    exact congrArg (fun ii => aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure ii x)
      (Fin.eq_of_val_eq (by show j.val + 1 - 1 = j.val; omega))
  -- A constant lower (resp. upper) height of a rectilinear cell forces the
  -- corresponding affine section to be the same constant.
  have hconstRep : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      (F1C C hC = (fun _ => C0) → aC C hC = ContinuousAffineMap.const ℝ _ C0) ∧
      (F1C C hC = (fun _ => -C0) → aC C hC = ContinuousAffineMap.const ℝ _ (-C0)) ∧
      (F2C C hC = (fun _ => C0) → bC C hC = ContinuousAffineMap.const ℝ _ C0) ∧
      (F2C C hC = (fun _ => -C0) → bC C hC = ContinuousAffineMap.const ℝ _ (-C0)) := by
    intro C hC
    obtain ⟨v0, hv0s, -, -⟩ := hcentVertex (sC C hC) (hsC C hC)
    have hbound : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
        (hBDs : cellOf (sC C hC) (hsC C hC) ⊆ closure D) (i : Fin (k D)),
        |Ffun (sC C hC) (hsC C hC) D hD hBDs i v0| ≤ M :=
      fun D hD hBDs i => hM (sC C hC) (hsC C hC) D hD hBDs i v0
        (subset_convexHull ℝ _ hv0s)
    refine ⟨fun hF => ?_, fun hF => ?_, fun hF => ?_, fun hF => ?_⟩
    · rcases hrep1C C hC with ⟨D, hD, hBDs, i, hF1eq, -⟩ | ⟨-, haeq⟩ | ⟨hF1eq, -⟩
      · exfalso
        have hval : Ffun (sC C hC) (hsC C hC) D hD hBDs i v0 = C0 := by
          rw [← hF1eq, hF]
        linarith [(abs_le.mp (hbound D hD hBDs i)).2, hC0gt, hval]
      · exact haeq
      · exfalso
        have hval : (fun _ => C0) v0 = (fun _ => -C0) v0 := by
          rw [← hF, hF1eq]
        simp only [] at hval
        linarith [hC0pos, hval]
    · rcases hrep1C C hC with ⟨D, hD, hBDs, i, hF1eq, -⟩ | ⟨hF1eq, -⟩ | ⟨-, haeq⟩
      · exfalso
        have hval : Ffun (sC C hC) (hsC C hC) D hD hBDs i v0 = -C0 := by
          rw [← hF1eq, hF]
        linarith [(abs_le.mp (hbound D hD hBDs i)).1, hC0gt, hval]
      · exfalso
        have hval : (fun _ => -C0) v0 = (fun _ => C0) v0 := by
          rw [← hF, hF1eq]
        simp only [] at hval
        linarith [hC0pos, hval]
      · exact haeq
    · rcases hrep2C C hC with ⟨D, hD, hBDs, i, hF2eq, -⟩ | ⟨-, haeq⟩ | ⟨hF2eq, -⟩
      · exfalso
        have hval : Ffun (sC C hC) (hsC C hC) D hD hBDs i v0 = C0 := by
          rw [← hF2eq, hF]
        linarith [(abs_le.mp (hbound D hD hBDs i)).2, hC0gt, hval]
      · exact haeq
      · exfalso
        have hval : (fun _ => C0) v0 = (fun _ => -C0) v0 := by
          rw [← hF, hF2eq]
        simp only [] at hval
        linarith [hC0pos, hval]
    · rcases hrep2C C hC with ⟨D, hD, hBDs, i, hF2eq, -⟩ | ⟨hF2eq, -⟩ | ⟨-, haeq⟩
      · exfalso
        have hval : Ffun (sC C hC) (hsC C hC) D hD hBDs i v0 = -C0 := by
          rw [← hF2eq, hF]
        linarith [(abs_le.mp (hbound D hD hBDs i)).1, hC0gt, hval]
      · exfalso
        have hval : (fun _ => -C0) v0 = (fun _ => C0) v0 := by
          rw [← hF, hF2eq]
        simp only [] at hval
        linarith [hC0pos, hval]
      · exact haeq
  -- Canonical extended indices of a rectilinear cell over a subface.
  have hCanonCell : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ sC C hC),
      ∃ L1 L2 : Fin (k (cellOf τ hτ) + 2),
        L1.val ≤ L2.val ∧ L2.val ≤ L1.val + 1 ∧
        Set.EqOn (F1C C hC) (Fext τ hτ L1) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (F2C C hC) (Fext τ hτ L2) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (⇑(aC C hC)) (⇑(Aext τ hτ L1)) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (⇑(bC C hC)) (⇑(Aext τ hτ L2)) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) := by
    intro C hC τ hτ hτs
    obtain ⟨vτ, hvτs, -, -⟩ := hcentVertex τ hτ
    obtain ⟨xc, hxcint⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
      ⟨vτ, subset_convexHull ℝ _ hvτs⟩
    have hxcspace : xc ∈ K0.space := by
      have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hxcint)
      rwa [hL0space] at hmem
    have hxcB : bpS ⟨xc, hxcspace⟩ ∈ cellOf τ hτ :=
      (hcellOf_spec τ hτ).2 ⟨xc, hxcspace⟩ hxcint
    have hτsSet : (τ : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (sC C hC : Set (EuclideanSpace ℝ (Fin N0))) :=
      Finset.coe_subset.mpr hτs
    rcases hidxC C hC with hcase | hcase | hcase | hcase
    · -- Both heights are sections over cells `D1, D2`.
      obtain ⟨D1, hD1, hBD1s, i1, D2, hD2, hBD2s, i2, hF1eq, hF2eq, haeq, hbeq, hidx⟩ := hcase
      set j1s := σfun D1 hD1 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
        hBD1s i1 with hj1sdef
      set j2s := σfun D2 hD2 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
        hBD2s i2 with hj2sdef
      set j1τ := σfun D1 hD1 (cellOf τ hτ) (hcellOf_spec τ hτ).1
        (hcellTrans (sC C hC) (hsC C hC) τ hτ hτsSet D1 hD1 hBD1s) i1 with hj1τdef
      set j2τ := σfun D2 hD2 (cellOf τ hτ) (hcellOf_spec τ hτ).1
        (hcellTrans (sC C hC) (hsC C hC) τ hτ hτsSet D2 hD2 hBD2s) i2 with hj2τdef
      have hcoh1 : j1τ = σfun (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
          (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet) j1s :=
        hσcoh D1 hD1 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1 hBD1s
          (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet)
          (hcellTrans (sC C hC) (hsC C hC) τ hτ hτsSet D1 hD1 hBD1s) i1 ⟨bpS ⟨xc, hxcspace⟩, hxcB⟩
      have hcoh2 : j2τ = σfun (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
          (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet) j2s :=
        hσcoh D2 hD2 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1 hBD2s
          (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet)
          (hcellTrans (sC C hC) (hsC C hC) τ hτ hτsSet D2 hD2 hBD2s) i2 ⟨bpS ⟨xc, hxcspace⟩, hxcB⟩
      have hle1s : j1s ≤ j2s := by
        obtain ⟨v0, hv0s, -, -⟩ := hcentVertex (sC C hC) (hsC C hC)
        obtain ⟨x0, hx0int⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
          ⟨v0, subset_convexHull ℝ _ hv0s⟩
        have hx0space : x0 ∈ K0.space := by
          have hmem := L0.convexHull_subset_space (hsC C hC) (intrinsicInterior_subset hx0int)
          rwa [hL0space] at hmem
        have hx0B : bpS ⟨x0, hx0space⟩ ∈ cellOf (sC C hC) (hsC C hC) :=
          (hcellOf_spec (sC C hC) (hsC C hC)).2 ⟨x0, hx0space⟩ hx0int
        have hle := hFleC C hC x0 (intrinsicInterior_subset hx0int)
        rw [hF1eq, hF2eq,
          hFint (sC C hC) (hsC C hC) D1 hD1 hBD1s i1 ⟨x0, hx0space⟩ hx0int,
          hFint (sC C hC) (hsC C hC) D2 hD2 hBD2s i2 ⟨x0, hx0space⟩ hx0int] at hle
        exact ((hstack.stack (cellOf (sC C hC) (hsC C hC))
          (hcellOf_spec (sC C hC) (hsC C hC)).1).strictMono ⟨bpS ⟨x0, hx0space⟩, hx0B⟩).le_iff_le.mp hle
      have hmono : (σfun (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
          (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet) j1s).val ≤
        (σfun (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
          (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet) j2s).val :=
        hσmonoPt (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
          (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet) ⟨bpS ⟨xc, hxcspace⟩, hxcB⟩ j1s j2s hle1s
      rw [← hcoh1, ← hcoh2] at hmono
      have hidx12 : j2τ.val ≤ j1τ.val + 1 := by
        by_cases hle : j2s.val ≤ j1s.val
        · have h2 := hσmonoPt (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
            (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet) ⟨bpS ⟨xc, hxcspace⟩, hxcB⟩ j2s j1s hle
          rw [← hcoh2, ← hcoh1] at h2
          omega
        · have hjeq : j2s.val = j1s.val + 1 := by
            have h1 : j2s.val ≤ j1s.val + 1 := hidx
            omega
          have hjlt : j1s.val + 1 < k (cellOf (sC C hC) (hsC C hC)) := by
            have h1 := j2s.isLt
            omega
          have hsucc := hσsucc (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
            (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet) ⟨bpS ⟨xc, hxcspace⟩, hxcB⟩ j1s hjlt
          have hFinEq : (⟨j1s.val + 1, hjlt⟩ : Fin (k (cellOf (sC C hC) (hsC C hC)))) = j2s :=
            Fin.eq_of_val_eq hjeq.symm
          rw [hFinEq, ← hcoh2, ← hcoh1] at hsucc
          exact hsucc
      refine ⟨⟨j1τ.val + 1, by have h1 := j1τ.isLt; omega⟩,
        ⟨j2τ.val + 1, by have h1 := j2τ.isLt; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show j1τ.val + 1 ≤ j2τ.val + 1
        omega
      · show j2τ.val + 1 ≤ (j1τ.val + 1) + 1
        omega
      · refine hEqOnInt τ hτ ((hF1contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
        · exact (hFcont τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1τ).congr
            (fun x _ => hFextSucc τ hτ j1τ x)
        · have hyK : y ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hy)
            rwa [hL0space] at hmem
          rw [hF1eq, hFcanon (sC C hC) (hsC C hC) τ hτ hτs D1 hD1 hBD1s i1 ⟨y, hyK⟩ hy,
            ← hj1τdef, hFextSucc τ hτ j1τ y]
      · refine hEqOnInt τ hτ ((hF2contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
        · exact (hFcont τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2τ).congr
            (fun x _ => hFextSucc τ hτ j2τ x)
        · have hyK : y ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hy)
            rwa [hL0space] at hmem
          rw [hF2eq, hFcanon (sC C hC) (hsC C hC) τ hτ hτs D2 hD2 hBD2s i2 ⟨y, hyK⟩ hy,
            ← hj2τdef, hFextSucc τ hτ j2τ y]
      · refine hEqOnInt τ hτ (aC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
        · exact (aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1τ).continuous.continuousOn.congr
            (fun x _ => hAextSucc τ hτ j1τ x)
        · have hyK : y ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hy)
            rwa [hL0space] at hmem
          rw [haeq, haffCanon (sC C hC) (hsC C hC) τ hτ hτs D1 hD1 hBD1s i1 ⟨y, hyK⟩ hy,
            ← hj1τdef, hAextSucc τ hτ j1τ y]
      · refine hEqOnInt τ hτ (bC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
        · exact (aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2τ).continuous.continuousOn.congr
            (fun x _ => hAextSucc τ hτ j2τ x)
        · have hyK : y ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hy)
            rwa [hL0space] at hmem
          rw [hbeq, haffCanon (sC C hC) (hsC C hC) τ hτ hτs D2 hD2 hBD2s i2 ⟨y, hyK⟩ hy,
            ← hj2τdef, hAextSucc τ hτ j2τ y]
    · -- Lower height is the constant `-C0`.
      obtain ⟨D2, hD2, hBD2s, i2, hF1eq, hF2eq, haeq, hbeq, hσ0⟩ := hcase
      set j2τ := σfun D2 hD2 (cellOf τ hτ) (hcellOf_spec τ hτ).1
        (hcellTrans (sC C hC) (hsC C hC) τ hτ hτsSet D2 hD2 hBD2s) i2 with hj2τdef
      have hkpos : 0 < k (cellOf (sC C hC) (hsC C hC)) :=
        Nat.lt_of_le_of_lt (Nat.zero_le _)
          (σfun D2 hD2 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
            hBD2s i2).isLt
      have hj2τ0 : j2τ.val = 0 := by
        have hcoh : j2τ = σfun (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
            (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet)
            (σfun D2 hD2 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
              hBD2s i2) :=
          hσcoh D2 hD2 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1 hBD2s
            (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet)
            (hcellTrans (sC C hC) (hsC C hC) τ hτ hτsSet D2 hD2 hBD2s) i2 ⟨bpS ⟨xc, hxcspace⟩, hxcB⟩
        have hfirst := hσfirst (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
          (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet) ⟨bpS ⟨xc, hxcspace⟩, hxcB⟩ hkpos
        rw [hcoh, hσ0, hfirst]
      refine ⟨⟨0, by omega⟩, ⟨j2τ.val + 1, by have h1 := j2τ.isLt; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show 0 ≤ j2τ.val + 1
        omega
      · show j2τ.val + 1 ≤ 0 + 1
        rw [hj2τ0]
      · refine hEqOnInt τ hτ ((hF1contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
        · exact continuousOn_const.congr (fun x _ => hFext0 τ hτ _ rfl x)
        · rw [hF1eq, hFext0 τ hτ _ rfl y]
      · refine hEqOnInt τ hτ ((hF2contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
        · exact (hFcont τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2τ).congr
            (fun x _ => hFextSucc τ hτ j2τ x)
        · have hyK : y ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hy)
            rwa [hL0space] at hmem
          rw [hF2eq, hFcanon (sC C hC) (hsC C hC) τ hτ hτs D2 hD2 hBD2s i2 ⟨y, hyK⟩ hy,
            ← hj2τdef, hFextSucc τ hτ j2τ y]
      · refine hEqOnInt τ hτ (aC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
        · exact continuousOn_const.congr (fun x _ => hAext0 τ hτ _ rfl x)
        · rw [haeq, hAext0 τ hτ _ rfl y]; rfl
      · refine hEqOnInt τ hτ (bC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
        · exact (aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2τ).continuous.continuousOn.congr
            (fun x _ => hAextSucc τ hτ j2τ x)
        · have hyK : y ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hy)
            rwa [hL0space] at hmem
          rw [hbeq, haffCanon (sC C hC) (hsC C hC) τ hτ hτs D2 hD2 hBD2s i2 ⟨y, hyK⟩ hy,
            ← hj2τdef, hAextSucc τ hτ j2τ y]
    · -- Upper height is the constant `C0`.
      obtain ⟨D1, hD1, hBD1s, i1, hF1eq, hF2eq, haeq, hbeq, hσlast⟩ := hcase
      set j1τ := σfun D1 hD1 (cellOf τ hτ) (hcellOf_spec τ hτ).1
        (hcellTrans (sC C hC) (hsC C hC) τ hτ hτsSet D1 hD1 hBD1s) i1 with hj1τdef
      have hkpos : 0 < k (cellOf (sC C hC) (hsC C hC)) := by
        have h1 := (σfun D1 hD1 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
          hBD1s i1).isLt
        omega
      have hj1τval : j1τ.val = k (cellOf τ hτ) - 1 := by
        have hcoh : j1τ = σfun (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
            (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet)
            (σfun D1 hD1 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
              hBD1s i1) :=
          hσcoh D1 hD1 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1 hBD1s
            (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet)
            (hcellTrans (sC C hC) (hsC C hC) τ hτ hτsSet D1 hD1 hBD1s) i1 ⟨bpS ⟨xc, hxcspace⟩, hxcB⟩
        have hFinEq : (σfun D1 hD1 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
            hBD1s i1) = ⟨k (cellOf (sC C hC) (hsC C hC)) - 1, by omega⟩ :=
          Fin.eq_of_val_eq (by show (σfun D1 hD1 (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1 hBD1s i1).val = k (cellOf (sC C hC) (hsC C hC)) - 1; omega)
        have hlast := hσlastfirst (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
          (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet) ⟨bpS ⟨xc, hxcspace⟩, hxcB⟩ hkpos
        rw [hcoh, hFinEq, hlast]
      refine ⟨⟨j1τ.val + 1, by have h1 := j1τ.isLt; omega⟩,
        ⟨k (cellOf τ hτ) + 1, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show j1τ.val + 1 ≤ k (cellOf τ hτ) + 1
        have h1 := j1τ.isLt
        omega
      · show k (cellOf τ hτ) + 1 ≤ (j1τ.val + 1) + 1
        have h1 := j1τ.isLt
        omega
      · refine hEqOnInt τ hτ ((hF1contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
        · exact (hFcont τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1τ).congr
            (fun x _ => hFextSucc τ hτ j1τ x)
        · have hyK : y ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hy)
            rwa [hL0space] at hmem
          rw [hF1eq, hFcanon (sC C hC) (hsC C hC) τ hτ hτs D1 hD1 hBD1s i1 ⟨y, hyK⟩ hy,
            ← hj1τdef, hFextSucc τ hτ j1τ y]
      · refine hEqOnInt τ hτ ((hF2contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
        · exact continuousOn_const.congr (fun x _ => hFextTop τ hτ _ rfl x)
        · rw [hF2eq, hFextTop τ hτ _ rfl y]
      · refine hEqOnInt τ hτ (aC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
        · exact (aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1τ).continuous.continuousOn.congr
            (fun x _ => hAextSucc τ hτ j1τ x)
        · have hyK : y ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hy)
            rwa [hL0space] at hmem
          rw [haeq, haffCanon (sC C hC) (hsC C hC) τ hτ hτs D1 hD1 hBD1s i1 ⟨y, hyK⟩ hy,
            ← hj1τdef, hAextSucc τ hτ j1τ y]
      · refine hEqOnInt τ hτ (bC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
        · exact continuousOn_const.congr (fun x _ => hAextTop τ hτ _ rfl x)
        · rw [hbeq, hAextTop τ hτ _ rfl y]; rfl
    · -- Constant heights.
      rcases hcase with ⟨hF1eq, hF2eq⟩ | ⟨hF1eq, hF2eq⟩ | hD3
      · refine ⟨⟨k (cellOf τ hτ) + 1, by omega⟩, ⟨k (cellOf τ hτ) + 1, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show k (cellOf τ hτ) + 1 ≤ k (cellOf τ hτ) + 1
          omega
        · show k (cellOf τ hτ) + 1 ≤ (k (cellOf τ hτ) + 1) + 1
          omega
        · refine hEqOnInt τ hτ ((hF1contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hFextTop τ hτ _ rfl x)
          · rw [hF1eq, hFextTop τ hτ _ rfl y]
        · refine hEqOnInt τ hτ ((hF2contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hFextTop τ hτ _ rfl x)
          · rw [hF2eq, hFextTop τ hτ _ rfl y]
        · refine hEqOnInt τ hτ (aC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hAextTop τ hτ _ rfl x)
          · rw [(hconstRep C hC).1 hF1eq, hAextTop τ hτ _ rfl y]; rfl
        · refine hEqOnInt τ hτ (bC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hAextTop τ hτ _ rfl x)
          · rw [(hconstRep C hC).2.2.1 hF2eq, hAextTop τ hτ _ rfl y]; rfl
      · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show 0 ≤ 0
          omega
        · show 0 ≤ 0 + 1
          omega
        · refine hEqOnInt τ hτ ((hF1contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hFext0 τ hτ _ rfl x)
          · rw [hF1eq, hFext0 τ hτ _ rfl y]
        · refine hEqOnInt τ hτ ((hF2contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hFext0 τ hτ _ rfl x)
          · rw [hF2eq, hFext0 τ hτ _ rfl y]
        · refine hEqOnInt τ hτ (aC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hAext0 τ hτ _ rfl x)
          · rw [(hconstRep C hC).2.1 hF1eq, hAext0 τ hτ _ rfl y]; rfl
        · refine hEqOnInt τ hτ (bC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hAext0 τ hτ _ rfl x)
          · rw [(hconstRep C hC).2.2.2 hF2eq, hAext0 τ hτ _ rfl y]; rfl
      · obtain ⟨hF1eq, hF2eq⟩ := hD3
        have haCeq : aC C hC = ContinuousAffineMap.const ℝ _ (-C0) := (hconstRep C hC).2.1 hF1eq
        have hbCeq : bC C hC = ContinuousAffineMap.const ℝ _ C0 := (hconstRep C hC).2.2.1 hF2eq
        have hk0s : k (cellOf (sC C hC) (hsC C hC)) = 0 := by
          by_cases hkpos : 0 < k (cellOf (sC C hC) (hsC C hC))
          · exfalso
            obtain ⟨v0, hv0s, hv0space, hv0B⟩ := hcentVertex (sC C hC) (hsC C hC)
            have hv0hull : v0 ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) :=
              subset_convexHull ℝ _ hv0s
            have hSfamBnd : ∀ (a : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ),
                ((sC C hC), a) ∈ Sfam →
                ∀ x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))),
                a x ∈ Set.Icc (-C0) C0 := by
              intro a ha x hx
              rw [hSfamdef] at ha
              rcases ha with ⟨-, t, ht, D, hD, hBD, i, hsub, hpeq⟩ | ⟨-, hconst⟩
              · have haeq : a = aff t ht D hD hBD i := congrArg Prod.snd hpeq
                have hBDs := hcellTrans t ht (sC C hC) (hsC C hC) hsub D hD hBD
                have h1 : a x = aff (sC C hC) (hsC C hC) (cellOf (sC C hC) (hsC C hC))
                    (hcellOf_spec (sC C hC) (hsC C hC)).1 subset_closure
                    (σfun D hD (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
                      hBDs i) x := by
                  rw [haeq, haffEqOn (sC C hC) (hsC C hC) t ht hsub D hD hBD hBDs i hx,
                    haffNorm (sC C hC) (hsC C hC) D hD hBDs i hx]
                rw [h1]
                have hb : |aff (sC C hC) (hsC C hC) (cellOf (sC C hC) (hsC C hC))
                    (hcellOf_spec (sC C hC) (hsC C hC)).1 subset_closure
                    (σfun D hD (cellOf (sC C hC) (hsC C hC)) (hcellOf_spec (sC C hC) (hsC C hC)).1
                      hBDs i) x| ≤ M := by
                  refine haffAbsHull (fun v hv => ?_) hx
                  rw [haff (sC C hC) (hsC C hC) _ _ _ _ (Finset.mem_coe.mpr hv)]
                  exact hM (sC C hC) (hsC C hC) _ _ _ _ v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
                exact ⟨(neg_le_neg hC0M).trans (abs_le.mp hb).1, (abs_le.mp hb).2.trans hC0M⟩
              · rcases hconst with hconst | hconst
                · have ha2 : a = ContinuousAffineMap.const ℝ _ C0 := hconst
                  rw [ha2]
                  exact ⟨by show (-C0 : ℝ) ≤ C0; linarith [hC0nn], le_refl C0⟩
                · have ha2 : a = ContinuousAffineMap.const ℝ _ (-C0) := hconst
                  rw [ha2]
                  exact ⟨le_refl (-C0), by show (-C0 : ℝ) ≤ C0; linarith [hC0nn]⟩
            have hmemBot : (v0, -C0) ∈ C := by
              rw [hCeqC C hC, haCeq, hbCeq, TauCeti.mem_closedRegionBetween]
              refine ⟨hv0hull, ⟨le_refl _, ?_⟩⟩
              show (-C0 : ℝ) ≤ C0
              linarith [hC0nn]
            have hmemTop : (v0, C0) ∈ C := by
              rw [hCeqC C hC, haCeq, hbCeq, TauCeti.mem_closedRegionBetween]
              refine ⟨hv0hull, ⟨?_, le_refl _⟩⟩
              show (-C0 : ℝ) ≤ C0
              linarith [hC0nn]
            rcases TauCeti.mem_rectilinearCells.mp hC with hCgraph | hCband
            · obtain ⟨p0, -, hCeq0⟩ := TauCeti.mem_rectilinearGraphs.mp hCgraph
              rw [← hCeq0] at hmemBot hmemTop
              obtain ⟨x1, -, hx1eq⟩ := hmemBot
              obtain ⟨x2, -, hx2eq⟩ := hmemTop
              have h1fst : x1 = v0 := congrArg Prod.fst hx1eq
              have h2fst : x2 = v0 := congrArg Prod.fst hx2eq
              have e1 : p0.2 v0 = -C0 := by
                rw [← h1fst]
                exact congrArg Prod.snd hx1eq
              have e2 : p0.2 v0 = C0 := by
                rw [← h2fst]
                exact congrArg Prod.snd hx2eq
              linarith [hC0pos, e1, e2]
            · obtain ⟨s0, a0, b0, ha0S, hb0S, hconsec, hCeq0⟩ :=
                TauCeti.mem_rectilinearBands.mp hCband
              have hhull : convexHull ℝ (s0 : Set (EuclideanSpace ℝ (Fin N0))) =
                  convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) := by
                ext x
                constructor
                · intro hx
                  have hmem : (x, a0 x) ∈ C := by
                    rw [← hCeq0, TauCeti.mem_closedRegionBetween]
                    refine ⟨hx, ⟨le_refl _, ?_⟩⟩
                    exact haffleHull hconsec.le hx
                  rw [hCeqC C hC] at hmem
                  exact (TauCeti.mem_closedRegionBetween.mp hmem).1
                · intro hx
                  have hmem : (x, -C0) ∈ C := by
                    rw [hCeqC C hC, haCeq, hbCeq, TauCeti.mem_closedRegionBetween]
                    refine ⟨hx, ⟨le_refl _, ?_⟩⟩
                    show (-C0 : ℝ) ≤ C0
                    linarith [hC0nn]
                  rw [← hCeq0] at hmem
                  exact (TauCeti.mem_closedRegionBetween.mp hmem).1
              have hs0sub : s0 ⊆ sC C hC :=
                (L0.face_subset_face_iff (hS1 (s0, a0) ha0S) (hsC C hC)).1 hhull.le
              have hsCsub : sC C hC ⊆ s0 :=
                (L0.face_subset_face_iff (hsC C hC) (hS1 (s0, a0) ha0S)).1 hhull.ge
              have hs0eq : s0 = sC C hC := Finset.Subset.antisymm hs0sub hsCsub
              subst hs0eq
              have ha0eq : ∀ x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))),
                  a0 x = -C0 := by
                intro x hx
                have hmem : (x, -C0) ∈ C := by
                  rw [hCeqC C hC, haCeq, hbCeq, TauCeti.mem_closedRegionBetween]
                  refine ⟨hx, ⟨le_refl _, ?_⟩⟩
                  show (-C0 : ℝ) ≤ C0
                  linarith [hC0nn]
                rw [← hCeq0] at hmem
                have hle : ((a0 : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ) x) ≤ -C0 :=
                  (TauCeti.mem_closedRegionBetween.mp hmem).2.1
                exact le_antisymm hle (hSfamBnd a0 ha0S x hx).1
              have hb0eq : ∀ x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))),
                  b0 x = C0 := by
                intro x hx
                have hmem : (x, C0) ∈ C := by
                  rw [hCeqC C hC, haCeq, hbCeq, TauCeti.mem_closedRegionBetween]
                  refine ⟨hx, ⟨?_, le_refl _⟩⟩
                  show (-C0 : ℝ) ≤ C0
                  linarith [hC0nn]
                rw [← hCeq0] at hmem
                have hle : C0 ≤ ((b0 : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ) x) :=
                  (TauCeti.mem_closedRegionBetween.mp hmem).2.2
                exact le_antisymm (hSfamBnd b0 hb0S x hx).2 hle
              set c0 := aff (sC C hC) (hsC C hC) (cellOf (sC C hC) (hsC C hC))
                (hcellOf_spec (sC C hC) (hsC C hC)).1 subset_closure ⟨0, hkpos⟩ with hc0def
              have hc0S : ((sC C hC), c0) ∈ Sfam := by
                rw [hSfamdef]
                exact Or.inl ⟨hsC C hC, (sC C hC), hsC C hC, cellOf (sC C hC) (hsC C hC),
                  (hcellOf_spec (sC C hC) (hsC C hC)).1, subset_closure, ⟨0, hkpos⟩,
                  Finset.Subset.refl _, rfl⟩
              have hc0bnd : ∀ v ∈ (sC C hC : Set (EuclideanSpace ℝ (Fin N0))), |c0 v| ≤ M := by
                intro v hv
                rw [hc0def, haff (sC C hC) (hsC C hC) _ _ _ ⟨0, hkpos⟩ hv]
                exact hM (sC C hC) (hsC C hC) _ _ _ ⟨0, hkpos⟩ v
                  (subset_convexHull ℝ _ (Finset.mem_coe.mp hv))
              have hle1 : ∀ v ∈ (sC C hC), a0 v ≤ c0 v := by
                intro v hv
                rw [ha0eq v (subset_convexHull ℝ _ hv)]
                have hb := abs_le.mp (hc0bnd v (Finset.mem_coe.mpr hv))
                linarith [hb.1, hC0M]
              have hle2 : ∀ v ∈ (sC C hC), c0 v ≤ b0 v := by
                intro v hv
                rw [hb0eq v (subset_convexHull ℝ _ hv)]
                have hb := abs_le.mp (hc0bnd v (Finset.mem_coe.mpr hv))
                linarith [hb.2, hC0M]
              rcases hconsec.eq_or_eq c0 hc0S hle1 hle2 with hagree | hagree
              · have e1 : c0 v0 = -C0 := (hagree v0 hv0s).trans (ha0eq v0 hv0hull)
                have hb := abs_le.mp (hc0bnd v0 (Finset.mem_coe.mpr hv0s))
                linarith [hC0gt, hb.1, e1]
              · have e1 : c0 v0 = C0 := (hagree v0 hv0s).trans (hb0eq v0 hv0hull)
                have hb := abs_le.mp (hc0bnd v0 (Finset.mem_coe.mpr hv0s))
                linarith [hC0gt, hb.2, e1]
          · exact Nat.eq_zero_of_not_pos hkpos
        have hk0τ : k (cellOf τ hτ) = 0 := by
          by_cases hkτ : 0 < k (cellOf τ hτ)
          · exfalso
            obtain ⟨j, -⟩ := hσsurj (cellOf (sC C hC) (hsC C hC))
              (hcellOf_spec (sC C hC) (hsC C hC)).1 (cellOf τ hτ) (hcellOf_spec τ hτ).1
              (hcellMono (sC C hC) (hsC C hC) τ hτ hτsSet) ⟨0, hkτ⟩
            have h1 := j.isLt
            omega
          · exact Nat.eq_zero_of_not_pos hkτ
        refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show 0 ≤ 1
          omega
        · show 1 ≤ 0 + 1
          omega
        · refine hEqOnInt τ hτ ((hF1contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hFext0 τ hτ _ rfl x)
          · rw [hF1eq, hFext0 τ hτ _ rfl y]
        · refine hEqOnInt τ hτ ((hF2contC C hC).mono (convexHull_mono hτsSet)) ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hFextTop τ hτ _ (by show (1 : ℕ) = k (cellOf τ hτ) + 1; rw [hk0τ]) x)
          · rw [hF2eq, hFextTop τ hτ _ (by show (1 : ℕ) = k (cellOf τ hτ) + 1; rw [hk0τ]) y]
        · refine hEqOnInt τ hτ (aC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hAext0 τ hτ _ rfl x)
          · rw [haCeq, hAext0 τ hτ _ rfl y]; rfl
        · refine hEqOnInt τ hτ (bC C hC).continuous.continuousOn ?_ (fun y hy => ?_)
          · exact continuousOn_const.congr (fun x _ => hAextTop τ hτ _ (by show (1 : ℕ) = k (cellOf τ hτ) + 1; rw [hk0τ]) x)
          · rw [hbCeq, hAextTop τ hτ _ (by show (1 : ℕ) = k (cellOf τ hτ) + 1; rw [hk0τ]) y]; rfl
  -- On a rectilinear cell, `Φ` is the vertInterp between its true heights.
  exact ⟨hFextSucc, hAextSucc, hconstRep, hCanonCell⟩

end HodgeAtoms
