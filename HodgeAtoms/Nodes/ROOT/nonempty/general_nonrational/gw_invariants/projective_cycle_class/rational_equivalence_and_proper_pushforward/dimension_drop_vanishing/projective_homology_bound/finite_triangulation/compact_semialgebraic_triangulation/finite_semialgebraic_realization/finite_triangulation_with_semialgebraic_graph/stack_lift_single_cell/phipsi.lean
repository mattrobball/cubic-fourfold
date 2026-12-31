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

theorem stackLiftPhiPsi {n : ℕ} {N0 : ℕ}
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
    :
    ∃ (Φ Ψ : EuclideanSpace ℝ (Fin N0) × ℝ → EuclideanSpace ℝ (Fin N0) × ℝ),
      (∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) →
      (⇑(aC C hC)) x ∈ Set.Icc (-C0) C0 ∧ (⇑(bC C hC)) x ∈ Set.Icc (-C0) C0 ∧
      F1C C hC x ∈ Set.Icc (-C0) C0 ∧ F2C C hC x ∈ Set.Icc (-C0) C0) ∧
        (∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space)
      (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))),
      Ffun s hs D hD hBDs i y.val =
        Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) y.val) ∧
        (∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space)
      (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))),
      aff s hs D hD hBDs i y.val =
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) y.val) ∧
        (∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (hC0 : 0 < k C), 0 < k B) ∧
        (∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (hC0 : 0 < k C),
      σfun C hC B hB hsub ⟨0, hC0⟩ = ⟨0, (Nat.lt_of_le_of_lt (Nat.zero_le _) (σfun C hC B hB hsub ⟨0, hC0⟩).isLt)⟩) ∧
        (∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (hC0 : 0 < k C),
      σfun C hC B hB hsub ⟨k C - 1, by omega⟩ =
        ⟨k B - 1, by have h1 := (Nat.lt_of_le_of_lt (Nat.zero_le _) (σfun C hC B hB hsub ⟨0, hC0⟩).isLt); omega⟩) ∧
        (∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) →
      Fext τ hτ i x ∈ Set.Icc (-C0) C0) ∧
        (∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) →
      Aext τ hτ i x ∈ Set.Icc (-C0) C0) ∧
        (∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i j : Fin (k (cellOf τ hτ) + 2)), i.val ≤ j.val →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        Fext τ hτ i x ≤ Fext τ hτ j x) ∧
        (∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i j : Fin (k (cellOf τ hτ) + 2)), i.val ≤ j.val →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        Aext τ hτ i x ≤ Aext τ hτ j x) ∧
        (∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 →
      ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (l : Fin (k (cellOf τ hτ) + 1)),
      p.1 ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
      Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ p.1 ≤ p.2 →
      p.2 ≤ Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ p.1 →
      Φ p = vertInterp (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
        (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
        (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
        (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)) p) ∧
        (∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 →
      ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (l : Fin (k (cellOf τ hτ) + 1)),
      p.1 ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
      Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ p.1 ≤ p.2 →
      p.2 ≤ Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ p.1 →
      Ψ p = vertInterp (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
        (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩))
        (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
        (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩) p) ∧
        (∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 → (Φ p).1 = p.1) ∧
        (∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 → (Ψ p).1 = p.1) ∧
        (∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 → Ψ (Φ p) = p) ∧
        (∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 → Φ (Ψ p) = p) := by
  classical
  set Tset : Set (Set (EuclideanSpace ℝ (Fin N0) × ℝ)) :=
    {C' | ∃ C, ∃ hC : C ∈ TauCeti.rectilinearCells Sfam,
      C' = TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))))} with hTsetdef
  have hΦexists : ∀ p : EuclideanSpace ℝ (Fin N0) × ℝ,
      ∃ q : EuclideanSpace ℝ (Fin N0) × ℝ,
        (p.1 ∈ L0.space ∧ p.2 ∈ Set.Icc (-C0) C0 →
          ∃ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
            (l : Fin (k (cellOf τ hτ) + 1)),
            p.1 ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
            Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ p.1 ≤ p.2 ∧
            p.2 ≤ Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ p.1 ∧
            q = vertInterp (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
              (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
              (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
              (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)) p) ∧
        (¬(p.1 ∈ L0.space ∧ p.2 ∈ Set.Icc (-C0) C0) → q = p) := by
    intro p
    by_cases h : p.1 ∈ L0.space ∧ p.2 ∈ Set.Icc (-C0) C0
    · obtain ⟨τ, hτhx, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior h.1
      obtain ⟨hτ, hxτ⟩ := hτhx
      have h0v : (fun i => Aext τ hτ i p.1) ⟨0, by omega⟩ = -C0 :=
        hAext0 τ hτ ⟨0, by omega⟩ rfl p.1
      have htopv : (fun i => Aext τ hτ i p.1) ⟨k (cellOf τ hτ) + 1, by omega⟩ = C0 :=
        hAextTop τ hτ ⟨k (cellOf τ hτ) + 1, by omega⟩ rfl p.1
      obtain ⟨l, hl1, hl2⟩ := hbracket (k (cellOf τ hτ)) (fun i => Aext τ hτ i p.1) (fun i j hij => hAextStrict τ hτ p.1 hxτ i j hij) h0v htopv p.2 h.2
      exact ⟨vertInterp (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
          (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
          (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
          (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)) p,
        fun _ => ⟨τ, hτ, l, hxτ, hl1, hl2, rfl⟩, fun hcon => absurd h hcon⟩
    · exact ⟨p, fun hh => absurd hh h, fun _ => rfl⟩
  choose Φ hΦspec using hΦexists
  have hΨexists : ∀ p : EuclideanSpace ℝ (Fin N0) × ℝ,
      ∃ q : EuclideanSpace ℝ (Fin N0) × ℝ,
        (p.1 ∈ L0.space ∧ p.2 ∈ Set.Icc (-C0) C0 →
          ∃ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
            (l : Fin (k (cellOf τ hτ) + 1)),
            p.1 ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
            Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ p.1 ≤ p.2 ∧
            p.2 ≤ Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ p.1 ∧
            q = vertInterp (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
              (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩))
              (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
              (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩) p) ∧
        (¬(p.1 ∈ L0.space ∧ p.2 ∈ Set.Icc (-C0) C0) → q = p) := by
    intro p
    by_cases h : p.1 ∈ L0.space ∧ p.2 ∈ Set.Icc (-C0) C0
    · obtain ⟨τ, hτhx, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior h.1
      obtain ⟨hτ, hxτ⟩ := hτhx
      have h0v : (fun i => Fext τ hτ i p.1) ⟨0, by omega⟩ = -C0 :=
        hFext0 τ hτ ⟨0, by omega⟩ rfl p.1
      have htopv : (fun i => Fext τ hτ i p.1) ⟨k (cellOf τ hτ) + 1, by omega⟩ = C0 :=
        hFextTop τ hτ ⟨k (cellOf τ hτ) + 1, by omega⟩ rfl p.1
      obtain ⟨l, hl1, hl2⟩ := hbracket (k (cellOf τ hτ)) (fun i => Fext τ hτ i p.1) (fun i j hij => hFextStrict τ hτ ⟨p.1, hL0space ▸ h.1⟩ hxτ i j hij) h0v htopv p.2 h.2
      exact ⟨vertInterp (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
          (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩))
          (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
          (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩) p,
        fun _ => ⟨τ, hτ, l, hxτ, hl1, hl2, rfl⟩, fun hcon => absurd h hcon⟩
    · exact ⟨p, fun hh => absurd hh h, fun _ => rfl⟩
  choose Ψ hΨspec using hΨexists
  -- Bounds for cell heights and sections on their hulls.
  have hboundCell : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) →
      (⇑(aC C hC)) x ∈ Set.Icc (-C0) C0 ∧ (⇑(bC C hC)) x ∈ Set.Icc (-C0) C0 ∧
      F1C C hC x ∈ Set.Icc (-C0) C0 ∧ F2C C hC x ∈ Set.Icc (-C0) C0 := by
    intro C hC x hx
    have hbA : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
        (hBDs : cellOf (sC C hC) (hsC C hC) ⊆ closure D) (i : Fin (k D)),
        |aff (sC C hC) (hsC C hC) D hD hBDs i x| ≤ M := by
      intro D hD hBDs i
      refine haffAbsHull (fun v hv => ?_) hx
      rw [haff (sC C hC) (hsC C hC) D hD hBDs i (Finset.mem_coe.mpr hv)]
      exact hM (sC C hC) (hsC C hC) D hD hBDs i v (subset_convexHull ℝ _ hv)
    have hbF : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
        (hBDs : cellOf (sC C hC) (hsC C hC) ⊆ closure D) (i : Fin (k D)),
        |Ffun (sC C hC) (hsC C hC) D hD hBDs i x| ≤ M :=
      fun D hD hBDs i => abs_le.mpr ⟨(abs_le.mp (hM (sC C hC) (hsC C hC) D hD hBDs i x hx)).1,
        (abs_le.mp (hM (sC C hC) (hsC C hC) D hD hBDs i x hx)).2⟩
    have hboundA : (⇑(aC C hC)) x ∈ Set.Icc (-C0) C0 := by
      rcases hrep1C C hC with ⟨D, hD, hBDs, i, -, ha1eq⟩ | ⟨-, ha1eq⟩ | ⟨-, ha1eq⟩
      · rw [ha1eq]
        exact ⟨(neg_le_neg hC0M).trans (abs_le.mp (hbA D hD hBDs i)).1,
          (abs_le.mp (hbA D hD hBDs i)).2.trans hC0M⟩
      · rw [ha1eq]
        exact ⟨neg_le_self hC0nn, le_refl _⟩
      · rw [ha1eq]
        exact ⟨le_refl _, neg_le_self hC0nn⟩
    have hboundB : (⇑(bC C hC)) x ∈ Set.Icc (-C0) C0 := by
      rcases hrep2C C hC with ⟨D, hD, hBDs, i, -, hb2eq⟩ | ⟨-, hb2eq⟩ | ⟨-, hb2eq⟩
      · rw [hb2eq]
        exact ⟨(neg_le_neg hC0M).trans (abs_le.mp (hbA D hD hBDs i)).1,
          (abs_le.mp (hbA D hD hBDs i)).2.trans hC0M⟩
      · rw [hb2eq]
        exact ⟨neg_le_self hC0nn, le_refl _⟩
      · rw [hb2eq]
        exact ⟨le_refl _, neg_le_self hC0nn⟩
    have hboundF1 : F1C C hC x ∈ Set.Icc (-C0) C0 := by
      rcases hrep1C C hC with ⟨D, hD, hBDs, i, hF1eq, -⟩ | ⟨hF1eq, -⟩ | ⟨hF1eq, -⟩
      · rw [hF1eq]
        exact ⟨(neg_le_neg hC0M).trans (abs_le.mp (hbF D hD hBDs i)).1,
          (abs_le.mp (hbF D hD hBDs i)).2.trans hC0M⟩
      · rw [hF1eq]
        exact ⟨neg_le_self hC0nn, le_refl _⟩
      · rw [hF1eq]
        exact ⟨le_refl _, neg_le_self hC0nn⟩
    have hboundF2 : F2C C hC x ∈ Set.Icc (-C0) C0 := by
      rcases hrep2C C hC with ⟨D, hD, hBDs, i, hF2eq, -⟩ | ⟨hF2eq, -⟩ | ⟨hF2eq, -⟩
      · rw [hF2eq]
        exact ⟨(neg_le_neg hC0M).trans (abs_le.mp (hbF D hD hBDs i)).1,
          (abs_le.mp (hbF D hD hBDs i)).2.trans hC0M⟩
      · rw [hF2eq]
        exact ⟨neg_le_self hC0nn, le_refl _⟩
      · rw [hF2eq]
        exact ⟨le_refl _, neg_le_self hC0nn⟩
    exact ⟨hboundA, hboundB, hboundF1, hboundF2⟩
  -- Canonical values of extended heights and interpolants over a subface.
  have hFcanon : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space)
      (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))),
      Ffun s hs D hD hBDs i y.val =
        Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) y.val := by
    intro s hs τ hτ hτs D hD hBDs i y hy
    exact (hFvalτ s hs τ hτ hτs D hD hBDs i y (intrinsicInterior_subset hy)
        ((hcellOf_spec τ hτ).2 y hy)).trans
      ((congrArg (fun j => θ (cellOf τ hτ) j ⟨bpS y, (hcellOf_spec τ hτ).2 y hy⟩)
        (hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i)
          ⟨bpS y, (hcellOf_spec τ hτ).2 y hy⟩)).symm.trans
        (hFint τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) y hy).symm)
  have haffCanon : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space)
      (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))),
      aff s hs D hD hBDs i y.val =
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) y.val := by
    intro s hs τ hτ hτs D hD hBDs i y hy
    exact (haffEqOn τ hτ s hs (Finset.coe_subset.mpr hτs) D hD hBDs
        (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i
        (intrinsicInterior_subset hy)).trans
      (haffNorm τ hτ D hD (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i
        (intrinsicInterior_subset hy))
  -- Surjective monotone index maps fix the first and last indices.
  have hBpos : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (hC0 : 0 < k C), 0 < k B :=
    fun C hC B hB hsub hC0 =>
      Nat.lt_of_le_of_lt (Nat.zero_le _) (σfun C hC B hB hsub ⟨0, hC0⟩).isLt
  have hσfirst : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (hC0 : 0 < k C),
      σfun C hC B hB hsub ⟨0, hC0⟩ = ⟨0, hBpos C hC B hB hsub hC0⟩ := by
    intro C hC B hB hsub x hC0
    apply Fin.eq_of_val_eq
    by_contra hne
    obtain ⟨j', hj'⟩ := hσsurj C hC B hB hsub ⟨0, hBpos C hC B hB hsub hC0⟩
    have hle := hσmonoPt C hC B hB hsub x ⟨0, hC0⟩ j' (Nat.zero_le _)
    have hj'v : (σfun C hC B hB hsub j').val = 0 := congrArg Fin.val hj'
    have hle2 : (σfun C hC B hB hsub ⟨0, hC0⟩).val ≤ (σfun C hC B hB hsub j').val := hle
    rw [hj'v] at hle2
    exact hne (le_antisymm hle2 (Nat.zero_le _))
  have hσlastfirst : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (hC0 : 0 < k C),
      σfun C hC B hB hsub ⟨k C - 1, by omega⟩ =
        ⟨k B - 1, by have h1 := hBpos C hC B hB hsub hC0; omega⟩ := by
    intro C hC B hB hsub x hC0
    apply Fin.eq_of_val_eq
    refine le_antisymm (Nat.le_pred_of_lt (σfun C hC B hB hsub ⟨k C - 1, by omega⟩).isLt) ?_
    obtain ⟨j', hj'⟩ := hσsurj C hC B hB hsub
      ⟨k B - 1, by have h1 := hBpos C hC B hB hsub hC0; omega⟩
    have hle := hσmonoPt C hC B hB hsub x j' ⟨k C - 1, by omega⟩ (by
      show j'.val ≤ k C - 1
      have h1 := j'.isLt
      omega)
    have hj'v : (σfun C hC B hB hsub j').val = k B - 1 := congrArg Fin.val hj'
    have hle2 : (σfun C hC B hB hsub j').val ≤
        (σfun C hC B hB hsub ⟨k C - 1, by omega⟩).val := hle
    omega
  -- Extended canonical families are monotone and bounded on a closed simplex.
  have hFextBnd : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) →
      Fext τ hτ i x ∈ Set.Icc (-C0) C0 := by
    intro τ hτ i x hx
    by_cases hi0 : i.val = 0
    · rw [hFext0 τ hτ i hi0 x]
      exact ⟨le_refl (-C0), by linarith [hC0nn]⟩
    by_cases hitop : i.val = k (cellOf τ hτ) + 1
    · rw [hFextTop τ hτ i hitop x]
      exact ⟨by linarith [hC0nn], le_refl C0⟩
    · rw [hFextMid τ hτ i hi0 hitop x]
      have hb := abs_le.mp (hM τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x hx)
      exact ⟨(neg_le_neg hC0M).trans hb.1, hb.2.trans hC0M⟩
  have hAextBnd : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) →
      Aext τ hτ i x ∈ Set.Icc (-C0) C0 := by
    intro τ hτ i x hx
    by_cases hi0 : i.val = 0
    · rw [hAext0 τ hτ i hi0 x]
      exact ⟨le_refl (-C0), by linarith [hC0nn]⟩
    by_cases hitop : i.val = k (cellOf τ hτ) + 1
    · rw [hAextTop τ hτ i hitop x]
      exact ⟨by linarith [hC0nn], le_refl C0⟩
    · rw [hAextMid τ hτ i hi0 hitop x]
      have hb : |aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x| ≤ M := by
        refine haffAbsHull (fun v hv => ?_) hx
        rw [haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hv)]
        exact hM τ hτ _ _ _ _ v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
      exact ⟨(neg_le_neg hC0M).trans (abs_le.mp hb).1, (abs_le.mp hb).2.trans hC0M⟩
  have hFextMono : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i j : Fin (k (cellOf τ hτ) + 2)), i.val ≤ j.val →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        Fext τ hτ i x ≤ Fext τ hτ j x := by
    intro τ hτ i j hij x hx
    by_cases hi0 : i.val = 0
    · rw [hFext0 τ hτ i hi0 x]
      exact (hFextBnd τ hτ j x hx).1
    by_cases hitop : i.val = k (cellOf τ hτ) + 1
    · have hjv : j.val = k (cellOf τ hτ) + 1 := by have h1 := j.isLt; omega
      rw [hFextTop τ hτ i hitop x, hFextTop τ hτ j hjv x]
    · have hjtop : j.val = k (cellOf τ hτ) + 1 ∨ j.val ≠ k (cellOf τ hτ) + 1 := Classical.em _
      rcases hjtop with hjt | hjt
      · rw [hFextTop τ hτ j hjt x, hFextMid τ hτ i hi0 hitop x]
        have hb := abs_le.mp (hM τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x hx)
        linarith [hb.2, hC0M]
      · have hj0 : j.val ≠ 0 := by omega
        rw [hFextMid τ hτ i hi0 hitop x, hFextMid τ hτ j hj0 hjt x]
        refine hFmonoτ τ hτ _ _ ?_ x hx
        show i.val - 1 ≤ j.val - 1
        omega
  have hAextMono : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i j : Fin (k (cellOf τ hτ) + 2)), i.val ≤ j.val →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        Aext τ hτ i x ≤ Aext τ hτ j x := by
    intro τ hτ i j hij x hx
    by_cases hi0 : i.val = 0
    · rw [hAext0 τ hτ i hi0 x]
      exact (hAextBnd τ hτ j x hx).1
    by_cases hitop : i.val = k (cellOf τ hτ) + 1
    · have hjv : j.val = k (cellOf τ hτ) + 1 := by have h1 := j.isLt; omega
      rw [hAextTop τ hτ i hitop x, hAextTop τ hτ j hjv x]
    · have hjtop : j.val = k (cellOf τ hτ) + 1 ∨ j.val ≠ k (cellOf τ hτ) + 1 := Classical.em _
      rcases hjtop with hjt | hjt
      · rw [hAextTop τ hτ j hjt x, hAextMid τ hτ i hi0 hitop x]
        have hb : |aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
            (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x| ≤ M := by
          refine haffAbsHull (fun v hv => ?_) hx
          rw [haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hv)]
          exact hM τ hτ _ _ _ _ v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
        linarith [(abs_le.mp hb).2, hC0M]
      · have hj0 : j.val ≠ 0 := by omega
        rw [hAextMid τ hτ i hi0 hitop x, hAextMid τ hτ j hj0 hjt x]
        refine haffMonoτ τ hτ _ _ ?_ x hx
        show i.val - 1 ≤ j.val - 1
        omega
  -- The maps `Φ` and `Ψ` are given by the vertInterp formula over any bracket.
  have hΦformula : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 →
      ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (l : Fin (k (cellOf τ hτ) + 1)),
      p.1 ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
      Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ p.1 ≤ p.2 →
      p.2 ≤ Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ p.1 →
      Φ p = vertInterp (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
        (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
        (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
        (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)) p := by
    intro p hp1 hp2 τ hτ l hx hl1 hl2
    obtain ⟨τ', hτ', l', hxτ', hl1', hl2', hΦeq⟩ := (hΦspec p).1 ⟨hp1, hp2⟩
    have hτeq : τ = τ' := (Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hτ' hτ hxτ' hx).symm
    subst hτeq
    rw [hΦeq]
    have huniq := hPLuniqGen τ hτ p.1 (Fext τ hτ) (fun i => ⇑(Aext τ hτ i))
      (fun i j hij => hAextStrict τ hτ p.1 hx i j hij) p.2
      ⟨l'.val, by have h1 := l'.isLt; omega⟩ ⟨l'.val + 1, by have h1 := l'.isLt; omega⟩
      ⟨l.val, by have h1 := l.isLt; omega⟩ ⟨l.val + 1, by have h1 := l.isLt; omega⟩
      ⟨by show l'.val ≤ l'.val + 1; omega, by show l'.val + 1 ≤ l'.val + 1; omega⟩
      ⟨by show l.val ≤ l.val + 1; omega, by show l.val + 1 ≤ l.val + 1; omega⟩
      ⟨hl1', hl2'⟩ ⟨hl1, hl2⟩
    exact huniq
  have hΨformula : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 →
      ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (l : Fin (k (cellOf τ hτ) + 1)),
      p.1 ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
      Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ p.1 ≤ p.2 →
      p.2 ≤ Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ p.1 →
      Ψ p = vertInterp (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
        (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩))
        (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
        (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩) p := by
    intro p hp1 hp2 τ hτ l hx hl1 hl2
    obtain ⟨τ', hτ', l', hxτ', hl1', hl2', hΨeq⟩ := (hΨspec p).1 ⟨hp1, hp2⟩
    have hτeq : τ = τ' := (Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hτ' hτ hxτ' hx).symm
    subst hτeq
    rw [hΨeq]
    have hp1K : p.1 ∈ K0.space := by rwa [hL0space] at hp1
    have huniq := hPLuniqGen τ hτ p.1 (fun i => ⇑(Aext τ hτ i)) (Fext τ hτ)
      (fun i j hij => hFextStrict τ hτ ⟨p.1, hp1K⟩ hx i j hij) p.2
      ⟨l'.val, by have h1 := l'.isLt; omega⟩ ⟨l'.val + 1, by have h1 := l'.isLt; omega⟩
      ⟨l.val, by have h1 := l.isLt; omega⟩ ⟨l.val + 1, by have h1 := l.isLt; omega⟩
      ⟨by show l'.val ≤ l'.val + 1; omega, by show l'.val + 1 ≤ l'.val + 1; omega⟩
      ⟨by show l.val ≤ l.val + 1; omega, by show l.val + 1 ≤ l.val + 1; omega⟩
      ⟨hl1', hl2'⟩ ⟨hl1, hl2⟩
    exact huniq
  have hΦfst : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 → (Φ p).1 = p.1 := by
    intro p hp1 hp2
    obtain ⟨τ, hτ, l, -, -, -, hΦeq⟩ := (hΦspec p).1 ⟨hp1, hp2⟩
    rw [hΦeq]
    exact vertInterp_fst _ _ _ _ _
  have hΨfst : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 → (Ψ p).1 = p.1 := by
    intro p hp1 hp2
    obtain ⟨τ, hτ, l, -, -, -, hΨeq⟩ := (hΨspec p).1 ⟨hp1, hp2⟩
    rw [hΨeq]
    exact vertInterp_fst _ _ _ _ _
  -- `Φ` and `Ψ` are mutual inverses on the box over the base complex.
  have hΨΦ : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 → Ψ (Φ p) = p := by
    intro p hp1 hp2
    obtain ⟨τ, hτhx, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hp1
    obtain ⟨hτ, hx⟩ := hτhx
    obtain ⟨l, hl1, hl2⟩ := hbracket (k (cellOf τ hτ)) (fun i => Aext τ hτ i p.1)
      (fun i j hij => hAextStrict τ hτ p.1 hx i j hij)
      (hAext0 τ hτ ⟨0, by omega⟩ rfl p.1)
      (hAextTop τ hτ ⟨k (cellOf τ hτ) + 1, by omega⟩ rfl p.1) p.2 hp2
    have hΦp := hΦformula p hp1 hp2 τ hτ l hx hl1 hl2
    have hbandA : p ∈ TauCeti.closedRegionBetween
        (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
        (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩))
        (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) :=
      TauCeti.mem_closedRegionBetween.mpr ⟨intrinsicInterior_subset hx, ⟨hl1, hl2⟩⟩
    have hbandF : Φ p ∈ TauCeti.closedRegionBetween
        (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
        (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
        (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) := by
      rw [hΦp]
      refine vertInterp_mem_closedRegionBetween (fun x hx2 => ?_)
        (fun x hx2 => hcollapseCanon τ hτ l x hx2) hbandA
      exact hFextMono τ hτ _ _ (Nat.le_succ l.val) x hx2
    have hbF := (TauCeti.mem_closedRegionBetween.mp hbandF).2
    have hbF' := hbF
    rw [hΦfst p hp1 hp2] at hbF'
    have hΦbox2 : (Φ p).2 ∈ Set.Icc (-C0) C0 :=
      ⟨(hFextBnd τ hτ _ p.1 (intrinsicInterior_subset hx)).1.trans hbF'.1,
       hbF'.2.trans (hFextBnd τ hτ _ p.1 (intrinsicInterior_subset hx)).2⟩
    have hΨΦp := hΨformula (Φ p) (by rw [hΦfst p hp1 hp2]; exact hp1) hΦbox2 τ hτ l
      (by rw [hΦfst p hp1 hp2]; exact hx) hbF.1 hbF.2
    rw [hΨΦp, hΦp]
    exact vertInterp_vertInterp (fun x hx2 => hFextMono τ hτ _ _ (Nat.le_succ l.val) x hx2)
      (fun x hx2 => hcollapseCanon τ hτ l x hx2) hbandA
  have hΦΨ : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 → Φ (Ψ p) = p := by
    intro p hp1 hp2
    obtain ⟨τ, hτhx, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hp1
    obtain ⟨hτ, hx⟩ := hτhx
    have hp1K : p.1 ∈ K0.space := by rwa [hL0space] at hp1
    obtain ⟨l, hl1, hl2⟩ := hbracket (k (cellOf τ hτ)) (fun i => Fext τ hτ i p.1)
      (fun i j hij => hFextStrict τ hτ ⟨p.1, hp1K⟩ hx i j hij)
      (hFext0 τ hτ ⟨0, by omega⟩ rfl p.1)
      (hFextTop τ hτ ⟨k (cellOf τ hτ) + 1, by omega⟩ rfl p.1) p.2 hp2
    have hΨp := hΨformula p hp1 hp2 τ hτ l hx hl1 hl2
    have hbandF : p ∈ TauCeti.closedRegionBetween
        (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
        (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
        (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) :=
      TauCeti.mem_closedRegionBetween.mpr ⟨intrinsicInterior_subset hx, ⟨hl1, hl2⟩⟩
    have hbandA : Ψ p ∈ TauCeti.closedRegionBetween
        (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
        (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩))
        (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) := by
      rw [hΨp]
      refine vertInterp_mem_closedRegionBetween (fun x hx2 => ?_)
        (fun x hx2 => (hcollapseCanon τ hτ l x hx2).symm) hbandF
      exact hAextMono τ hτ _ _ (Nat.le_succ l.val) x hx2
    have hbA := (TauCeti.mem_closedRegionBetween.mp hbandA).2
    have hbA' := hbA
    rw [hΨfst p hp1 hp2] at hbA'
    have hΨbox2 : (Ψ p).2 ∈ Set.Icc (-C0) C0 :=
      ⟨(hAextBnd τ hτ _ p.1 (intrinsicInterior_subset hx)).1.trans hbA'.1,
       hbA'.2.trans (hAextBnd τ hτ _ p.1 (intrinsicInterior_subset hx)).2⟩
    have hΦΨp := hΦformula (Ψ p) (by rw [hΨfst p hp1 hp2]; exact hp1) hΨbox2 τ hτ l
      (by rw [hΨfst p hp1 hp2]; exact hx) hbA.1 hbA.2
    rw [hΦΨp, hΨp]
    exact vertInterp_vertInterp (fun x hx2 => hAextMono τ hτ _ _ (Nat.le_succ l.val) x hx2)
      (fun x hx2 => (hcollapseCanon τ hτ l x hx2).symm) hbandF
  -- Successor extended heights are the canonical heights and interpolants.
  exact ⟨Φ, Ψ, hboundCell, hFcanon, haffCanon, hBpos, hσfirst, hσlastfirst,
    hFextBnd, hAextBnd, hFextMono, hAextMono, hΦformula, hΨformula, hΦfst,
    hΨfst, hΨΦ, hΦΨ⟩

end HodgeAtoms
