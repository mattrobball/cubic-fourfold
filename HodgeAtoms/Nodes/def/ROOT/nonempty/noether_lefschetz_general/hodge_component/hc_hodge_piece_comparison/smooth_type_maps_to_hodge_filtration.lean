module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.native_bicomplex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.filtered_total
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.range_transport
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

/-!
# Closed smooth `(p, q)`-forms map into the `p`-th Hodge filtration

Under the canonical singular-to-holomorphic de Rham comparison isomorphism
`singularToDeRhamComparison`, every class represented by a closed smooth `(p, q)`-form lies in
HodgeConjecture's `p`-th Hodge filtration subspace `F^p H_dR^{p+q}(X)`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open ComplexShape (embeddingUpNatAdd embeddingUpNat embeddingUpIntGE)
open HomologicalComplex HomologicalComplex₂
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "Up" => ComplexShape.up ℕ

/-- A lift through the retained smooth total gives a lift through the holomorphic truncation. -/
private theorem nativeTotalWitness_mem_hodgeFiltration
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    (p : ℕ) (n : ℤ)
    (K : HomologicalComplex₂ (AnalyticAdditiveSheaf X) Up Up)
    (η : holomorphicDeRhamComplex X (TopologicalSpace.dim X.left) ⟶ K.X 0)
    (hη : η ≫ K.d 0 1 = 0) (hRows : ∀ a, QuasiIso (K.rowCoaugmentation η hη a))
    (ξ : DeRhamHypercohomology X n) :
    let e := embeddingUpIntGE (p : ℤ)
    let eNat := embeddingUpNatAdd p
    let L := rowsGE K p
    let F := filteredTotalInt K p
    let A := totalInt K
    let u := totalCoaugmentationInt K η hη
    (∀ (i : F ⟶ A),
      (∀ b j m (h : ComplexShape.π Up Up Up (b, j) = m)
        (hm : embeddingUpNat.f (eNat.f m) = e.f m),
        ∃ h' : ComplexShape.π Up Up Up (b, eNat.f j) = eNat.f m,
          L.ιTotal Up b j m h ≫ (extendXIso (L.total Up) e (i := m) rfl).inv ≫
              i.f (e.f m) ≫ ((K.total Up).extendXIso embeddingUpNat hm).hom =
            K.ιTotal Up b (eNat.f j) (eNat.f m) h') →
      ∃ ζ : ℍ^n(X; F), hypercohomologyMap X u n ξ = hypercohomologyMap X i n ζ) →
    ξ ∈ F^(p : ℤ) H_dR^n(X) := by
  intro e eNat L F A u hWitness
  obtain ⟨_, v, i, hu, hv, hSquare, _, hInclusion⟩ :=
    coaugmentedBicomplexFilteredTotal K η hη hRows p
  obtain ⟨ζ, hζ⟩ := hWitness i hInclusion
  exact @holomorphicDeRhamFilteredRangeTransport X _ _ (p : ℤ) n A F u v i hu hv hSquare ξ ζ hζ

/-- Under the canonical singular-to-holomorphic de Rham comparison, classes represented by closed
smooth forms of type `(p,q)` map into the `p`-th Hodge filtration `F^p H_dR^{p+q}(X)`. -/
@[blueprint "smooth_type_maps_to_hodge_filtration"]
theorem smoothType_maps_to_hodgeFiltration
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X)]
    (p q : ℕ) :
    ((HodgeAtoms.deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 p q).map
        (HodgeAtoms.singularToDeRhamComparison X (p + q)).toLinearMap ≤
    F^(p : ℤ) H_dR^((p + q : ℕ) : ℤ)(X) := by
  have hd := SmoothOfRelativeDimension.dim_eq (f := X.hom) d
  subst d
  intro x hx
  obtain ⟨ξ, hξ, rfl⟩ := Submodule.mem_map.mp hx
  let _ : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (TopologicalSpace.dim X.left) → ℂ)
      (ComplexPoint X)
  obtain ⟨K, α, η, hη, hObj, hVertical, hHorizontal, hAt, hChart, hRows⟩ :=
    nativeDolbeaultBicomplex X (TopologicalSpace.dim X.left)
  have hPeriod := smoothType_nativeTotalPeriod X p q K α η hη
    hObj hVertical hHorizontal hAt hChart hRows
  exact nativeTotalWitness_mem_hodgeFiltration X p ((p + q : ℕ) : ℤ) K η hη hRows
    (singularToDeRhamComparison X (p + q) ξ) (fun i hi => hPeriod i hi ξ hξ)

end HodgeAtoms
