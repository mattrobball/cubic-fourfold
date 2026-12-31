module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import TauCeti.Geometry.Toric.Algebraic.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.chart_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.orthant_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.source_chart_fields
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.good_chart
import Mathlib.Topology.JacobsonSpace

/-!
# A morphism with the toric local squares of a subdivision realizes it
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Let `f` realize the subdivision `Δ` over `W` and let `Δ'` be a subdivision with regular fans.
Let `g : B ⟶ W` be a morphism such that over each open set with a smooth coordinate map for a cell
`c`, meeting only faces of `c`, on which `f` is the pullback of the toric morphism of `Δ` at `c`, the
morphism `g` is the pullback of the toric morphism of `Δ'` at `c`. Then `B` is smooth and `g` realizes
`Δ'`. -/
theorem RealizesSubdivision.of_coordinate_squares {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)] (Δ' : (ConeComplex.mk _ hK).Subdivision)
    (hΔ' : ∀ c, (Δ'.fan c).IsRegular) {B : Over 𝐒} (g : B ⟶ W)
    (h : ∀ (c : (ConeComplex.mk _ hK).Cell) (O : W.left.Opens),
      (∀ z ∈ O, ∀ d : (ConeComplex.mk _ hK).Cell, z ∈ toroidalBoundaryComplex.carrier d →
        (ConeComplex.mk _ hK).faceLE d c) →
      ∀ (b : O.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒)) (_ : Smooth b),
        b ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) = O.ι ≫ W.hom →
        (∀ (r : (ConeComplex.mk _ hK).rays c) (x : O.toScheme),
          b x ∈ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
            O.ι x ∈ toroidalBoundaryComplex.component r.1) →
        (∃ q, IsPullback (f.left ∣_ O) q b (Δ.toricMap c).left) →
        ∃ q, IsPullback (g.left ∣_ O) q b (Δ'.toricMap c).left) :
    Smooth B.hom ∧ ∃ (_ : IsIntegral B.left) (_ : IsSeparated B.hom)
      (_ : LocallyOfFiniteType B.hom) (_ : QuasiCompact B.hom),
        RealizesSubdivision W B U hK Δ' g := by
  have := hK.finite_ray
  obtain rfl : ‹∀ c, Fintype ((ConeComplex.mk _ hK).rays c)› = fun c => Fintype.ofFinite _ :=
    Subsingleton.elim _ _
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  have hSmoothW : Smooth W.hom := hf.nonsingular.2
  have hdata (p : {p : W.left // IsClosed ({p} : Set W.left)}) := hf.exists_good_chart p.1 p.2
  choose c η m e hc hdim hface htorus hcoord hfsq using hdata
  let b (p : {p : W.left // IsClosed ({p} : Set W.left)}) :
      (η p).chart.V.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays (c p); 𝐒) :=
    ((η p).chart.eta ≫ (e p).hom.left) ≫
      (fst (𝔸((ConeComplex.mk _ hK).rays (c p); 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin (m p))).X).left
  have hbs (p) : Smooth (b p) := (smooth_chart_coordinates (η p) (e p)).1
  have hb (p) : b p ≫ (𝔸((ConeComplex.mk _ hK).rays (c p); 𝐒) ↘ 𝐒) =
      (η p).chart.V.ι ≫ W.hom := (smooth_chart_coordinates (η p) (e p)).2
  have hcov : ⨆ p, (η p).chart.V = ⊤ := by
    have : JacobsonSpace W.left := LocallyOfFiniteType.jacobsonSpace W.hom
    by_contra hne
    obtain ⟨y, hyU, hy⟩ := nonempty_inter_closedPoints
      (Set.nonempty_compl.2 fun h => hne (TopologicalSpace.Opens.ext h))
      (⨆ p, (η p).chart.V).isOpen.isClosed_compl.isLocallyClosed
    exact hyU (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, (η ⟨y, hy⟩).chart.p_mem_V⟩)
  have hloc (p) := h (c p) (η p).chart.V (hface p) (b p) (hbs p) (hb p) (hcoord p)
    (hfsq p)
  obtain ⟨hint, hsmooth, hproper, hiso, hdense, hne⟩ :=
    properties_of_coordinate_squares (U := U) Δ' hΔ' (fun p => (η p).chart.V) hcov c b hb
      (fun p x => ((η p).torus_preimage x).trans (htorus p _)) g.left hloc
  have hBhom : g.left ≫ W.hom = B.hom := Over.w g
  rw [hBhom] at hsmooth
  have hsep : IsSeparated B.hom := by rw [← hBhom]; infer_instance
  have hft : LocallyOfFiniteType B.hom := inferInstance
  have hqc : QuasiCompact B.hom := by rw [← hBhom]; infer_instance
  have hsquare (p) := exists_isPullback_whiskerRight (hloc p).choose_spec
  refine ⟨hsmooth, hint, hsep, hft, hqc, hf.nonsingular, hf.smooth_component, hproper,
    exists_partialIso_of_isIso_restrict g U (U.isOpen.dense hne) hdense, hiso, ?_⟩
  intro p hp c' hc'
  obtain rfl : c' = c ⟨p, hp⟩ := toroidalBoundaryComplex.eq_of_mem_carrier hc' (hc ⟨p, hp⟩)
  exact ⟨η ⟨p, hp⟩, m ⟨p, hp⟩, hdim ⟨p, hp⟩, e ⟨p, hp⟩, htorus ⟨p, hp⟩, hcoord ⟨p, hp⟩,
    ⟨Over.isoMk (hsquare ⟨p, hp⟩).choose_spec.isoPullback
      (hsquare ⟨p, hp⟩).choose_spec.isoPullback_hom_fst⟩⟩

end HodgeAtoms
