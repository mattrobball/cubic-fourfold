module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.locally_irreducible
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity

/-!
# Neighbourhoods adapted to a cell of the boundary complex
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- When the complex has finitely many cells and rays, a cell is open in the intersection of its
components. -/
private theorem exists_isOpen_carrier {X : Type} [TopologicalSpace X] {U : Set X}
    [Finite (toroidalBoundaryComplex X U).Cell] [Finite (toroidalBoundaryComplex X U).Ray]
    (e : (toroidalBoundaryComplex X U).Cell) : ∃ M : Set X, IsOpen M ∧
      ∀ x : X, (∀ r ∈ (toroidalBoundaryComplex X U).rays e, x ∈ toroidalBoundaryComplex.component r) →
        (x ∈ M ↔ x ∈ toroidalBoundaryComplex.carrier e) := by
  let F₁ : Set X := ⋃ r ∈ {r | r ∉ (toroidalBoundaryComplex X U).rays e},
    (toroidalBoundaryComplex.component r : Set X)
  let F₂ : Set X := ⋃ d ∈ {d : (toroidalBoundaryComplex X U).Cell |
      d ≠ e ∧ (toroidalBoundaryComplex X U).rays d = (toroidalBoundaryComplex X U).rays e},
    closure (toroidalBoundaryComplex.carrier d)
  have hF₁ : IsClosed F₁ := Set.Finite.isClosed_biUnion (Set.toFinite _) fun r _ =>
    (toroidalBoundaryComplex.component r).isClosed
  have hF₂ : IsClosed F₂ := Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ => isClosed_closure
  refine ⟨(F₁ ∪ F₂)ᶜ, (hF₁.union hF₂).isOpen_compl, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨d, hd⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := U) x
    have hr : (toroidalBoundaryComplex X U).rays d = (toroidalBoundaryComplex X U).rays e := by
      ext r
      rw [toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hd r]
      refine ⟨fun h1 => ?_, hx r⟩
      by_contra hre
      exact h (Or.inl (Set.mem_iUnion₂.2 ⟨r, hre, h1⟩))
    by_cases hde : d = e
    · exact hde ▸ hd
    · exact (h (Or.inr (Set.mem_iUnion₂.2 ⟨d, ⟨hde, hr⟩, subset_closure hd⟩))).elim
  · rintro (h1 | h1)
    · obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.1 h1
      exact hr ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier e h r).2 hxr)
    · obtain ⟨d, ⟨hde, hr⟩, hxd⟩ := Set.mem_iUnion₂.1 h1
      refine hde (toroidalBoundaryComplex.eq_of_mem_carrier (x := x) ?_ h)
      rw [toroidalBoundaryComplex.carrier_eq_closure_inter_level d]
      refine ⟨hxd, fun r => ?_⟩
      rw [hr]
      exact (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier e h r).symm

/-- Let `p` be a point of a cell `c` of a regular boundary complex, with an open neighbourhood which
has a smooth morphism to the complex affine space on the rays of `c`, such that the
coordinate hyperplanes pull back to the boundary components of these rays. Then `p` has a
neighbourhood in which every point lies in a cell which is a face of `c`. -/
theorem exists_open_forall_faceLE {W : Over 𝐒} [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    {U : W.left.Opens} (hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular)
    {p : W.left} {c : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell}
    (hp : p ∈ toroidalBoundaryComplex.carrier c) {V : W.left.Opens} (hpV : p ∈ V)
    (b : V.toScheme ⟶ 𝔸((toroidalBoundaryComplex W.left (U : Set W.left)).rays c; 𝐒)) [Smooth b]
    (hcoord : ∀ (r : (toroidalBoundaryComplex W.left (U : Set W.left)).rays c) (x : V.toScheme),
      b x ∈ (𝔸((toroidalBoundaryComplex W.left (U : Set W.left)).rays c; 𝐒)).zeroLocus (U := ⊤)
        {AffineSpace.coord 𝐒 r} ↔ V.ι x ∈ toroidalBoundaryComplex.component r.1) :
    ∃ O : W.left.Opens, p ∈ O ∧ ∀ z ∈ O,
      ∀ d : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell,
        z ∈ toroidalBoundaryComplex.carrier d →
          (toroidalBoundaryComplex W.left (U : Set W.left)).faceLE d c := by
  have : NoetherianSpace W.left :=
    Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType W.hom
  obtain ⟨hfin, hfinr⟩ := toroidalBoundaryComplex_finite (U := (U : Set W.left)) U.isOpen
  obtain ⟨-, -, -, -, -, -, hface, -⟩ := PreConeComplex.isRegular_iff.1 hK
  let F : Set W.left := ⋃ d ∈ {d : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell |
    p ∉ closure (toroidalBoundaryComplex.carrier d)}, closure (toroidalBoundaryComplex.carrier d)
  have hF : IsClosed F := Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ => isClosed_closure
  refine ⟨⟨Fᶜ, hF.isOpen_compl⟩, fun h => ?_, fun z hz d hd => ?_⟩
  · obtain ⟨d, hd, hpd⟩ := Set.mem_iUnion₂.1 h
    exact hd hpd
  have hpd : p ∈ closure (toroidalBoundaryComplex.carrier d) := by
    by_contra h
    exact hz (Set.mem_iUnion₂.2 ⟨d, h, subset_closure hd⟩)
  have hsub : (toroidalBoundaryComplex W.left (U : Set W.left)).rays d ⊆
      (toroidalBoundaryComplex W.left (U : Set W.left)).rays c := fun r hr =>
    (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hp r).2
      (closure_minimal ((toroidalBoundaryComplex.mem_rays_iff d r).1 hr)
        (toroidalBoundaryComplex.component r).isClosed hpd)
  obtain ⟨d', ⟨hd'c, hrays⟩, -⟩ := hface c _ hsub
  have hpd' : p ∈ closure (toroidalBoundaryComplex.carrier d') :=
    (toroidalBoundaryComplex.faceLE_iff d' c).1 hd'c hp
  suffices h : d = d' by rwa [h]
  -- The common zero locus of the coordinates of `d` near `p` is irreducible.
  obtain ⟨D, j, hj, hDs, hDr⟩ := exists_smooth_coordinate_zeroLocus b
    {r : (toroidalBoundaryComplex W.left (U : Set W.left)).rays c |
      r.1 ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d}
  have hrange (v : V.toScheme) : v ∈ Set.range j ↔
      ∀ r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d,
        V.ι v ∈ toroidalBoundaryComplex.component r :=
    (hDr v).trans ⟨fun h r hr => (hcoord ⟨r, hsub hr⟩ v).1 (h ⟨r, hsub hr⟩ hr),
      fun h r hr => (hcoord r v).2 (h r.1 hr)⟩
  have : NoetherianSpace V.toScheme := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : NoetherianSpace D := j.isClosedEmbedding.isInducing.noetherianSpace
  obtain ⟨w₀, hw₀⟩ := (hrange ⟨p, hpV⟩).2 fun r hr =>
    (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hp r).1 (hsub hr)
  obtain ⟨Nset, hNsetOpen, hwNset, hNsetIrr⟩ :=
    Stacks.AlgebraicGeometry.exists_isOpen_isIrreducible_of_smooth
      (j ≫ b ≫ (𝔸((toroidalBoundaryComplex W.left (U : Set W.left)).rays c; 𝐒) ↘ 𝐒)) w₀
  let N : D.Opens := ⟨Nset, hNsetOpen⟩
  have hwN : w₀ ∈ N := hwNset
  have hN : IsIrreducible (N : Set D) := hNsetIrr
  have key (e : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell)
      (he : (toroidalBoundaryComplex W.left (U : Set W.left)).rays e =
        (toroidalBoundaryComplex W.left (U : Set W.left)).rays d)
      (hpe : p ∈ closure (toroidalBoundaryComplex.carrier e)) : ∃ M : Set D, IsOpen M ∧
        ((N : Set D) ∩ M).Nonempty ∧
          ∀ w ∈ M, V.ι (j w) ∈ toroidalBoundaryComplex.carrier e := by
    obtain ⟨M, hM, hMe⟩ := exists_isOpen_carrier e
    refine ⟨(fun w => V.ι (j w)) ⁻¹' M, hM.preimage (V.ι.continuous.comp j.continuous), ?_,
      fun w hw => (hMe _ fun r hr => (hrange (j w)).1 ⟨w, rfl⟩ r (he ▸ hr)).1 hw⟩
    obtain ⟨N', hN', hNN'⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.1 N.isOpen
    have hpN' : p ∈ V.ι '' N' := by
      refine ⟨⟨p, hpV⟩, ?_, rfl⟩
      rw [← hw₀]
      exact hNN'.ge hwN
    obtain ⟨y, ⟨v, hvN', rfl⟩, hye⟩ := mem_closure_iff.1 hpe _
      (V.ι.isOpenEmbedding.isOpenMap _ hN') hpN'
    have hv (r) (hr : r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays e) :
        V.ι v ∈ toroidalBoundaryComplex.component r :=
      (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier e hye r).1 hr
    obtain ⟨w, rfl⟩ := (hrange v).2 fun r hr => hv r (he.symm ▸ hr)
    exact ⟨w, hNN'.le hvN', (hMe _ hv).2 hye⟩
  obtain ⟨M, hM, hNM, hMd⟩ := key d rfl hpd
  obtain ⟨M', hM', hNM', hMd'⟩ := key d' hrays hpd'
  obtain ⟨w, -, hwM, hwM'⟩ := hN.isPreirreducible M M' hM hM' hNM hNM'
  exact toroidalBoundaryComplex.eq_of_mem_carrier (hMd w hwM) (hMd' w hwM')

end HodgeAtoms
