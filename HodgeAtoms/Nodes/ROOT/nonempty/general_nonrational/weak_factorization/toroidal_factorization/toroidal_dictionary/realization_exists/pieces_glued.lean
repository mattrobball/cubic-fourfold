module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Geometry.Toric.Algebraic.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.local_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.scheme_gluing.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.zero_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import StacksFrontier.AlgebraicGeometry.RestrictIso
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Gluing the pieces of a realization

Let `W` be covered by open sets with coordinate maps for cells of the boundary complex. The pieces
of a regular subdivision over these open sets glue to a proper morphism to `W`, which is an
isomorphism over `U`, with a smooth integral source.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Let `f : W' ⟶ W` be isomorphic to `p` over the open `V`, where `p` is a pullback of `π` along
`b`. Then the restriction of `f` to `V` is a pullback of `π` along `b`. -/
private theorem isPullback_morphismRestrict_of_iso {W W' P Z T : Scheme.{0}} {f : W' ⟶ W}
    {V : W.Opens} {p : P ⟶ V.toScheme} {q : P ⟶ Z} {b : V.toScheme ⟶ T} {π : Z ⟶ T}
    (h : IsPullback p q b π) (e : (f ⁻¹ᵁ V).toScheme ≅ P) (he : e.hom ≫ p ≫ V.ι = (f ⁻¹ᵁ V).ι ≫ f) :
    f ∣_ V = e.hom ≫ p ∧ IsPullback (f ∣_ V) (e.hom ≫ q) b π := by
  have h1 : f ∣_ V = e.hom ≫ p := by
    rw [← cancel_mono V.ι, morphismRestrict_ι, Category.assoc, he]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact h.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- Suppose `W` is covered by open sets `V i` with smooth coordinate maps `b i` for cells `c i` of
the boundary complex, such that the coordinate hyperplanes pull back to the boundary components,
`V i ∩ U` is the locus where no coordinate vanishes, and each point of `V i` lies in a cell which is
a face of `c i`. For each subdivision with regular fans there is a proper morphism `f` from
a smooth integral scheme to `W` which is an isomorphism over `U` and over each `V i` is the pullback
along `b i` of the toric morphism at `c i`. -/
theorem exists_glued_of_coordinate_maps {W : Over 𝐒} [IsIntegral W.left] {U : W.left.Opens}
    {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    (Δ : (ConeComplex.mk _ hK).Subdivision) [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)]
    (hΔ : ∀ c, (Δ.fan c).IsRegular) {ι : Type} (V : ι → W.left.Opens) (hV : ⨆ i, V i = ⊤)
    (c : ι → (ConeComplex.mk _ hK).Cell)
    (b : ∀ i, (V i).toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays (c i); 𝐒)) [∀ i, Smooth (b i)]
    (hb : ∀ i, b i ≫ (𝔸((ConeComplex.mk _ hK).rays (c i); 𝐒) ↘ 𝐒) = (V i).ι ≫ W.hom)
    (hU : ∀ (i) (x : (V i).toScheme), (V i).ι x ∈ U ↔ ∀ r, b i x ∉
      (𝔸((ConeComplex.mk _ hK).rays (c i); 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    (hcoord : ∀ (i) (r : (ConeComplex.mk _ hK).rays (c i)) (x : (V i).toScheme), b i x ∈
      (𝔸((ConeComplex.mk _ hK).rays (c i); 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        (V i).ι x ∈ toroidalBoundaryComplex.component r.1)
    (hface : ∀ i, ∀ z ∈ V i, ∀ d : (ConeComplex.mk _ hK).Cell,
      z ∈ toroidalBoundaryComplex.carrier d → (ConeComplex.mk _ hK).faceLE d (c i)) :
    ∃ (W' : Over 𝐒) (f : W' ⟶ W), IsIntegral W'.left ∧ Smooth W'.hom ∧ IsProper f.left ∧
      IsIso (f.left ∣_ U) ∧ Dense (f.left ⁻¹ᵁ U : Set W'.left) ∧ (U : Set W.left).Nonempty ∧
      ∀ i, ∃ q, IsPullback (f.left ∣_ V i) q (b i) (Δ.toricMap (c i)).left := by
  let P (i : ι) : Scheme.{0} := pullback (b i) (Δ.toricMap (c i)).left
  let p (i : ι) : P i ⟶ (V i).toScheme := pullback.fst _ _
  have hP (i : ι) : IsPullback (p i) (pullback.snd _ _) (b i) (Δ.toricMap (c i)).left :=
    IsPullback.of_hasPullback _ _
  have hcov (x : W.left) : ∃ i, x ∈ V i := by
    have : x ∈ ⨆ i, V i := hV ▸ TopologicalSpace.Opens.mem_top x
    exact TopologicalSpace.Opens.mem_iSup.1 this
  have hprop (i : ι) := isProper_piece Δ (c i) (hP i)
  have hsm (i : ι) := smooth_piece Δ (c i) (hΔ (c i)) (hP i)
  have hrays {d e : (ConeComplex.mk _ hK).Cell} (h : (ConeComplex.mk _ hK).faceLE d e) :
      (ConeComplex.mk _ hK).rays d ⊆ (ConeComplex.mk _ hK).rays e :=
    (PreConeComplex.isRegular_iff.1 hK).2.2.2.2.2.1 e d h
  obtain ⟨W', f, hf⟩ := exists_glued_of_locally_iso (U := U) V hV P (fun i => p i ≫ (V i).ι)
    (fun i => have := hprop i; inferInstance)
    (fun i => isReduced_piece Δ (c i) (hΔ (c i)) (hP i))
    (fun i => by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact (p i x).2)
    (fun i => mono_piece_restrict Δ (c i) (hU i) (hP i))
    (fun i => dense_piece_preimage Δ (c i) (hU i) (hP i))
    (fun i j x hx => by
      obtain ⟨d, hd⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := (U : Set W.left)) x
      have hi := hface i x hx.1 d hd
      have hj := hface j x hx.2 d hd
      exact exists_iso_of_coordinate_maps Δ hi hj (hrays hi) (hrays hj) (b i) (b j) (hb i) (hb j)
        (hcoord i) (hcoord j) (hP i) (hP j) hx.1 hx.2 hd)
  choose e he using hf
  have hres (i : ι) := isPullback_morphismRestrict_of_iso (hP i) (e i) (he i)
  obtain ⟨hint, hsmooth, hproper, hiso, hdense, hne⟩ :=
    properties_of_coordinate_squares Δ hΔ V hV c b hb hU f fun i => ⟨_, (hres i).2⟩
  exact ⟨Over.mk (f ≫ W.hom), Over.homMk f rfl, hint, hsmooth,
    hproper, hiso, hdense, hne, fun i => ⟨_, (hres i).2⟩⟩

end HodgeAtoms
