module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Geometry.Toric.Algebraic.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.zero_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import StacksFrontier.AlgebraicGeometry.RestrictIso
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Properties of a morphism which is locally a pullback of toric morphisms of a subdivision
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A set whose preimage is dense in each member of an open cover is dense. -/
private theorem dense_of_forall_preimage {X : Scheme.{0}} {ι : Type} {V : ι → X.Opens}
    (hV : ∀ x : X, ∃ i, x ∈ V i) {S : Set X} (h : ∀ i, Dense ((V i).ι ⁻¹' S)) : Dense S := by
  rw [dense_iff_inter_open]
  rintro N hN ⟨x, hx⟩
  obtain ⟨i, hi⟩ := hV x
  obtain ⟨y, hy, hyS⟩ := dense_iff_inter_open.1 (h i) ((V i).ι ⁻¹' N)
    (hN.preimage (V i).ι.continuous) ⟨⟨x, hi⟩, hx⟩
  exact ⟨_, hy, hyS⟩

/-- Suppose `W` is covered by open sets `V i` with smooth coordinate maps `b i` for cells `c i` of
the boundary complex, such that `V i ∩ U` is the locus where no coordinate vanishes. Let `f` be a
morphism to `W` which over each `V i` is the pullback along `b i` of the toric morphism at `c i` of a
subdivision with regular fans. Then the source of `f` is integral and smooth, `f` is proper and an
isomorphism over `U`, and the preimage of `U` is dense. -/
theorem properties_of_coordinate_squares {W : Over 𝐒} [IsIntegral W.left] {U : W.left.Opens}
    {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    (Δ : (ConeComplex.mk _ hK).Subdivision) [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)]
    (hΔ : ∀ c, (Δ.fan c).IsRegular) {ι : Type} (V : ι → W.left.Opens) (hV : ⨆ i, V i = ⊤)
    (c : ι → (ConeComplex.mk _ hK).Cell)
    (b : ∀ i, (V i).toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays (c i); 𝐒)) [∀ i, Smooth (b i)]
    (hb : ∀ i, b i ≫ (𝔸((ConeComplex.mk _ hK).rays (c i); 𝐒) ↘ 𝐒) = (V i).ι ≫ W.hom)
    (hU : ∀ (i) (x : (V i).toScheme), (V i).ι x ∈ U ↔ ∀ r, b i x ∉
      (𝔸((ConeComplex.mk _ hK).rays (c i); 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    {W' : Scheme.{0}} (f : W' ⟶ W.left)
    (hf : ∀ i, ∃ q, IsPullback (f ∣_ V i) q (b i) (Δ.toricMap (c i)).left) :
    IsIntegral W' ∧ Smooth (f ≫ W.hom) ∧ IsProper f ∧ IsIso (f ∣_ U) ∧
      Dense (f ⁻¹ᵁ U : Set W') ∧ (U : Set W.left).Nonempty := by
  have hcov (x : W.left) : ∃ i, x ∈ V i := by
    have : x ∈ ⨆ i, V i := hV ▸ TopologicalSpace.Opens.mem_top x
    exact TopologicalSpace.Opens.mem_iSup.1 this
  have hcov' (x : W') : ∃ i, x ∈ f ⁻¹ᵁ V i := hcov (f x)
  have hsmooth : Smooth (f ≫ W.hom) := by
    have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
    refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth.{0}) (fun i => f ⁻¹ᵁ V i) ?_ fun i => ?_
    · exact eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 (hcov' x)
    · have h1 : (f ⁻¹ᵁ V i).ι ≫ f ≫ W.hom = (f ∣_ V i) ≫ b i ≫
          (𝔸((ConeComplex.mk _ hK).rays (c i); 𝐒) ↘ 𝐒) := by
        rw [hb i, morphismRestrict_ι_assoc]
      rw [h1]
      exact smooth_piece Δ (c i) (hΔ (c i)) (hf i).choose_spec
  have hproper : IsProper f := IsZariskiLocalAtTarget.of_iSup_eq_top V hV fun i =>
    isProper_piece Δ (c i) (hf i).choose_spec
  have hiso : IsIso (f ∣_ U) := by
    refine Stacks.RestrictIso.isIso_morphismRestrict_of_iSup f U (fun i => V i ⊓ U) ?_ fun i => ?_
    · rw [← iSup_inf_eq, hV, top_inf_eq]
    · refine isIso_of_coord_ne_zero Δ (c i) (fun r x => ?_)
        (isPullback_morphismRestrict_homOfLE inf_le_left (hf i).choose_spec)
      rw [Scheme.Hom.comp_apply]
      refine (hU i _).1 ?_ r
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      exact x.2.2
  have hdense : Dense (f ⁻¹ᵁ U : Set W') := by
    refine dense_of_forall_preimage hcov' fun i => ?_
    refine (dense_piece_preimage Δ (c i) (hU i) (hf i).choose_spec).mono fun x hx => ?_
    have h2 : ((f ∣_ V i) ≫ (V i).ι) x ∈ U := hx
    rw [morphismRestrict_ι] at h2
    exact h2
  have hne : (U : Set W.left).Nonempty := by
    obtain ⟨x⟩ : Nonempty W.left := inferInstance
    obtain ⟨i, hi⟩ := hcov x
    have : Nonempty (V i).toScheme := ⟨⟨x, hi⟩⟩
    exact nonempty_inter_of_coordinate_map Δ (c i) (hU i)
  have hred : IsReduced W' := (f ≫ W.hom).isReduced_of_smooth
  have hirr : IrreducibleSpace W' := by
    have : Nonempty U.toScheme := ⟨⟨_, hne.some_mem⟩⟩
    have h1 : IrreducibleSpace (f ⁻¹ᵁ U).toScheme :=
      (inv (f ∣_ U)).homeomorph.surjective.irreducibleSpace (inv (f ∣_ U)).continuous
    have h2 : _root_.IsIrreducible (f ⁻¹ᵁ U : Set W') := by
      rw [← Scheme.Opens.range_ι]
      exact IrreducibleSpace.isIrreducible_univ _ |>.image _ (f ⁻¹ᵁ U).ι.continuous.continuousOn
        |> fun h => by rwa [Set.image_univ] at h
    have h3 := h2.closure
    rw [hdense.closure_eq] at h3
    exact (irreducibleSpace_def _).2 h3
  have hint : IsIntegral W' := isIntegral_of_irreducibleSpace_of_isReduced W'
  exact ⟨hint, hsmooth, hproper, hiso, hdense, hne⟩

/-- A morphism over the complex numbers which is an isomorphism over a dense open set with dense
preimage is birational. -/
theorem exists_partialIso_of_isIso_restrict {W W' : Over 𝐒} (f : W' ⟶ W) (U : W.left.Opens)
    (hU : Dense (U : Set W.left)) (hU' : Dense (f.left ⁻¹ᵁ U : Set W'.left))
    [IsReduced W'.left] [IsIso (f.left ∣_ U)] :
    ∃ i : Scheme.PartialIso W'.left W.left,
      i.IsOver W'.hom W.hom ∧ f.left.toRationalMap = i.toRationalMap := by
  let i : Scheme.PartialIso W'.left W.left :=
    ⟨f.left ⁻¹ᵁ U, hU', U, hU, asIso (f.left ∣_ U)⟩
  refine ⟨i, ?_, ?_⟩
  · show (f.left ∣_ U) ≫ U.ι ≫ W.hom = (f.left ⁻¹ᵁ U).ι ≫ W'.hom
    rw [morphismRestrict_ι_assoc, show f.left ≫ W.hom = W'.hom from Over.w f]
  · rw [Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨f.left ⁻¹ᵁ U, hU', by simp,
      by rw [Scheme.PartialIso.toPartialMap_domain], ?_⟩
    rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom,
      Scheme.Hom.toPartialMap_hom, Scheme.topIso_hom]
    show W'.left.homOfLE (show (f.left ⁻¹ᵁ U) ≤ (⊤ : W'.left.Opens) from le_top) ≫
        (⊤ : W'.left.Opens).ι ≫ f.left =
      W'.left.homOfLE le_rfl ≫ i.toPartialMap.hom
    rw [Scheme.homOfLE_ι_assoc]
    show (f.left ⁻¹ᵁ U).ι ≫ f.left =
      W'.left.homOfLE le_rfl ≫ ((f.left ∣_ U) ≫ U.ι)
    rw [Scheme.homOfLE_rfl, Category.id_comp, morphismRestrict_ι]

end HodgeAtoms
