module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Geometry.Toric.Algebraic.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.smooth_fan
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.toric_map_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.zero_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.dense_torus_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.fan_scheme
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# The piece of a realization over one chart

Let `b` be a smooth morphism from an open subset `V` of `W` to the affine space with coordinates
the rays of a cell `c`, such that `V ∩ U` is the locus where no coordinate vanishes. The pullback
along `b` of the toric morphism of a regular subdivision at `c` is proper over `V`, smooth over the
complex numbers, an isomorphism over `V ∩ U`, and the preimage of `U` is dense.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell) [Fintype (K.rays c)]

/-- The fan of a subdivision over a cell has a cone. -/
private theorem nonempty_cones : Nonempty (Δ.fan c).cones := by
  obtain ⟨σ, hσ, -⟩ := (Δ.isSubdivision_affineSpace c).exists_mem_cone
    ((Fan.mem_affineSpace_cones _ _).2 (.refl _)) (zero_mem _)
  exact ⟨⟨σ, hσ⟩⟩

variable {X P : Scheme.{0}} {V U : X.Opens} {p : P ⟶ V.toScheme}
  {q : P ⟶ (Δ.fan c).algebraicRealization} {b : V.toScheme ⟶ 𝔸(K.rays c; 𝐒)} [Smooth b]

omit [Smooth b] in
/-- The piece over a chart is proper over the chart. -/
theorem isProper_piece (hq : IsPullback p q b (Δ.toricMap c).left) : IsProper p := by
  have := isProper_toricMap Δ c
  exact MorphismProperty.of_isPullback hq.flip this

/-- The piece over a chart is smooth over the complex numbers. -/
theorem smooth_piece (hΔ : (Δ.fan c).IsRegular) (hq : IsPullback p q b (Δ.toricMap c).left) :
    Smooth (p ≫ b ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒)) := by
  have h1 : Smooth q := MorphismProperty.of_isPullback hq inferInstance
  have h2 := smooth_algebraicRealizationStructureMap (Δ.fan c) hΔ
  have h3 : (Δ.toricMap c).left ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒) =
      (Δ.fan c).algebraicRealizationStructureMap := Over.w (Δ.toricMap c)
  have h4 : p ≫ b ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒) = q ≫ (Δ.fan c).algebraicRealizationStructureMap := by
    refine Eq.trans ?_ (congrArg (q ≫ ·) h3)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒)) hq.w).trans (Category.assoc _ _ _))
  rw [h4]
  exact MorphismProperty.comp_mem @Smooth _ _ h1 h2

/-- The piece over a chart is reduced. -/
theorem isReduced_piece (hΔ : (Δ.fan c).IsRegular) (hq : IsPullback p q b (Δ.toricMap c).left) :
    IsReduced P :=
  have := smooth_piece Δ c hΔ hq
  (p ≫ b ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒)).isReduced_of_smooth

omit [Smooth b] in
/-- The piece over a chart is an isomorphism over the part of the chart in `U`. -/
theorem isIso_piece_restrict
    (hU : ∀ x : V.toScheme, V.ι x ∈ U ↔
      ∀ r, b x ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    (hq : IsPullback p q b (Δ.toricMap c).left) : IsIso ((p ≫ V.ι) ∣_ (V ⊓ U)) :=
  isIso_restrict_of_coord_ne_zero Δ c inf_le_left (fun r x hx => (hU x).1 hx.2 r) hq

omit [Smooth b] in
/-- The piece over a chart is a monomorphism over `U`. -/
theorem mono_piece_restrict
    (hU : ∀ x : V.toScheme, V.ι x ∈ U ↔
      ∀ r, b x ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    (hq : IsPullback p q b (Δ.toricMap c).left) : Mono ((p ≫ V.ι) ∣_ U) := by
  have h1 := isIso_piece_restrict Δ c hU hq
  have h2 : (p ≫ V.ι) ⁻¹ᵁ U = (p ≫ V.ι) ⁻¹ᵁ (V ⊓ U) := by
    ext x
    exact ⟨fun hx => ⟨by rw [Scheme.Hom.comp_apply]; exact (p x).2, hx⟩, fun hx => hx.2⟩
  have h3 : Mono (((p ≫ V.ι) ⁻¹ᵁ (V ⊓ U)).ι ≫ p ≫ V.ι) := by
    rw [← morphismRestrict_ι]
    infer_instance
  rw [← h2] at h3
  exact mono_of_mono_fac (morphismRestrict_ι (p ≫ V.ι) U)

/-- The preimage of `U` in the piece over a chart is dense. -/
theorem dense_piece_preimage
    (hU : ∀ x : V.toScheme, V.ι x ∈ U ↔
      ∀ r, b x ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    (hq : IsPullback p q b (Δ.toricMap c).left) : Dense ((p ≫ V.ι) ⁻¹ᵁ U : Set P) := by
  have h1 : Smooth q := MorphismProperty.of_isPullback hq inferInstance
  have hne := nonempty_cones Δ c
  refine ((denseRange_denseTorusι (Δ.fan c) hne).preimage q.isOpenMap).mono fun x hx => ?_
  have h2 := (toricMap_denseTorus_iff Δ c hne (q x)).1 hx
  change (p ≫ V.ι) x ∈ U
  rw [Scheme.Hom.comp_apply, hU]
  intro r hr
  have e : b (p x) = (Δ.toricMap c).left (q x) :=
    (Scheme.Hom.comp_apply p b x).symm.trans ((congrArg (fun k : P ⟶ 𝔸(K.rays c; 𝐒) => k x) hq.w).trans
      (Scheme.Hom.comp_apply q (Δ.toricMap c).left x))
  exact h2 r ((congrArg (· ∈ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) e).mp hr)

include Δ in
/-- A nonempty chart meets `U`. -/
theorem nonempty_inter_of_coordinate_map [Nonempty V.toScheme]
    (hU : ∀ x : V.toScheme, V.ι x ∈ U ↔
      ∀ r, b x ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) :
    (U : Set X).Nonempty := by
  let D : Set 𝔸(K.rays c; 𝐒) :=
    ⋂ r, ((𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})ᶜ
  have hD : IsOpen D := isOpen_iInter_of_finite fun r => (Scheme.zeroLocus_isClosed _ _).isOpen_compl
  have hne := nonempty_cones Δ c
  have hDn : D.Nonempty := by
    obtain ⟨y⟩ : Nonempty (Δ.fan c).denseTorus := inferInstance
    exact ⟨(Δ.toricMap c).left ((Δ.fan c).denseTorusι hne y), Set.mem_iInter.2
      ((toricMap_denseTorus_iff Δ c hne _).1 ⟨y, rfl⟩)⟩
  have : IrreducibleSpace 𝔸(K.rays c; 𝐒) :=
    (AffineSpace.SpecIso (K.rays c) (.of ℂ)).inv.homeomorph.surjective.irreducibleSpace
      (AffineSpace.SpecIso (K.rays c) (.of ℂ)).inv.continuous
  obtain ⟨x, hx⟩ := ((hD.dense hDn).preimage b.isOpenMap).nonempty
  exact ⟨V.ι x, (hU x).2 fun r => Set.mem_iInter.1 hx r⟩

end HodgeAtoms
