module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import Hironaka.Scheme.Resolution.Defs
public import TauCeti.Geometry.Toric.Algebraic.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.chart_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.good_neighbourhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.pieces_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.smooth_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.standard_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.orthant_subdivision

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Let `U ⊆ W` be a toroidal embedding with `W` a complete nonsingular complex variety whose
reduced boundary `W \ U` is a simple normal crossings divisor, with component-identifying
toroidal charts `V → 𝔸^{rays c} × 𝔾ₘ^m` at closed points, and let `Δ` be a subdivision of the
boundary cone complex `K(W, U)` all of whose fans are regular (`TauCeti.Toric.Fan.IsRegular`).
Then there is a complete nonsingular complex variety `W'` with a proper toroidal birational
morphism `f : W' → W` realizing `Δ`, with `U' = f⁻¹(U)` mapped isomorphically onto `U`; the source
chart over `f⁻¹(V)` is the étale projection from the pullback of the toric subdivision morphism
of the whole fan times the identity of the complementary split torus, whose target toric variety
over `Spec ℂ` may be non-affine. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists"]
theorem realizationExists {W : Over 𝐒} [IsIntegral W.left] [IsProper W.hom]
    (U : W.left.Opens) (_hU : IsNonsingularToroidalEmbedding W U)
    (_hD : Scheme.IsSncDivisor (U : Set W.left)ᶜ)
    (hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular)
    (Δ : (ConeComplex.mk _ hK).Subdivision) (_hΔ : ∀ c, (Δ.fan c).IsRegular) :
    let K := ConeComplex.mk _ hK
    let model (c : K.Cell) (m : ℕ) :=
      𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X
    let coordinates (p : W.left) (c : K.Cell) (η : ToroidalChartAtPoint W U p)
        (m : ℕ) (e : η.chart.X.X ≅ model c m) : Prop :=
      topologicalKrullDim W.left = (Nat.card (K.rays c) + m : ℕ) ∧
      (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
        ∀ r, (e.hom ≫ fst _ _).left y ∉
          (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
      (∀ (r : K.rays c) (x : η.chart.V.toScheme),
        (e.hom ≫ fst _ _).left (η.chart.eta x) ∈
          (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1)
    (∀ (p : W.left), IsClosed ({p} : Set W.left) →
      ∀ c : K.Cell, p ∈ toroidalBoundaryComplex.carrier c →
      ∃ (η : ToroidalChartAtPoint W U p) (m : ℕ) (e : η.chart.X.X ≅ model c m),
        coordinates p c η m e) →
    ∃ (W' : Over 𝐒) (hIntegral : IsIntegral W'.left) (hProper : IsProper W'.hom)
      (f : W' ⟶ W),
      letI : IsIntegral W'.left := hIntegral
      letI : IsProper W'.hom := hProper
      let U' := f.left ⁻¹ᵁ U
      IsNonsingularToroidalEmbedding W' U' ∧ IsToroidalMorphism U' U f ∧
      RealizesSubdivision W W' U hK Δ f ∧
      ∀ (p : W.left), IsClosed ({p} : Set W.left) →
        ∀ c : K.Cell, p ∈ toroidalBoundaryComplex.carrier c →
        haveI : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
        letI : Fintype (K.rays c) := Fintype.ofFinite _
        ∃ (η : ToroidalChartAtPoint W U p) (m : ℕ) (e : η.chart.X.X ≅ model c m),
          coordinates p c η m e ∧
          ∀ x : W'.left, f.left x = p →
            ∃ (ξ : ToroidalChartAtPoint W' U' x) (hV : ξ.chart.V = f.left ⁻¹ᵁ η.chart.V)
              (e' : ξ.chart.X.X ≅ (Δ.fan c).algebraicRealization.asOver 𝐒 ⊗
                (splitTorusOver 𝐒 (Fin m)).X),
              let τ := e'.hom ≫ (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X) ≫ e.inv
              @IsToricMorphism ξ.chart.X.toComplex η.chart.X.toComplex τ ∧
              IsPullback ξ.chart.eta (f.left.resLE η.chart.V ξ.chart.V hV.le) τ.left η.chart.eta := by
  intro _K _model _coordinates H
  have hfin := hK.finite_ray
  have hSmoothW : Smooth W.hom := _hU.2
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  have hdata : ∀ p : {p : W.left // IsClosed ({p} : Set W.left)},
      ∃ (c : (ConeComplex.mk _ hK).Cell) (η : ToroidalChartAtPoint W U p.1) (m : ℕ)
        (e : η.chart.X.X ≅ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗
          (splitTorusOver 𝐒 (Fin m)).X) (Y : ToricVarietyOver 𝐒)
        (θ : Y.X ≅ (Δ.fan c).algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X),
        p.1 ∈ toroidalBoundaryComplex.carrier c ∧
        topologicalKrullDim W.left = (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ) ∧
        (∀ z ∈ η.chart.V, ∀ d : (ConeComplex.mk _ hK).Cell,
          z ∈ toroidalBoundaryComplex.carrier d → (ConeComplex.mk _ hK).faceLE d c) ∧
        (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
          ∀ r, (e.hom ≫ fst _ _).left y ∉
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
        (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
          (e.hom ≫ fst _ _).left (η.chart.eta x) ∈
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
          η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1) ∧
        (∀ y : Y.X.left, y ∈ Set.range Y.embedding.left ↔
          ∀ r, (Δ.toricMap c).left ((θ.hom ≫ fst _ _).left y) ∉
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
        @IsToricMorphism Y.toComplex η.chart.X.toComplex
          (θ.hom ≫ (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X) ≫ e.inv) := by
    rintro ⟨p, hp⟩
    obtain ⟨c, hc⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := (U : Set W.left)) p
    obtain ⟨η, m, e, hdim, h1, h2⟩ := H p hp c hc
    obtain ⟨hbs, -⟩ := smooth_chart_coordinates η e
    obtain ⟨O, hpO, hO⟩ := @exists_open_forall_faceLE W _ _ U hK p c hc _ η.chart.p_mem_V
      ((η.chart.eta ≫ e.hom.left) ≫
        (fst (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) hbs h2
    obtain ⟨η', e', Y, θ, hV, h1', h2', hY, ht⟩ := exists_standard_chart Δ η e h1 h2 hpO
    exact ⟨c, η', m, e', Y, θ, hc, hdim, fun z hz => hO z (hV hz), h1', h2', hY, ht⟩
  choose c η m e Y θ hc hdim hface htorus hcoord hY ht using hdata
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
  have hcomp (r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray) :
      Smooth (reducedClosedSubschemeι ⟨toroidalBoundaryComplex.component r,
        (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W.hom) := by
    refine smooth_component_of_coordinate_maps r fun z hz => ?_
    obtain ⟨p, hzp⟩ := TopologicalSpace.Opens.mem_iSup.1
      (hcov.ge (TopologicalSpace.Opens.mem_top z))
    obtain ⟨d, hd⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := (U : Set W.left)) z
    have h1 := (toroidalBoundaryComplex.mem_rays_iff d r).1
      ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hd r).2 hz)
    have hr : r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays (c p) :=
      (toroidalBoundaryComplex.mem_rays_iff _ r).2
        (((toroidalBoundaryComplex.faceLE_iff _ _).1 (hface p z hzp d hd)).trans
          (closure_minimal h1 (toroidalBoundaryComplex.component r).isClosed))
    exact ⟨_, hzp, (ConeComplex.mk _ hK).rays (c p), inferInstance, b p, hbs p, hr, hb p,
      hcoord p ⟨r, hr⟩⟩
  obtain ⟨W', f, hIntegral, hSmooth, hProperF, hIsoU, hDense', hNe, hloc⟩ :=
    exists_glued_of_coordinate_maps (U := U) Δ _hΔ (fun p => (η p).chart.V) hcov c b hb
      (fun p x => ((η p).torus_preimage x).trans (htorus p _)) hcoord hface
  have hProper : IsProper W'.hom := by
    rw [← Over.w f]
    infer_instance
  have hDenseU : Dense (U : Set W.left) := U.isOpen.dense hNe
  have hsquare (p) := exists_isPullback_whiskerRight (hloc p).choose_spec
  have hsource (p) (x : W'.left) (hx : f.left x = p.1) :=
    exists_source_chart Δ (η p) (e p) (htorus p) (θ p) (hY p) (ht p) (hsquare p).choose_spec hx
  have hTor' : IsToroidalEmbedding W' (f.left ⁻¹ᵁ U) := fun x hx => by
    have hp : IsClosed ({f.left x} : Set W.left) := by
      simpa using (Scheme.Hom.isClosedMap f.left) _ hx
    obtain ⟨ξ, -⟩ := hsource ⟨f.left x, hp⟩ x rfl
    exact ⟨ξ⟩
  let i : Scheme.PartialIso W'.left W.left :=
    ⟨f.left ⁻¹ᵁ U, hDense', U, hDenseU, asIso (f.left ∣_ U)⟩
  have hIsOver : i.IsOver W'.hom W.hom := by
    show (f.left ∣_ U) ≫ U.ι ≫ W.hom = (f.left ⁻¹ᵁ U).ι ≫ W'.hom
    rw [morphismRestrict_ι_assoc, show f.left ≫ W.hom = W'.hom from Over.w f]
  have hRatEq : f.left.toRationalMap = i.toRationalMap := by
    rw [Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨f.left ⁻¹ᵁ U, hDense', by simp,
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
  have hSquares : ∀ q : W.left, IsClosed ({q} : Set W.left) →
      ∀ p : W'.left, IsClosed ({p} : Set W'.left) → f.left.base p = q →
        ∃ c_q : ToroidalChartAtPoint W U q, ∃ c_p : ToroidalChartAtPoint W' (f.left ⁻¹ᵁ U) p,
          ∃ τ : c_p.chart.X.X ⟶ c_q.chart.X.X,
            ∃ f_restrict : c_p.chart.V.toScheme ⟶ c_q.chart.V.toScheme,
              (c_p.chart.V : Set W'.left) = f.left.base ⁻¹' (c_q.chart.V : Set W.left) ∧
                c_p.chart.V.ι ≫ f.left = f_restrict ≫ c_q.chart.V.ι ∧
                @IsToricMorphism c_p.chart.X.toComplex c_q.chart.X.toComplex τ ∧
                c_p.chart.eta ≫ τ.left = f_restrict ≫ c_q.chart.eta ∧
                IsPullback c_p.chart.eta f_restrict τ.left c_q.chart.eta := by
    intro q hq p hpclosed hfp
    obtain ⟨ξ, hV, e', hToric, hPull⟩ := hsource ⟨q, hq⟩ p hfp
    refine ⟨η ⟨q, hq⟩, ξ, e'.hom ≫ (Δ.toricMap _ ▷ (splitTorusOver 𝐒 (Fin _)).X) ≫ (e ⟨q, hq⟩).inv,
      f.left.resLE _ ξ.chart.V hV.le, ?_, ?_, hToric, hPull.w, hPull⟩
    · rw [hV]
      exact Scheme.Hom.coe_preimage f.left
    · exact (Scheme.Hom.resLE_comp_ι f.left hV.le).symm
  refine ⟨W', hIntegral, hProper, f, ⟨hTor', hSmooth⟩,
    ⟨hTor', _hU.1, hProperF, i, hIsOver, hRatEq, hSquares⟩,
    ⟨_hU, hcomp, hProperF,
      ⟨i, hIsOver, hRatEq⟩, hIsoU, ?_⟩, ?_⟩
  · intro p hp c' hc'
    obtain rfl : c' = c ⟨p, hp⟩ := toroidalBoundaryComplex.eq_of_mem_carrier hc' (hc ⟨p, hp⟩)
    exact ⟨η ⟨p, hp⟩, m ⟨p, hp⟩, hdim ⟨p, hp⟩, e ⟨p, hp⟩, htorus ⟨p, hp⟩, hcoord ⟨p, hp⟩,
      ⟨Over.isoMk (hsquare ⟨p, hp⟩).choose_spec.isoPullback
        (hsquare ⟨p, hp⟩).choose_spec.isoPullback_hom_fst⟩⟩
  · intro p hp c' hc'
    obtain rfl : c' = c ⟨p, hp⟩ := toroidalBoundaryComplex.eq_of_mem_carrier hc' (hc ⟨p, hp⟩)
    exact ⟨η ⟨p, hp⟩, m ⟨p, hp⟩, e ⟨p, hp⟩, ⟨hdim ⟨p, hp⟩, htorus ⟨p, hp⟩, hcoord ⟨p, hp⟩⟩,
      fun x hx => hsource ⟨p, hp⟩ x hx⟩

end HodgeAtoms
