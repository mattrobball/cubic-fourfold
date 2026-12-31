module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.source_chart_fields
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.orthant_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Local factorization over a common realization chart

At a closed point `p` of `W` in a cell `c`, the two realizations `f₁` and `f₂` have a common
chart neighbourhood `V` over which `f₁` factors through `f₂` by the map of pullback models
induced by the toric factorization at `c`. Over `V` the factorization is toroidal with
cartesian chart squares at closed points of the two sources.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The morphism of toric schemes of a subdivision of a fan by itself is an isomorphism. -/
private lemma isIso_toFanHom_self {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ : TauCeti.Toric.Fan i} (h : Φ.IsSubdivision Φ) :
    IsIso (h.toFanHom.algebraicMap.asOver 𝐒) := by
  have h1 : h.toFanHom.algebraicMap = 𝟙 _ :=
    (congrArg (fun k => k.algebraicMap) (TauCeti.Toric.Fan.IsSubdivision.toFanHom_refl Φ)).trans
      (TauCeti.Toric.FanHom.algebraicMap_id Φ)
  have h2 : h.toFanHom.algebraicMap.asOver 𝐒 = 𝟙 _ := Over.OverMorphism.ext h1
  rw [h2]
  infer_instance

/-- Local package for the factorization of one realization through another: a common chart
neighbourhood where the factorization exists (an isomorphism when `Δ₁ = Δ₂`), with cartesian
toroidal chart squares at closed points over that neighbourhood. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package"]
theorem realizationUnique_localPackage {W W₁ W₂ : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral W₁.left] [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom] [QuasiCompact W₁.hom]
    [IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    (U : W.left.Opens)
    (hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular)
    (Δ₁ Δ₂ : (ConeComplex.mk _ hK).Subdivision)
    (f₁ : W₁ ⟶ W) (f₂ : W₂ ⟶ W)
    (hf₁ : RealizesSubdivision W W₁ U hK Δ₁ f₁)
    (hf₂ : RealizesSubdivision W W₂ U hK Δ₂ f₂)
    (href : ∀ c, (Δ₁.fan c).IsSubdivision (Δ₂.fan c))
    (p : W.left) (hp : IsClosed ({p} : Set W.left))
    (c : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell)
    (hc : p ∈ toroidalBoundaryComplex.carrier c) :
    ∃ (V : W.left.Opens), p ∈ V ∧
      ∃ (gV : (f₁.left ⁻¹ᵁ V).toScheme ⟶ (f₂.left ⁻¹ᵁ V).toScheme),
        gV ≫ (f₂.left ∣_ V) = (f₁.left ∣_ V) ∧ (Δ₁ = Δ₂ → IsIso gV) ∧
        ∀ (x : W₁.left), IsClosed ({x} : Set W₁.left) → f₁.left.base x ∈ V →
        ∀ (y : W₂.left), IsClosed ({y} : Set W₂.left) → f₂.left.base y ∈ V →
          f₁.left.base x = f₂.left.base y →
          ∃ (ξ₁ : ToroidalChartAtPoint W₁ (f₁.left ⁻¹ᵁ U) x)
            (ξ₂ : ToroidalChartAtPoint W₂ (f₂.left ⁻¹ᵁ U) y)
            (τ : ξ₁.chart.X.X ⟶ ξ₂.chart.X.X)
            (h₁ : ξ₁.chart.V = f₁.left ⁻¹ᵁ V)
            (h₂ : ξ₂.chart.V = f₂.left ⁻¹ᵁ V),
            let gV' : ξ₁.chart.V.toScheme ⟶ ξ₂.chart.V.toScheme :=
              eqToHom (congrArg (fun O : W₁.left.Opens => O.toScheme) h₁) ≫ gV ≫
                eqToHom (congrArg (fun O : W₂.left.Opens => O.toScheme) h₂).symm
            ξ₁.chart.V.ι ≫ f₁.left = gV' ≫ ξ₂.chart.V.ι ≫ f₂.left ∧
            ξ₁.chart.eta ≫ τ.left = gV' ≫ ξ₂.chart.eta ∧
            @IsToricMorphism ξ₁.chart.X.toComplex ξ₂.chart.X.toComplex τ ∧
            IsPullback ξ₁.chart.eta gV' τ.left ξ₂.chart.eta := by
  have := hK.finite_ray
  let : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
  obtain ⟨η, m, -, e, htorus, hcoord, ⟨iso⟩⟩ := hf₁.exists_chart p hp c hc
  let Tm := (splitTorusOver 𝐒 (Fin m)).X
  have := η.chart.eta_etale
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  let a₀ : η.chart.V.toScheme ⟶ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗ Tm).left :=
    η.chart.eta ≫ e.hom.left
  have hetale₀ : Etale a₀ := inferInstanceAs (Etale (η.chart.eta ≫ e.hom.left))
  have ha₀ : a₀ ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗ Tm).hom =
      η.chart.V.ι ≫ W.hom :=
    (Category.assoc _ _ _).trans
      ((congrArg (η.chart.eta ≫ ·) (Over.w e.hom)).trans η.chart.eta_over_base)
  let b₀ : η.chart.V.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒) :=
    a₀ ≫ (fst (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) Tm).left
  have hsm : Smooth b₀ := smooth_comp_fst_of_etale a₀
  -- The chart of `f₁` also describes `f₂` near `p`.
  obtain ⟨V, hV, hpV, q₂, hq₂⟩ := hf₂.exists_isPullback hp hc η.chart.p_mem_V
    b₀ ((Category.assoc _ _ _).trans
      ((congrArg (a₀ ≫ ·) (Over.w (fst _ Tm))).trans ha₀)) hcoord
  let a : V.toScheme ⟶ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗ Tm).left :=
    W.left.homOfLE hV ≫ a₀
  have hetale : Etale a := inferInstanceAs (Etale (W.left.homOfLE hV ≫ a₀))
  have ha : a ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗ Tm).hom = V.ι ≫ W.hom := by
    refine (Category.assoc _ _ _).trans ((congrArg (W.left.homOfLE hV ≫ ·) ha₀).trans ?_)
    rw [Scheme.homOfLE_ι_assoc]
  have hU : ∀ x : V.toScheme, V.ι x ∈ U ↔ ∀ r, (a ≫ (fst _ Tm).left) x ∉
      (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
    intro x
    have h1 : η.chart.V.ι (W.left.homOfLE hV x) = V.ι x := by
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    rw [← h1]
    exact (η.torus_preimage _).trans (htorus _)
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, IsPullback (f₁.left ∣_ V) Q₁ a (Δ₁.toricMap c ▷ Tm).left :=
    ⟨_, isPullback_morphismRestrict_homOfLE hV (isPullback_of_overMk_iso _ _ _ iso)⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂, IsPullback (f₂.left ∣_ V) Q₂ a (Δ₂.toricMap c ▷ Tm).left :=
    exists_isPullback_whiskerRight (by rw [Category.assoc]; exact hq₂)
  let φ := (href c).toFanHom.algebraicMap.asOver 𝐒
  have hφ : (φ ▷ Tm).left ≫ (Δ₂.toricMap c ▷ Tm).left = (Δ₁.toricMap c ▷ Tm).left := by
    rw [← Over.comp_left, ← comp_whiskerRight, toFanHom_comp_toricMap]
  -- The factorization over `V` is the induced map of pullbacks.
  let gV : (f₁.left ⁻¹ᵁ V).toScheme ⟶ (f₂.left ⁻¹ᵁ V).toScheme :=
    hQ₂.lift (f₁.left ∣_ V) (Q₁ ≫ (φ ▷ Tm).left) (by rw [Category.assoc, hφ, hQ₁.w])
  have hg₁ : gV ≫ (f₂.left ∣_ V) = f₁.left ∣_ V := hQ₂.lift_fst _ _ _
  have hg₂ : gV ≫ Q₂ = Q₁ ≫ (φ ▷ Tm).left := hQ₂.lift_snd _ _ _
  have hsq : IsPullback Q₁ gV (φ ▷ Tm).left Q₂ :=
    IsPullback.of_bot (by rw [hg₁, hφ]; exact hQ₁.flip) hg₂.symm hQ₂.flip
  obtain ⟨Y₁, Y₂, θ₁, θ₂, τ, hY₁, hY₂, hτ, hθ⟩ := exists_toricModel Δ₁ Δ₂ c (href c) m
  obtain ⟨h11, h12, h13⟩ := sourceChart_fields ha hU hQ₁ θ₁ hY₁
  obtain ⟨h21, h22, h23⟩ := sourceChart_fields ha hU hQ₂ θ₂ hY₂
  have hθ' : θ₁.inv.left ≫ τ.left = (φ ▷ Tm).left ≫ θ₂.inv.left := by
    have : θ₁.inv ≫ τ = (φ ▷ Tm) ≫ θ₂.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact hθ
    exact congrArg (fun k => k.left) this
  refine ⟨V, hpV, gV, hg₁, ?_, ?_⟩
  · intro hΔ
    subst hΔ
    have := isIso_toFanHom_self (href c)
    have : IsIso (φ ▷ Tm).left := ((Over.forget _).mapIso (asIso (φ ▷ Tm))).isIso_hom
    exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _) hsq
      (MorphismProperty.isomorphisms.infer_property _)
  · intro x _ hx y _ hy _
    refine ⟨⟨⟨f₁.left ⁻¹ᵁ V, hx, Y₁, _, h11, h12⟩, h13⟩, ⟨⟨f₂.left ⁻¹ᵁ V, hy, Y₂, _, h21, h22⟩, h23⟩,
      τ, rfl, rfl, ?_⟩
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    refine ⟨?_, ?_, hτ, ?_⟩
    · rw [← morphismRestrict_ι, ← morphismRestrict_ι, ← Category.assoc, hg₁]
    · rw [Category.assoc, hθ', ← Category.assoc, ← hg₂, Category.assoc]
    · refine IsPullback.of_iso hsq (Iso.refl _) ((Over.forget _).mapIso θ₁.symm) (Iso.refl _)
        ((Over.forget _).mapIso θ₂.symm) ?_ ?_ ?_ ?_
      · exact (Category.id_comp _).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact hθ'.symm
      · exact (Category.id_comp _).symm

end HodgeAtoms
