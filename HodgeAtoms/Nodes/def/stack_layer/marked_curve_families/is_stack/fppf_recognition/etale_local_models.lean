module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.etale_local_scheme_of_smooth_sections
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.prestable_scheme_model_descent

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- The total space `X` over `T`, fppf-locally the total spaces of the marked families `F i`,
becomes a TauCeti pointed prestable family after pullback along an etale cover of `T`. -/
@[blueprint "marked_curve_family_fppf_recognition.etale_local_models"]
theorem markedCurveFamilyFppfRecognitionEtaleLocalModels {n : ℕ} {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (hXalg : IsAlgebraicSpace X)
    (π : X ⟶ yoneda.obj T) (s : Fin n → (yoneda.obj T ⟶ X))
    (hs : ∀ j, s j ≫ π = 𝟙 _) (F : ∀ i, MarkedCurveFamily (U i) n)
    (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i)))
    (ha_marking : ∀ i j, ((F i).marking j).hom ≫ a i = yoneda.map (f i) ≫ s j) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T, ∀ i : 𝒰.I₀,
      ∃ (P : PointedPrestableFamily (𝒰.X i) n)
        (e : pullback π (yoneda.map (𝒰.f i)) ≅ yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase = pullback.snd π (yoneda.map (𝒰.f i)) ∧
        ∀ j, yoneda.map (P.marking j) ≫ e.inv ≫ pullback.fst π (yoneda.map (𝒰.f i)) =
          yoneda.map (𝒰.f i) ≫ s j := by
  obtain ⟨𝒱, h𝒱⟩ := etale_local_scheme_of_smooth_sections f hcover X hXalg π F a ha
  refine ⟨𝒱, fun i => ?_⟩
  obtain ⟨Z, z, b, hb, -⟩ := h𝒱 i
  obtain ⟨hpre, σ, hσ, hdisj, hsm, hmark⟩ :=
    prestable_scheme_model_descent f hcover X π s hs F a ha ha_marking (𝒱.f i) z b hb
  have : PrestableFamily z := hpre
  let P : PointedPrestableFamily (𝒱.X i) n :=
    { total := Z
      toBase := z
      marking := σ
      marking_comp_toBase := hσ
      pairwise_disjoint_range := hdisj
      range_marking_subset_smoothLocus := hsm }
  refine ⟨P, hb.isoPullback.symm, hb.isoPullback_inv_snd, ?_⟩
  intro j
  change yoneda.map (σ j) ≫ hb.isoPullback.hom ≫ pullback.fst π (yoneda.map (𝒱.f i)) = _
  rw [hb.isoPullback_hom_fst]
  exact hmark j

end HodgeAtoms.Stack
