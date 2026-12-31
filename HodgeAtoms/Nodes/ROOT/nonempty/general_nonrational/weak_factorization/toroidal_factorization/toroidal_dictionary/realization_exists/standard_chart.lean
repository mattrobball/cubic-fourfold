module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.orthant_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.source_chart_fields
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart

/-!
# Standard charts for a realization

A toroidal chart with coordinates for a cell can be shrunk and given a target whose torus structure
matches the toric morphism of a subdivision; the source of a realization then has charts for which
the realization is this toric morphism.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {K : ConeComplex.{0}} (Δ : K.Subdivision) {c : K.Cell} {W : Over 𝐒} [IsIntegral W.left]
  [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] {U : W.left.Opens} {m : ℕ}

/-- A toroidal chart at `p` with coordinates for the cell `c` can be replaced by one with smaller
domain inside a given neighbourhood of `p`, with the same coordinate loci, for which the toric
morphism of `Δ` at `c` times the split torus is a toric morphism to the target of the chart. -/
theorem exists_standard_chart [∀ c, Fintype (K.rays c)] {p : W.left}
    (η : ToroidalChartAtPoint W U p)
    (e : η.chart.X.X ≅ 𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X)
    (htorus : ∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
      ∀ r, (e.hom ≫ fst _ _).left y ∉
        (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    {S : K.rays c → Set W.left}
    (hS : ∀ (r : K.rays c) (x : η.chart.V.toScheme), (e.hom ≫ fst _ _).left (η.chart.eta x) ∈
      (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔ η.chart.V.ι x ∈ S r)
    {O : W.left.Opens} (hO : p ∈ O) :
    ∃ (η' : ToroidalChartAtPoint W U p)
      (e' : η'.chart.X.X ≅ 𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X)
      (Y : ToricVarietyOver 𝐒)
      (θ : Y.X ≅ (Δ.fan c).algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X),
      η'.chart.V ≤ O ∧
      (∀ y : η'.chart.X.X.left, y ∈ Set.range η'.chart.X.embedding.left ↔
        ∀ r, (e'.hom ≫ fst _ _).left y ∉
          (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
      (∀ (r : K.rays c) (x : η'.chart.V.toScheme), (e'.hom ≫ fst _ _).left (η'.chart.eta x) ∈
        (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔ η'.chart.V.ι x ∈ S r) ∧
      (∀ y : Y.X.left, y ∈ Set.range Y.embedding.left ↔
        ∀ r, (Δ.toricMap c).left ((θ.hom ≫ fst _ _).left y) ∉
          (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
      @IsToricMorphism Y.toComplex η'.chart.X.toComplex
        (θ.hom ≫ (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X) ≫ e'.inv) := by
  obtain ⟨Γ, hΓ⟩ := exists_orthant_subdivision Δ
  obtain ⟨href, hiso⟩ := hΓ c
  obtain ⟨Y, Y₂, θ, θ₂, τ, hY, hY₂, hτ, hcomp⟩ := exists_toricModel Δ Γ c href m
  let e₂ : Y₂.X ≅ 𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X :=
    θ₂ ≪≫ asIso (Γ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X)
  have he₂ : e₂.hom ≫ fst _ _ = (θ₂.hom ≫ fst _ _) ≫ Γ.toricMap c := by
    simp only [e₂, Iso.trans_hom, asIso_hom, Category.assoc, whiskerRight_fst]
  have h1 (y : Y₂.X.left) : y ∈ Set.range Y₂.embedding.left ↔ ∀ r, (e₂.hom ≫ fst _ _).left y ∉
      (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} :=
    (hY₂ y).trans (forall_congr' fun r => iff_of_eq (congrArg
      (fun k : Y₂.X ⟶ 𝔸(K.rays c; 𝐒).asOver 𝐒 => k.left y ∉
        (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) he₂.symm))
  have hle : η.chart.V ⊓ O ≤ η.chart.V := inf_le_left
  let a : (η.chart.V ⊓ O).toScheme ⟶
      (𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left :=
    W.left.homOfLE hle ≫ η.chart.eta ≫ e.hom.left
  let η₂ : (η.chart.V ⊓ O).toScheme ⟶ Y₂.X.left := a ≫ e₂.inv.left
  have h2 : η₂ ≫ e₂.hom.left = a :=
    (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (congrArg (fun k => k.left) e₂.inv_hom_id)).trans
      (Category.comp_id a))
  have h3 : η₂ ≫ (e₂.hom ≫ fst _ _).left =
      W.left.homOfLE hle ≫ η.chart.eta ≫ (e.hom ≫ fst _ _).left := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (fst (𝔸(K.rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) h2).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (W.left.homOfLE hle ≫ ·) (Category.assoc _ _ _))
  have hfst (x : (η.chart.V ⊓ O).toScheme) : (e₂.hom ≫ fst _ _).left (η₂ x) =
      (e.hom ≫ fst _ _).left (η.chart.eta (W.left.homOfLE hle x)) :=
    congrArg (fun k : (η.chart.V ⊓ O).toScheme ⟶ 𝔸(K.rays c; 𝐒) => k x) h3
  have hι (x : (η.chart.V ⊓ O).toScheme) :
      η.chart.V.ι (W.left.homOfLE hle x) = (η.chart.V ⊓ O).ι x := by
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  have hover : η₂ ≫ Y₂.X.hom = (η.chart.V ⊓ O).ι ≫ W.hom := by
    have h4 : e.hom.left ≫ (𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom =
        η.chart.X.X.hom := Over.w e.hom
    refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (Over.w e₂.inv)).trans ?_)
    simp only [a, Category.assoc]
    rw [h4, η.chart.eta_over_base, Scheme.homOfLE_ι_assoc]
  have hetale : Etale η₂ := by
    have := η.chart.eta_etale
    have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
    have : IsIso e₂.inv.left := ((Over.forget _).mapIso e₂).isIso_inv
    infer_instance
  have hτ' : θ.hom ≫ (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X) ≫ e₂.inv = τ := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    change _ = τ ≫ θ₂.hom ≫ (Γ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X)
    rw [← Category.assoc, hcomp, Category.assoc, ← comp_whiskerRight, toFanHom_comp_toricMap]
  refine ⟨⟨⟨η.chart.V ⊓ O, ⟨η.chart.p_mem_V, hO⟩, Y₂, η₂, hover, hetale⟩, fun x => ?_⟩, e₂, Y, θ,
    inf_le_right, h1, fun r x => ?_, hY, ?_⟩
  · refine (iff_of_eq (congrArg (· ∈ U) (hι x))).symm.trans ((η.torus_preimage _).trans
      ((htorus _).trans (Iff.trans (forall_congr' fun r => ?_) (h1 _).symm)))
    exact iff_of_eq (congrArg (· ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
      (hfst x).symm)
  · refine (iff_of_eq (congrArg (· ∈ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
      (hfst x))).trans ((hS r _).trans (iff_of_eq (congrArg (· ∈ S r) (hι x))))
  · exact hτ'.symm ▸ hτ

/-- Let `f : W' ⟶ W` be, over the domain of a toroidal chart with coordinates for `c`, the pullback
of the toric morphism of `Δ` at `c` along the coordinates. If the toric morphism times the split
torus is toric for a toric structure on its source and the target of the chart, then at each point
over `p` there is a toroidal chart of `W'` for which `f` is the pullback of this toric morphism. -/
theorem exists_source_chart [Fintype (K.rays c)] {W' : Over 𝐒} [IsIntegral W'.left]
    [IsSeparated W'.hom] [LocallyOfFiniteType W'.hom] [QuasiCompact W'.hom] {f : W' ⟶ W}
    {p : W.left} (η : ToroidalChartAtPoint W U p)
    (e : η.chart.X.X ≅ 𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X)
    (htorus : ∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
      ∀ r, (e.hom ≫ fst _ _).left y ∉
        (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    {Y : ToricVarietyOver 𝐒}
    (θ : Y.X ≅ (Δ.fan c).algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X)
    (hY : ∀ y : Y.X.left, y ∈ Set.range Y.embedding.left ↔
      ∀ r, (Δ.toricMap c).left ((θ.hom ≫ fst _ _).left y) ∉
        (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    (htoric : @IsToricMorphism Y.toComplex η.chart.X.toComplex
      (θ.hom ≫ (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X) ≫ e.inv))
    {q : (f.left ⁻¹ᵁ η.chart.V).toScheme ⟶
      ((Δ.fan c).algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left}
    (hq : IsPullback (f.left ∣_ η.chart.V) q (η.chart.eta ≫ e.hom.left)
      (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left)
    {x : W'.left} (hx : f.left x = p) :
    ∃ (ξ : ToroidalChartAtPoint W' (f.left ⁻¹ᵁ U) x) (hV : ξ.chart.V = f.left ⁻¹ᵁ η.chart.V)
      (e' : ξ.chart.X.X ≅ (Δ.fan c).algebraicRealization.asOver 𝐒 ⊗
        (splitTorusOver 𝐒 (Fin m)).X),
      @IsToricMorphism ξ.chart.X.toComplex η.chart.X.toComplex
        (e'.hom ≫ (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X) ≫ e.inv) ∧
      IsPullback ξ.chart.eta (f.left.resLE η.chart.V ξ.chart.V hV.le)
        (e'.hom ≫ (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X) ≫ e.inv).left η.chart.eta := by
  subst hx
  have := η.chart.eta_etale
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  have he : Etale (η.chart.eta ≫ e.hom.left) := inferInstance
  obtain ⟨h1, h2, h3⟩ := sourceChart_fields (U := U)
    (by rw [Category.assoc, Over.w e.hom, η.chart.eta_over_base])
    (fun z => (η.torus_preimage z).trans (htorus _)) hq θ hY
  refine ⟨⟨⟨f.left ⁻¹ᵁ η.chart.V, η.chart.p_mem_V, Y, _, h1, h2⟩, h3⟩, rfl, θ, htoric, ?_⟩
  have h4 : θ.inv.left ≫ θ.hom.left = 𝟙 _ := congrArg (fun k => k.left) θ.inv_hom_id
  have h5 : e.hom.left ≫ e.inv.left = 𝟙 _ := congrArg (fun k => k.left) e.hom_inv_id
  have h6 : f.left.resLE η.chart.V (f.left ⁻¹ᵁ η.chart.V) le_rfl = f.left ∣_ η.chart.V :=
    Scheme.Hom.resLE_eq_morphismRestrict f.left
  change IsPullback (q ≫ θ.inv.left) (f.left.resLE η.chart.V (f.left ⁻¹ᵁ η.chart.V) le_rfl)
    (θ.hom.left ≫ (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left ≫ e.inv.left) η.chart.eta
  rw [h6]
  refine IsPullback.of_iso hq.flip (Iso.refl _) ((Over.forget 𝐒).mapIso θ.symm) (Iso.refl _)
    ((Over.forget 𝐒).mapIso e.symm) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine Eq.symm ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫
      ((Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left ≫ e.inv.left)) h4).trans
        (Category.id_comp _)))
  · exact (Category.assoc _ _ _).trans ((congrArg (η.chart.eta ≫ ·) h5).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

end HodgeAtoms
