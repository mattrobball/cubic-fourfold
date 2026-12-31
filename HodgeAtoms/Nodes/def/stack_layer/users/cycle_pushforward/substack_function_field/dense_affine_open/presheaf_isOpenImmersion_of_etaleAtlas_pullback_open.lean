module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.fppf_single_cover_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.exists_common_field_of_eq_pt

/-!
# Representable open immersions detected on an étale atlas

If `F : Scheme.{u}ᵒᵖ ⥤ Type u` is an fppf sheaf with a representably étale and surjective atlas
`a₀ : yoneda.obj U₀ ⟶ F`, then any morphism `a : yoneda.obj U ⟶ F` whose pullback projection
`ha₀_et.rep.fst' a : hr₀.pullback a ⟶ U₀` is an open immersion is itself representably an open
immersion (`MorphismProperty.presheaf @IsOpenImmersion a`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private theorem mono_of_etaleAtlas_pullback_open
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (U : Scheme.{u}) (a : yoneda.obj U ⟶ F)
    (hp₁_open : IsOpenImmersion (ha₀_et.rep.fst' a)) :
    Mono a := by
  let hr₀ := ha₀_et.rep
  let W₀ := hr₀.pullback a
  let p₁ : W₀ ⟶ U₀ := hr₀.fst' a
  let p₂ : W₀ ⟶ U := hr₀.snd a
  have : Etale p₂ := ha₀_et.property_snd a
  have : Surjective p₂ := ha₀_surj.property_snd a
  have : ∀ T, Mono (a.app T) := fun T => by
    rw [CategoryTheory.mono_iff_injective]
    intro f₁ f₂ hf
    have hfy : yoneda.map f₁ ≫ a = yoneda.map f₂ ≫ a := by
      apply yonedaEquiv.injective
      simpa [yonedaEquiv] using hf
    let T' := pullback f₁ p₂
    let qT : T' ⟶ T.unop := pullback.fst f₁ p₂
    let g₁ : T' ⟶ W₀ := pullback.snd f₁ p₂
    have : Etale qT := inferInstance
    have : Surjective qT := inferInstance
    have hcomm : yoneda.map (g₁ ≫ p₁) ≫ a₀ = yoneda.map (qT ≫ f₂) ≫ a := by
      calc yoneda.map (g₁ ≫ p₁) ≫ a₀
          = yoneda.map g₁ ≫ yoneda.map p₁ ≫ a₀ := by rw [yoneda.map_comp, Category.assoc]
        _ = yoneda.map g₁ ≫ yoneda.map p₂ ≫ a := by rw [(hr₀.isPullback' a).w]
        _ = yoneda.map (qT ≫ f₁) ≫ a := by
            rw [← Category.assoc, ← yoneda.map_comp, ← pullback.condition, yoneda.map_comp,
              Category.assoc]
        _ = yoneda.map (qT ≫ f₂) ≫ a := by
            rw [yoneda.map_comp, Category.assoc, hfy, ← Category.assoc, ← yoneda.map_comp]
    let g₂ : T' ⟶ W₀ := hr₀.lift' (g₁ ≫ p₁) (qT ≫ f₂) hcomm
    have hg_eq : g₂ = g₁ := (cancel_mono p₁).1 (hr₀.lift'_fst _ _ _)
    have hqf : qT ≫ f₁ = qT ≫ f₂ := by
      calc qT ≫ f₁ = g₁ ≫ p₂ := pullback.condition
        _ = g₂ ≫ p₂ := by rw [hg_eq]
        _ = qT ≫ f₂ := hr₀.lift'_snd _ _ _
    exact fppf_single_cover_separated (p := qT) inferInstance inferInstance inferInstance
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj U)) hqf
  exact NatTrans.mono_of_mono_app a

private theorem preimage_open_saturated_of_etaleAtlas_pullback_open
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (U : Scheme.{u}) (a : yoneda.obj U ⟶ F)
    (hp₁_open : IsOpenImmersion (ha₀_et.rep.fst' a))
    (W : Scheme.{u}) (w : yoneda.obj W ⟶ F) :
    let hr₀ := ha₀_et.rep
    let qW : hr₀.pullback w ⟶ W := hr₀.snd w
    let rW : hr₀.pullback w ⟶ U₀ := hr₀.fst' w
    let O₀ : U₀.Opens := (hr₀.fst' a).opensRange
    have : Etale qW := ha₀_et.property_snd w
    let O_W : W.Opens := ⟨qW '' (rW ⁻¹' (O₀ : Set U₀)),
      qW.isOpenMap _ (rW.continuous.isOpen_preimage _ O₀.isOpen)⟩
    qW ⁻¹ᵁ O_W = rW ⁻¹ᵁ O₀ := by
  let hr₀ := ha₀_et.rep
  let W₀ := hr₀.pullback a
  let p₁ : W₀ ⟶ U₀ := hr₀.fst' a
  let p₂ : W₀ ⟶ U := hr₀.snd a
  let P_W := hr₀.pullback w
  let qW : P_W ⟶ W := hr₀.snd w
  let rW : P_W ⟶ U₀ := hr₀.fst' w
  have : Etale qW := ha₀_et.property_snd w
  let O₀ : U₀.Opens := p₁.opensRange
  let O_W : W.Opens := ⟨qW '' (rW ⁻¹' (O₀ : Set U₀)),
    qW.isOpenMap _ (rW.continuous.isOpen_preimage _ O₀.isOpen)⟩
  ext z₁
  constructor
  · rintro ⟨z₂, hz₂, hqeq⟩
    obtain ⟨Ω, instΩ, i₁, i₂, hcomm⟩ := exists_common_field_of_eq_pt qW qW z₁ z₂ hqeq.symm
    obtain ⟨w₀, hw₀⟩ := hz₂
    let j₂ : Spec (.of Ω) ⟶ W₀ :=
      IsOpenImmersion.lift p₁ (i₂ ≫ P_W.fromSpecResidueField z₂ ≫ rW) (by
        rintro _ ⟨t, rfl⟩
        have ht : t = Classical.arbitrary _ := Subsingleton.elim _ _
        subst ht
        simp only [Scheme.Hom.comp_apply]
        have hpt : (P_W.fromSpecResidueField z₂) (i₂ (Classical.arbitrary _)) = z₂ :=
          P_W.fromSpecResidueField_apply z₂ _
        rw [hpt, ← hw₀]
        exact ⟨w₀, rfl⟩)
    have hj₂ : j₂ ≫ p₁ = i₂ ≫ P_W.fromSpecResidueField z₂ ≫ rW :=
      IsOpenImmersion.lift_fac _ _ _
    have hF_eq : yoneda.map (i₁ ≫ P_W.fromSpecResidueField z₁ ≫ rW) ≫ a₀ =
        yoneda.map (j₂ ≫ p₂) ≫ a := by
      calc yoneda.map (i₁ ≫ P_W.fromSpecResidueField z₁ ≫ rW) ≫ a₀
          = yoneda.map (i₁ ≫ P_W.fromSpecResidueField z₁) ≫ yoneda.map rW ≫ a₀ := by
            rw [← Category.assoc, yoneda.map_comp, Category.assoc]
        _ = yoneda.map (i₁ ≫ P_W.fromSpecResidueField z₁) ≫ yoneda.map qW ≫ w := by
            rw [(hr₀.isPullback' w).w]
        _ = yoneda.map (i₂ ≫ P_W.fromSpecResidueField z₂) ≫ yoneda.map qW ≫ w := by
            rw [← Category.assoc, ← yoneda.map_comp, Category.assoc, hcomm, ← Category.assoc,
              yoneda.map_comp, Category.assoc]
        _ = yoneda.map (i₂ ≫ P_W.fromSpecResidueField z₂) ≫ yoneda.map rW ≫ a₀ := by
            rw [(hr₀.isPullback' w).w]
        _ = yoneda.map (j₂ ≫ p₁) ≫ a₀ := by
            rw [← Category.assoc, ← yoneda.map_comp, Category.assoc, ← hj₂]
        _ = yoneda.map (j₂ ≫ p₂) ≫ a := by
            rw [yoneda.map_comp, Category.assoc, (hr₀.isPullback' a).w, ← Category.assoc,
              ← yoneda.map_comp]
    let l₁ : Spec (.of Ω) ⟶ W₀ :=
      hr₀.lift' (i₁ ≫ P_W.fromSpecResidueField z₁ ≫ rW) (j₂ ≫ p₂) hF_eq
    refine ⟨l₁ (Classical.arbitrary _), ?_⟩
    have h1 := congrArg (fun m : Spec (.of Ω) ⟶ U₀ => m (Classical.arbitrary _))
      (hr₀.lift'_fst (i₁ ≫ P_W.fromSpecResidueField z₁ ≫ rW) (j₂ ≫ p₂) hF_eq)
    simp only [Scheme.Hom.comp_apply] at h1
    rw [h1, P_W.fromSpecResidueField_apply z₁ _]
  · intro hz₁
    exact ⟨z₁, hz₁, rfl⟩

private theorem exists_open_descended_hom
    (F : Scheme.{u}ᵒᵖ ⥤ Type u) (hF_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F)
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (U : Scheme.{u}) (a : yoneda.obj U ⟶ F)
    (hp₁_open : IsOpenImmersion (ha₀_et.rep.fst' a))
    (ha_mono : Mono a)
    (W : Scheme.{u}) (w : yoneda.obj W ⟶ F)
    (O_W : W.Opens)
    (hpre_eq : ha₀_et.rep.snd w ⁻¹ᵁ O_W = ha₀_et.rep.fst' w ⁻¹ᵁ (ha₀_et.rep.fst' a).opensRange) :
    ∃ u_W : (O_W : Scheme.{u}) ⟶ U, yoneda.map u_W ≫ a = yoneda.map O_W.ι ≫ w := by
  let hr₀ := ha₀_et.rep
  let W₀ := hr₀.pullback a
  let p₁ : W₀ ⟶ U₀ := hr₀.fst' a
  let p₂ : W₀ ⟶ U := hr₀.snd a
  let P_W := hr₀.pullback w
  let qW : P_W ⟶ W := hr₀.snd w
  let rW : P_W ⟶ U₀ := hr₀.fst' w
  have : Etale qW := ha₀_et.property_snd w
  have : Surjective qW := ha₀_surj.property_snd w
  let q' : ((qW ⁻¹ᵁ O_W : P_W.Opens) : Scheme.{u}) ⟶ (O_W : Scheme.{u}) :=
    qW.resLE O_W (qW ⁻¹ᵁ O_W) le_rfl
  have hq'_ι : q' ≫ O_W.ι = (qW ⁻¹ᵁ O_W).ι ≫ qW := Scheme.Hom.resLE_comp_ι qW le_rfl
  have hq'_comp_et : Etale (q' ≫ O_W.ι) := by
    rw [hq'_ι]
    infer_instance
  have : Etale q' := Etale.of_comp q' O_W.ι
  have : Surjective q' := ⟨fun y => by
    obtain ⟨z, hz⟩ := qW.surjective (O_W.ι y)
    let z' : ((qW ⁻¹ᵁ O_W : P_W.Opens) : Scheme.{u}) :=
      ⟨z, show qW z ∈ O_W by rw [hz]; exact y.2⟩
    refine ⟨z', O_W.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply q' O_W.ι, hq'_ι, Scheme.Hom.comp_apply]
    exact hz⟩
  let l_W : ((qW ⁻¹ᵁ O_W : P_W.Opens) : Scheme.{u}) ⟶ W₀ :=
    IsOpenImmersion.lift p₁ ((qW ⁻¹ᵁ O_W).ι ≫ rW) (by
      rintro _ ⟨z, rfl⟩
      have hz : (qW ⁻¹ᵁ O_W).ι z ∈ (qW ⁻¹ᵁ O_W : Set P_W) := z.2
      rw [congrArg SetLike.coe hpre_eq] at hz
      exact hz)
  have hl_W : l_W ≫ p₁ = (qW ⁻¹ᵁ O_W).ι ≫ rW := IsOpenImmersion.lift_fac _ _ _
  have hloc_comm : yoneda.map (l_W ≫ p₂) ≫ a = yoneda.map (q' ≫ O_W.ι) ≫ w := by
    calc yoneda.map (l_W ≫ p₂) ≫ a
        = yoneda.map l_W ≫ yoneda.map p₂ ≫ a := by rw [yoneda.map_comp, Category.assoc]
      _ = yoneda.map l_W ≫ yoneda.map p₁ ≫ a₀ := by rw [(hr₀.isPullback' a).w]
      _ = yoneda.map ((qW ⁻¹ᵁ O_W).ι ≫ rW) ≫ a₀ := by
          rw [← Category.assoc, ← yoneda.map_comp, hl_W]
      _ = yoneda.map (qW ⁻¹ᵁ O_W).ι ≫ yoneda.map qW ≫ w := by
          rw [yoneda.map_comp, Category.assoc, (hr₀.isPullback' w).w]
      _ = yoneda.map (q' ≫ O_W.ι) ≫ w := by
          rw [← Category.assoc, ← yoneda.map_comp, ← hq'_ι]
  have hU_sheaf : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj U) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj U)
  have hq'_sheafFor : Presieve.IsSheafFor (yoneda.obj U) (Presieve.singleton q') :=
    hU_sheaf.isSheafFor _ (Precoverage.generate_mem_toGrothendieck q'.singleton_mem_fppfPrecoverage)
  obtain ⟨u_W, hu_W, _⟩ := (Presieve.isSheafFor_singleton.mp hq'_sheafFor) (l_W ≫ p₂)
    (fun {T} k₁ k₂ hk => by
      apply yoneda.map_injective
      apply (cancel_mono a).1
      change yoneda.map (k₁ ≫ l_W ≫ p₂) ≫ a = yoneda.map (k₂ ≫ l_W ≫ p₂) ≫ a
      rw [yoneda.map_comp k₁ (l_W ≫ p₂), Category.assoc, yoneda.map_comp k₂ (l_W ≫ p₂),
        Category.assoc, hloc_comm, ← Category.assoc, ← Category.assoc,
        ← yoneda.map_comp k₁, ← yoneda.map_comp k₂, ← Category.assoc, ← Category.assoc, hk])
  refine ⟨u_W, ?_⟩
  apply yonedaEquiv.injective
  apply fppf_single_cover_separated (p := q') inferInstance inferInstance inferInstance
    ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F).1 hF_sheaf)
  change F.map q'.op (yonedaEquiv (yoneda.map u_W ≫ a)) =
    F.map q'.op (yonedaEquiv (yoneda.map O_W.ι ≫ w))
  have h1 : F.map q'.op (yonedaEquiv (yoneda.map u_W ≫ a)) =
      yonedaEquiv (yoneda.map (q' ≫ u_W) ≫ a) := by
    have hnat := a.naturality_apply q'.op u_W
    simpa [yonedaEquiv] using hnat.symm
  have h2 : F.map q'.op (yonedaEquiv (yoneda.map O_W.ι ≫ w)) =
      yonedaEquiv (yoneda.map (q' ≫ O_W.ι) ≫ w) := by
    have hnat := w.naturality_apply q'.op O_W.ι
    simpa [yonedaEquiv] using hnat.symm
  have hu_W' : q' ≫ u_W = l_W ≫ p₂ := hu_W
  rw [h1, h2, hu_W', hloc_comm]

/-- A morphism `a : yoneda.obj U ⟶ F` into an fppf sheaf with a representably étale surjective
atlas `a₀ : yoneda.obj U₀ ⟶ F` is representably an open immersion if its pullback projection to
`U₀` is an open immersion. -/
@[blueprint "presheaf_isOpenImmersion_of_etaleAtlas_pullback_open"]
theorem presheaf_isOpenImmersion_of_etaleAtlas_pullback_open
    (F : Scheme.{u}ᵒᵖ ⥤ Type u) (hF_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F)
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (U : Scheme.{u}) (a : yoneda.obj U ⟶ F)
    (hp₁_open : IsOpenImmersion (ha₀_et.rep.fst' a)) :
    MorphismProperty.presheaf @IsOpenImmersion a := by
  classical
  let hr₀ := ha₀_et.rep
  let W₀ := hr₀.pullback a
  let p₁ : W₀ ⟶ U₀ := hr₀.fst' a
  have ha_mono : Mono a :=
    mono_of_etaleAtlas_pullback_open F U₀ a₀ ha₀_et ha₀_surj U a hp₁_open
  refine MorphismProperty.relative.of_exists fun W w => ?_
  let P_W := hr₀.pullback w
  let qW : P_W ⟶ W := hr₀.snd w
  let rW : P_W ⟶ U₀ := hr₀.fst' w
  have : Etale qW := ha₀_et.property_snd w
  have : Surjective qW := ha₀_surj.property_snd w
  let O₀ : U₀.Opens := p₁.opensRange
  let O_W : W.Opens := ⟨qW '' (rW ⁻¹' (O₀ : Set U₀)),
    qW.isOpenMap _ (rW.continuous.isOpen_preimage _ O₀.isOpen)⟩
  have hpre_eq : qW ⁻¹ᵁ O_W = rW ⁻¹ᵁ O₀ :=
    preimage_open_saturated_of_etaleAtlas_pullback_open F U₀ a₀ ha₀_et U a hp₁_open W w
  obtain ⟨u_W, hu_W_comm⟩ :=
    exists_open_descended_hom F hF_sheaf U₀ a₀ ha₀_et ha₀_surj U a hp₁_open ha_mono W w O_W hpre_eq
  have hrange : ∀ (c : PullbackCone a w) (T : Scheme.{u}) (z : c.pt.obj (op T)) (gT : T ⟶ W),
      gT = c.snd.app (op T) z → Set.range gT ⊆ (O_W : Set W) := by
    intro c T z gT hgT
    let fT : T ⟶ U := c.fst.app (op T) z
    rintro _ ⟨t, rfl⟩
    obtain ⟨z₀, hz₀⟩ := qW.surjective (gT t)
    obtain ⟨Ω, instΩ, i₁, i₂, hcomm⟩ := exists_common_field_of_eq_pt qW gT z₀ t hz₀
    have hfg : yoneda.map fT ≫ a = yoneda.map gT ≫ w := by
      apply yonedaEquiv.injective
      have hc := congrArg (fun ν : c.pt ⟶ F => ν.app (op T) z) c.condition
      simpa [fT, hgT, yonedaEquiv] using hc
    have hF_eq : yoneda.map (i₁ ≫ P_W.fromSpecResidueField z₀ ≫ rW) ≫ a₀ =
        yoneda.map (i₂ ≫ T.fromSpecResidueField t ≫ fT) ≫ a := by
      calc yoneda.map (i₁ ≫ P_W.fromSpecResidueField z₀ ≫ rW) ≫ a₀
          = yoneda.map (i₁ ≫ P_W.fromSpecResidueField z₀) ≫ yoneda.map rW ≫ a₀ := by
            rw [← Category.assoc, yoneda.map_comp, Category.assoc]
        _ = yoneda.map (i₁ ≫ P_W.fromSpecResidueField z₀) ≫ yoneda.map qW ≫ w := by
            rw [(hr₀.isPullback' w).w]
        _ = yoneda.map (i₂ ≫ T.fromSpecResidueField t) ≫ yoneda.map gT ≫ w := by
            rw [← Category.assoc, ← yoneda.map_comp, Category.assoc, hcomm, ← Category.assoc,
              yoneda.map_comp, Category.assoc]
        _ = yoneda.map (i₂ ≫ T.fromSpecResidueField t ≫ fT) ≫ a := by
            rw [← hfg, ← Category.assoc, ← yoneda.map_comp, Category.assoc]
    let l₁ : Spec (.of Ω) ⟶ W₀ :=
      hr₀.lift' (i₁ ≫ P_W.fromSpecResidueField z₀ ≫ rW) (i₂ ≫ T.fromSpecResidueField t ≫ fT) hF_eq
    refine ⟨z₀, ⟨l₁ (Classical.arbitrary _), ?_⟩, hz₀⟩
    have h1 := congrArg (fun m : Spec (.of Ω) ⟶ U₀ => m (Classical.arbitrary _))
      (hr₀.lift'_fst (i₁ ≫ P_W.fromSpecResidueField z₀ ≫ rW)
        (i₂ ≫ T.fromSpecResidueField t ≫ fT) hF_eq)
    simp only [Scheme.Hom.comp_apply] at h1
    rw [h1, P_W.fromSpecResidueField_apply z₀ _]
  refine ⟨(O_W : Scheme.{u}), yoneda.map u_W, O_W.ι, ?_, inferInstance⟩
  refine ⟨⟨hu_W_comm⟩, ⟨PullbackCone.IsLimit.mk hu_W_comm ?_ ?_ ?_ ?_⟩⟩
  · intro c
    refine
      { app := fun T => TypeCat.ofHom fun z =>
          IsOpenImmersion.lift O_W.ι (c.snd.app (op T.unop) z) (by
            simpa [Scheme.Opens.range_ι] using hrange c T.unop z (c.snd.app (op T.unop) z) rfl)
        naturality := fun {T₂ T₁} k => by
          ext z
          apply (cancel_mono O_W.ι).1
          change IsOpenImmersion.lift O_W.ι (c.snd.app (op T₁.unop) (c.pt.map k z)) _ ≫ O_W.ι =
            (k.unop ≫ IsOpenImmersion.lift O_W.ι (c.snd.app (op T₂.unop) z) _) ≫ O_W.ι
          rw [IsOpenImmersion.lift_fac, Category.assoc, IsOpenImmersion.lift_fac]
          exact c.snd.naturality_apply k z }
  · intro c
    ext T z
    apply yoneda.map_injective
    apply (cancel_mono a).1
    change yoneda.map (IsOpenImmersion.lift O_W.ι (c.snd.app (op T.unop) z) _ ≫ u_W) ≫ a =
      yoneda.map (c.fst.app (op T.unop) z) ≫ a
    rw [yoneda.map_comp, Category.assoc, hu_W_comm, ← Category.assoc, ← yoneda.map_comp,
      IsOpenImmersion.lift_fac]
    apply yonedaEquiv.injective
    have hc := congrArg (fun ν : c.pt ⟶ F => ν.app (op T.unop) z) c.condition
    simpa [yonedaEquiv] using hc.symm
  · intro c
    ext T z
    exact IsOpenImmersion.lift_fac _ _ _
  · intro c m hm1 hm2
    ext T z
    apply (cancel_mono O_W.ι).1
    change m.app T z ≫ O_W.ι =
      IsOpenImmersion.lift O_W.ι (c.snd.app (op T.unop) z) _ ≫ O_W.ι
    rw [IsOpenImmersion.lift_fac]
    have h2 := congrArg (fun ν : c.pt ⟶ yoneda.obj W => ν.app (op T.unop) z) hm2
    simpa using h2

end HodgeAtoms.Stack
