module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

public section

open CategoryTheory Limits

namespace HodgeAtoms

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- The coefficient of a character in the second torus variable, for endomorphisms pulled back to
the double overlap: it is linear over maps pulled back from the first variable, and on the pull-back
of an endomorphism `γ` along the multiplication and along the second projection it is the
endomorphism of `K` read off from `γ`, with and without the character. -/
theorem exists_coactionCoefficient
    {CX : Type u₁} {CP : Type u₂} {CQ : Type u₃} {CR : Type u₄}
    [Category.{v₁} CX] [Category.{v₂} CP] [Category.{v₃} CQ] [Category.{v₄} CR]
    [HasZeroMorphisms CX] [HasZeroMorphisms CP] {ι : Type*} [DecidableEq ι]
    {Lq : CX ⥤ CP} {Rq : CP ⥤ CX} [Lq.PreservesZeroMorphisms] (a₁ : Lq ⊣ Rq)
    {Lq₂ : CP ⥤ CQ} {Rq₂ : CQ ⥤ CP} (a₂ : Lq₂ ⊣ Rq₂)
    (Lm Lb Lr : CP ⥤ CR) (La : CQ ⥤ CR) [La.Full] [La.Faithful]
    (er : Lq₂ ⋙ La ≅ Lr) (θm : Lq ⋙ Lr ≅ Lq ⋙ Lm) (θb : Lq ⋙ Lr ≅ Lq ⋙ Lb)
    {K T : CX} (inc : ι → (K ⟶ T)) (pr : ι → (T ⟶ K))
    (hip : ∀ μ ψ, inc μ ≫ pr ψ = if μ = ψ then 𝟙 K else 0)
    (e₁ : Rq.obj (Lq.obj K) ≅ T) (s : ι → (Lq.obj K ⟶ Lq.obj K))
    (hinc : ∀ μ, inc μ ≫ e₁.inv = a₁.homEquiv K (Lq.obj K) (s μ))
    (hext : ∀ {W : CP} (f g : Lq.obj T ⟶ W),
      (∀ μ, Lq.map (inc μ) ≫ f = Lq.map (inc μ) ≫ g) → f = g)
    {T₂ : CP} (inc₂ : ι → (Lq.obj K ⟶ T₂)) (pr₂ : ι → (T₂ ⟶ Lq.obj K))
    (hip₂ : ∀ μ ψ, inc₂ μ ≫ pr₂ ψ = if μ = ψ then 𝟙 (Lq.obj K) else 0)
    (e₂ : Rq₂.obj (Lq₂.obj (Lq.obj K)) ≅ T₂)
    (s₂ : ι → (Lq₂.obj (Lq.obj K) ⟶ Lq₂.obj (Lq.obj K)))
    (hinc₂ : ∀ μ, inc₂ μ ≫ e₂.inv = a₂.homEquiv (Lq.obj K) (Lq₂.obj (Lq.obj K)) (s₂ μ))
    (σ : ι → (Lr.obj (Lq.obj K) ⟶ Lr.obj (Lq.obj K)))
    (ha : ∀ μ, La.map (s₂ μ) = er.hom.app (Lq.obj K) ≫ σ μ ≫ er.inv.app (Lq.obj K))
    (hb : ∀ μ, θb.hom.app K ≫ Lb.map (s μ) ≫ θb.inv.app K = σ μ)
    (hm : ∀ μ, θm.hom.app K ≫ Lm.map (s μ) ≫ θm.inv.app K = Lr.map (s μ) ≫ σ μ) :
    ∃ ext : ι → (Lr.obj (Lq.obj K) ⟶ Lr.obj (Lq.obj K)) → (Lq.obj K ⟶ Lq.obj K),
      (∀ ψ w f, ext ψ (Lr.map w ≫ f) = w ≫ ext ψ f) ∧
      (∀ ψ w, Rq₂.map (Lq₂.map w) ≫ e₂.hom ≫ pr₂ ψ = e₂.hom ≫ pr₂ ψ ≫ w →
        ∀ f, ext ψ (f ≫ Lr.map w) = ext ψ f ≫ w) ∧
      (∀ ψ γ, ext ψ (θm.hom.app K ≫ Lm.map γ ≫ θm.inv.app K) =
        Lq.map (a₁.homEquiv K (Lq.obj K) γ ≫ e₁.hom ≫ pr ψ) ≫ s ψ) ∧
      (∀ ψ γ, ext ψ (θb.hom.app K ≫ Lb.map γ ≫ θb.inv.app K) =
        Lq.map (a₁.homEquiv K (Lq.obj K) γ ≫ e₁.hom ≫ pr ψ)) := by
  let M := Lq.obj K
  let ev : Lq.obj T ⟶ M := Lq.map e₁.inv ≫ a₁.counit.app M
  have hα : ∀ γ : M ⟶ M, Lq.map (a₁.homEquiv K M γ ≫ e₁.hom) ≫ ev = γ := by
    intro γ
    have h : Lq.map (a₁.homEquiv K M γ ≫ e₁.hom) ≫ ev =
        (a₁.homEquiv K M).symm (a₁.homEquiv K M γ) := by
      rw [Adjunction.homEquiv_counit]
      simp only [ev, Functor.map_comp, Category.assoc]
      rw [← Lq.map_comp_assoc e₁.hom, e₁.hom_inv_id, Lq.map_id, Category.id_comp]
    rw [h, Equiv.symm_apply_apply]
  have hev : ∀ μ, Lq.map (inc μ) ≫ ev = s μ := by
    intro μ
    have h : Lq.map (inc μ) ≫ ev = (a₁.homEquiv K M).symm (inc μ ≫ e₁.inv) := by
      rw [Adjunction.homEquiv_counit]
      simp only [ev, Functor.map_comp, Category.assoc]
    rw [h, hinc, Equiv.symm_apply_apply]
  suffices H : ∀ ψ, ∃ ext : (Lr.obj M ⟶ Lr.obj M) → (M ⟶ M),
      (∀ w f, ext (Lr.map w ≫ f) = w ≫ ext f) ∧
      (∀ w, Rq₂.map (Lq₂.map w) ≫ e₂.hom ≫ pr₂ ψ = e₂.hom ≫ pr₂ ψ ≫ w →
        ∀ f, ext (f ≫ Lr.map w) = ext f ≫ w) ∧
      (∀ γ, ext (θm.hom.app K ≫ Lm.map γ ≫ θm.inv.app K) =
        Lq.map (a₁.homEquiv K M γ ≫ e₁.hom ≫ pr ψ) ≫ s ψ) ∧
      (∀ γ, ext (θb.hom.app K ≫ Lb.map γ ≫ θb.inv.app K) =
        Lq.map (a₁.homEquiv K M γ ≫ e₁.hom ≫ pr ψ)) by
    choose ext h₁ h₂ h₃ h₄ using H
    exact ⟨ext, h₁, h₂, h₃, h₄⟩
  intro ψ
  let ext : ∀ A : CP, (Lr.obj A ⟶ Lr.obj M) → (A ⟶ M) := fun A f =>
    a₂.homEquiv A (Lq₂.obj M) (La.preimage (er.hom.app A ≫ f ≫ er.inv.app M)) ≫
      e₂.hom ≫ pr₂ ψ
  have hpre : ∀ {A B : CP} (w : A ⟶ B) (f : Lr.obj B ⟶ Lr.obj M),
      ext A (Lr.map w ≫ f) = w ≫ ext B f := by
    intro A B w f
    have h : La.preimage (er.hom.app A ≫ (Lr.map w ≫ f) ≫ er.inv.app M) =
        Lq₂.map w ≫ La.preimage (er.hom.app B ≫ f ≫ er.inv.app M) := by
      apply La.map_injective
      have hn : er.hom.app A ≫ Lr.map w = La.map (Lq₂.map w) ≫ er.hom.app B :=
        (er.hom.naturality w).symm
      rw [Functor.map_comp, La.map_preimage, La.map_preimage]
      simp only [Category.assoc]
      rw [reassoc_of% hn]
    dsimp only [ext]
    rw [h, Adjunction.homEquiv_naturality_left]
    simp only [Category.assoc]
  have hval : ∀ μ, ext M (σ μ) = if μ = ψ then 𝟙 M else 0 := by
    intro μ
    have h : La.preimage (er.hom.app M ≫ σ μ ≫ er.inv.app M) = s₂ μ := by
      apply La.map_injective
      rw [La.map_preimage, ha]
    dsimp only [ext]
    rw [h, ← hinc₂, Category.assoc, e₂.inv_hom_id_assoc, hip₂]
  have hnatm : ∀ {A B : CX} (w : A ⟶ B),
      θm.hom.app A ≫ Lm.map (Lq.map w) ≫ θm.inv.app B = Lr.map (Lq.map w) := by
    intro A B w
    have h : θm.hom.app A ≫ Lm.map (Lq.map w) = Lr.map (Lq.map w) ≫ θm.hom.app B :=
      (θm.hom.naturality w).symm
    rw [reassoc_of% h, Iso.hom_inv_id_app]
    exact Category.comp_id _
  have hnatb : ∀ {A B : CX} (w : A ⟶ B),
      θb.hom.app A ≫ Lb.map (Lq.map w) ≫ θb.inv.app B = Lr.map (Lq.map w) := by
    intro A B w
    have h : θb.hom.app A ≫ Lb.map (Lq.map w) = Lr.map (Lq.map w) ≫ θb.hom.app B :=
      (θb.hom.naturality w).symm
    rw [reassoc_of% h, Iso.hom_inv_id_app]
    exact Category.comp_id _
  let Tm : Lr.obj (Lq.obj T) ⟶ Lr.obj M := θm.hom.app T ≫ Lm.map ev ≫ θm.inv.app K
  let Tb : Lr.obj (Lq.obj T) ⟶ Lr.obj M := θb.hom.app T ≫ Lb.map ev ≫ θb.inv.app K
  have hTm : ∀ μ, Lr.map (Lq.map (inc μ)) ≫ Tm = Lr.map (s μ) ≫ σ μ := by
    intro μ
    have h : Lr.map (Lq.map (inc μ)) ≫ θm.hom.app T = θm.hom.app K ≫ Lm.map (Lq.map (inc μ)) :=
      θm.hom.naturality (inc μ)
    dsimp only [Tm]
    rw [reassoc_of% h, ← Functor.map_comp_assoc, hev, hm]
  have hTb : ∀ μ, Lr.map (Lq.map (inc μ)) ≫ Tb = σ μ := by
    intro μ
    have h : Lr.map (Lq.map (inc μ)) ≫ θb.hom.app T = θb.hom.app K ≫ Lb.map (Lq.map (inc μ)) :=
      θb.hom.naturality (inc μ)
    dsimp only [Tb]
    rw [reassoc_of% h, ← Functor.map_comp_assoc, hev, hb]
  have hclaimB : ext (Lq.obj T) Tb = Lq.map (pr ψ) := by
    apply hext
    intro μ
    rw [← hpre, hTb, hval, ← Functor.map_comp, hip]
    by_cases h : μ = ψ
    · rw [ite_eq_left h, ite_eq_left h]
      exact (Lq.map_id K).symm
    · rw [ite_eq_right h, ite_eq_right h]
      exact (Lq.map_zero K K).symm
  have hclaimA : ext (Lq.obj T) Tm = Lq.map (pr ψ) ≫ s ψ := by
    apply hext
    intro μ
    rw [← hpre, hTm, hpre, hval, ← Functor.map_comp_assoc, hip]
    by_cases h : μ = ψ
    · rw [ite_eq_left h, ite_eq_left h, h, Category.comp_id, Lq.map_id, Category.id_comp]
    · rw [ite_eq_right h, ite_eq_right h, comp_zero, Lq.map_zero, zero_comp]
  have hTmα : ∀ γ : M ⟶ M, θm.hom.app K ≫ Lm.map γ ≫ θm.inv.app K =
      Lr.map (Lq.map (a₁.homEquiv K M γ ≫ e₁.hom)) ≫ Tm := by
    intro γ
    have h : Lr.map (Lq.map (a₁.homEquiv K M γ ≫ e₁.hom)) ≫ θm.hom.app T =
        θm.hom.app K ≫ Lm.map (Lq.map (a₁.homEquiv K M γ ≫ e₁.hom)) :=
      θm.hom.naturality _
    dsimp only [Tm]
    rw [reassoc_of% h, ← Functor.map_comp_assoc, hα]
  have hTbα : ∀ γ : M ⟶ M, θb.hom.app K ≫ Lb.map γ ≫ θb.inv.app K =
      Lr.map (Lq.map (a₁.homEquiv K M γ ≫ e₁.hom)) ≫ Tb := by
    intro γ
    have h : Lr.map (Lq.map (a₁.homEquiv K M γ ≫ e₁.hom)) ≫ θb.hom.app T =
        θb.hom.app K ≫ Lb.map (Lq.map (a₁.homEquiv K M γ ≫ e₁.hom)) :=
      θb.hom.naturality _
    dsimp only [Tb]
    rw [reassoc_of% h, ← Functor.map_comp_assoc, hα]
  refine ⟨ext M, fun w f => hpre w f, fun w hw f => ?_, fun γ => ?_, fun γ => ?_⟩
  · have h : La.preimage (er.hom.app M ≫ (f ≫ Lr.map w) ≫ er.inv.app M) =
        La.preimage (er.hom.app M ≫ f ≫ er.inv.app M) ≫ Lq₂.map w := by
      apply La.map_injective
      have hn : Lr.map w ≫ er.inv.app M = er.inv.app M ≫ La.map (Lq₂.map w) :=
        er.inv.naturality w
      rw [Functor.map_comp, La.map_preimage, La.map_preimage]
      simp only [Category.assoc]
      rw [hn]
    dsimp only [ext]
    rw [h, Adjunction.homEquiv_naturality_right]
    simp only [Category.assoc]
    rw [hw]
  · rw [hTmα, hpre, hclaimA, ← Category.assoc, ← Functor.map_comp, Category.assoc]
  · rw [hTbα, hpre, hclaimB, ← Functor.map_comp, Category.assoc]

/-- The projector read off from a coaction cuts the coaction down to one character: the coaction
followed by the pulled-back projector is the projector followed by that character. -/
theorem coactionProjector_right_of_cocycle
    {CX : Type u₁} {CP : Type u₂} {CQ : Type u₃} {CR : Type u₄}
    [Category.{v₁} CX] [Category.{v₂} CP] [Category.{v₃} CQ] [Category.{v₄} CR]
    [HasZeroMorphisms CX] [HasZeroMorphisms CP] {ι : Type*} [DecidableEq ι]
    {Lq : CX ⥤ CP} {Rq : CP ⥤ CX} [Lq.PreservesZeroMorphisms] (a₁ : Lq ⊣ Rq)
    {Lq₂ : CP ⥤ CQ} {Rq₂ : CQ ⥤ CP} (a₂ : Lq₂ ⊣ Rq₂)
    (Lm Lb Lr : CP ⥤ CR) (La : CQ ⥤ CR) [La.Full] [La.Faithful]
    (er : Lq₂ ⋙ La ≅ Lr) (θm : Lq ⋙ Lr ≅ Lq ⋙ Lm) (θb : Lq ⋙ Lr ≅ Lq ⋙ Lb)
    {K T : CX} (inc : ι → (K ⟶ T)) (pr : ι → (T ⟶ K))
    (hip : ∀ μ ψ, inc μ ≫ pr ψ = if μ = ψ then 𝟙 K else 0)
    (e₁ : Rq.obj (Lq.obj K) ≅ T) (s : ι → (Lq.obj K ⟶ Lq.obj K))
    (hinc : ∀ μ, inc μ ≫ e₁.inv = a₁.homEquiv K (Lq.obj K) (s μ))
    (hext : ∀ {W : CP} (f g : Lq.obj T ⟶ W),
      (∀ μ, Lq.map (inc μ) ≫ f = Lq.map (inc μ) ≫ g) → f = g)
    {T₂ : CP} (inc₂ : ι → (Lq.obj K ⟶ T₂)) (pr₂ : ι → (T₂ ⟶ Lq.obj K))
    (hip₂ : ∀ μ ψ, inc₂ μ ≫ pr₂ ψ = if μ = ψ then 𝟙 (Lq.obj K) else 0)
    (e₂ : Rq₂.obj (Lq₂.obj (Lq.obj K)) ≅ T₂)
    (s₂ : ι → (Lq₂.obj (Lq.obj K) ⟶ Lq₂.obj (Lq.obj K)))
    (hinc₂ : ∀ μ, inc₂ μ ≫ e₂.inv = a₂.homEquiv (Lq.obj K) (Lq₂.obj (Lq.obj K)) (s₂ μ))
    (σ : ι → (Lr.obj (Lq.obj K) ⟶ Lr.obj (Lq.obj K)))
    (ha : ∀ μ, La.map (s₂ μ) = er.hom.app (Lq.obj K) ≫ σ μ ≫ er.inv.app (Lq.obj K))
    (hb : ∀ μ, θb.hom.app K ≫ Lb.map (s μ) ≫ θb.inv.app K = σ μ)
    (hm : ∀ μ, θm.hom.app K ≫ Lm.map (s μ) ≫ θm.inv.app K = Lr.map (s μ) ≫ σ μ)
    (α : Lq.obj K ⟶ Lq.obj K)
    (hcoc : θm.hom.app K ≫ Lm.map α ≫ θm.inv.app K =
      Lr.map α ≫ θb.hom.app K ≫ Lb.map α ≫ θb.inv.app K)
    (ψ : ι) :
    α ≫ Lq.map (a₁.homEquiv K (Lq.obj K) α ≫ e₁.hom ≫ pr ψ) =
      Lq.map (a₁.homEquiv K (Lq.obj K) α ≫ e₁.hom ≫ pr ψ) ≫ s ψ := by
  obtain ⟨ext, h₁, -, h₃, h₄⟩ := exists_coactionCoefficient a₁ a₂ Lm Lb Lr La er θm θb inc pr hip
    e₁ s hinc hext inc₂ pr₂ hip₂ e₂ s₂ hinc₂ σ ha hb hm
  rw [← h₃, hcoc, h₁, h₄]

/-- If moreover the characters are invertible and the coaction is an isomorphism, then the coaction
restricted to the image of a projector is that character, on both sides. -/
theorem coactionProjector_monomial_of_cocycle
    {CX : Type u₁} {CP : Type u₂} {CQ : Type u₃} {CR : Type u₄}
    [Category.{v₁} CX] [Category.{v₂} CP] [Category.{v₃} CQ] [Category.{v₄} CR]
    [HasZeroMorphisms CX] [HasZeroMorphisms CP] {ι : Type*} [DecidableEq ι]
    {Lq : CX ⥤ CP} {Rq : CP ⥤ CX} [Lq.PreservesZeroMorphisms] (a₁ : Lq ⊣ Rq)
    {Lq₂ : CP ⥤ CQ} {Rq₂ : CQ ⥤ CP} (a₂ : Lq₂ ⊣ Rq₂)
    (Lm Lb Lr : CP ⥤ CR) (La : CQ ⥤ CR) [La.Full] [La.Faithful]
    (er : Lq₂ ⋙ La ≅ Lr) (θm : Lq ⋙ Lr ≅ Lq ⋙ Lm) (θb : Lq ⋙ Lr ≅ Lq ⋙ Lb)
    {K T : CX} (inc : ι → (K ⟶ T)) (pr : ι → (T ⟶ K))
    (hip : ∀ μ ψ, inc μ ≫ pr ψ = if μ = ψ then 𝟙 K else 0)
    (e₁ : Rq.obj (Lq.obj K) ≅ T) (s : ι → (Lq.obj K ⟶ Lq.obj K))
    (hinc : ∀ μ, inc μ ≫ e₁.inv = a₁.homEquiv K (Lq.obj K) (s μ))
    (hext : ∀ {W : CP} (f g : Lq.obj T ⟶ W),
      (∀ μ, Lq.map (inc μ) ≫ f = Lq.map (inc μ) ≫ g) → f = g)
    {T₂ : CP} (inc₂ : ι → (Lq.obj K ⟶ T₂)) (pr₂ : ι → (T₂ ⟶ Lq.obj K))
    (hip₂ : ∀ μ ψ, inc₂ μ ≫ pr₂ ψ = if μ = ψ then 𝟙 (Lq.obj K) else 0)
    (e₂ : Rq₂.obj (Lq₂.obj (Lq.obj K)) ≅ T₂)
    (s₂ : ι → (Lq₂.obj (Lq.obj K) ⟶ Lq₂.obj (Lq.obj K)))
    (hinc₂ : ∀ μ, inc₂ μ ≫ e₂.inv = a₂.homEquiv (Lq.obj K) (Lq₂.obj (Lq.obj K)) (s₂ μ))
    (σ : ι → (Lr.obj (Lq.obj K) ⟶ Lr.obj (Lq.obj K)))
    (ha : ∀ μ, La.map (s₂ μ) = er.hom.app (Lq.obj K) ≫ σ μ ≫ er.inv.app (Lq.obj K))
    (hb : ∀ μ, θb.hom.app K ≫ Lb.map (s μ) ≫ θb.inv.app K = σ μ)
    (hm : ∀ μ, θm.hom.app K ≫ Lm.map (s μ) ≫ θm.inv.app K = Lr.map (s μ) ≫ σ μ)
    (α : Lq.obj K ⟶ Lq.obj K) [IsIso α]
    (hcoc : θm.hom.app K ≫ Lm.map α ≫ θm.inv.app K =
      Lr.map α ≫ θb.hom.app K ≫ Lb.map α ≫ θb.inv.app K)
    (hpost : ∀ (ψ : ι) (w : Lq.obj K ⟶ Lq.obj K),
      Rq₂.map (Lq₂.map w) ≫ e₂.hom ≫ pr₂ ψ = e₂.hom ≫ pr₂ ψ ≫ w)
    (hs : ∀ (ψ : ι) (w : Lq.obj K ⟶ Lq.obj K), s ψ ≫ w = w ≫ s ψ)
    (ν : ι → ι) (hν : ∀ ψ, ν (ν ψ) = ψ) (hsν : ∀ ψ, s ψ ≫ s (ν ψ) = 𝟙 _)
    (τ : (K ⟶ K) → (T ⟶ T))
    (hnat : ∀ f : K ⟶ K, Rq.map (Lq.map f) ≫ e₁.hom = e₁.hom ≫ τ f)
    (hτ : ∀ (f : K ⟶ K) (χ : ι), τ f ≫ pr χ = pr χ ≫ f)
    (e : ι → (K ⟶ K))
    (he : ∀ χ, e χ = a₁.homEquiv K (Lq.obj K) α ≫ e₁.hom ≫ pr χ)
    (χ : ι) :
    Lq.map (e χ) ≫ α = Lq.map (e χ) ≫ s χ ∧ α ≫ Lq.map (e χ) = Lq.map (e χ) ≫ s χ := by
  have hr : ∀ ψ, α ≫ Lq.map (e ψ) = Lq.map (e ψ) ≫ s ψ := by
    intro ψ
    rw [he ψ]
    exact coactionProjector_right_of_cocycle a₁ a₂ Lm Lb Lr La er θm θb inc pr hip
      e₁ s hinc hext inc₂ pr₂ hip₂ e₂ s₂ hinc₂ σ ha hb hm α hcoc ψ
  refine ⟨?_, hr χ⟩
  obtain ⟨ext, -, h₂, h₃, h₄⟩ := exists_coactionCoefficient a₁ a₂ Lm Lb Lr La er θm θb inc pr hip
    e₁ s hinc hext inc₂ pr₂ hip₂ e₂ s₂ hinc₂ σ ha hb hm
  -- the projectors read off from the inverse coaction
  let e' : ι → (K ⟶ K) := fun ψ => a₁.homEquiv K (Lq.obj K) (inv α) ≫ e₁.hom ≫ pr ψ
  have hcoc' : θm.hom.app K ≫ Lm.map (inv α) ≫ θm.inv.app K =
      (θb.hom.app K ≫ Lb.map (inv α) ≫ θb.inv.app K) ≫ Lr.map (inv α) := by
    have h1 : IsIso (θm.hom.app K ≫ Lm.map α ≫ θm.inv.app K) := inferInstance
    apply (cancel_epi (θm.hom.app K ≫ Lm.map α ≫ θm.inv.app K)).1
    conv_rhs => rw [hcoc]
    simp
  have hl' : ∀ ψ, Lq.map (e' ψ) ≫ α = Lq.map (e' ψ) ≫ s (ν ψ) := by
    intro ψ
    have h := congrArg (ext ψ) hcoc'
    rw [h₂ ψ _ (hpost ψ _), h₃, h₄] at h
    have h' : Lq.map (e' ψ) ≫ s ψ ≫ α = Lq.map (e' ψ) := by
      rw [← Category.assoc]
      exact (congrArg (· ≫ α) h).trans (by simp [e'])
    rw [hs ψ α] at h'
    have h'' := congrArg (· ≫ s (ν ψ)) h'
    simp only [Category.assoc] at h''
    rwa [hsν, Category.comp_id] at h''
  have hc : ∀ (ψ φ : ι), a₁.homEquiv K (Lq.obj K) (s ψ) ≫ e₁.hom ≫ pr φ =
      if ψ = φ then 𝟙 K else 0 := by
    intro ψ φ
    rw [← hinc, Category.assoc, e₁.inv_hom_id_assoc, hip]
  have hA : e' (ν χ) ≫ e χ = e' (ν χ) := by
    have h := congrArg (fun f => a₁.homEquiv K (Lq.obj K) f ≫ e₁.hom ≫ pr χ) (hl' (ν χ))
    simp only [Adjunction.homEquiv_naturality_left, Category.assoc] at h
    rw [← he, hν, hc, ite_eq_left rfl, Category.comp_id] at h
    exact h
  have hB : e' (ν χ) ≫ e χ = e χ := by
    have h0 : inv α ≫ Lq.map (e χ) = Lq.map (e χ) ≫ s (ν χ) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, hr, Category.assoc, hsν, Category.comp_id]
    have h := congrArg (fun f => a₁.homEquiv K (Lq.obj K) f ≫ e₁.hom ≫ pr (ν χ)) h0
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      Category.assoc, Category.assoc, hc, ite_eq_left rfl, Category.comp_id,
      reassoc_of% (hnat (e χ)), hτ] at h
    simpa only [e', Category.assoc] using h
  have hE : e χ = e' (ν χ) := hB.symm.trans hA
  rw [hE, hl', hν]

/-- Orthogonality of the projectors read off from a coaction, stated for arbitrary categories,
functors and adjunctions: `K ⟶ T` splits into copies of `K` indexed by `ι`, and `α` is an
endomorphism of `Lq K` satisfying a cocycle equation. -/
theorem coactionProjector_comp_of_cocycle
    {CX : Type u₁} {CP : Type u₂} {CQ : Type u₃} {CR : Type u₄}
    [Category.{v₁} CX] [Category.{v₂} CP] [Category.{v₃} CQ] [Category.{v₄} CR]
    [HasZeroMorphisms CX] [HasZeroMorphisms CP] {ι : Type*} [DecidableEq ι]
    {Lq : CX ⥤ CP} {Rq : CP ⥤ CX} [Lq.PreservesZeroMorphisms] (a₁ : Lq ⊣ Rq)
    {Lq₂ : CP ⥤ CQ} {Rq₂ : CQ ⥤ CP} (a₂ : Lq₂ ⊣ Rq₂)
    (Lm Lb Lr : CP ⥤ CR) (La : CQ ⥤ CR) [La.Full] [La.Faithful]
    (er : Lq₂ ⋙ La ≅ Lr) (θm : Lq ⋙ Lr ≅ Lq ⋙ Lm) (θb : Lq ⋙ Lr ≅ Lq ⋙ Lb)
    {K T : CX} (inc : ι → (K ⟶ T)) (pr : ι → (T ⟶ K))
    (hip : ∀ μ ψ, inc μ ≫ pr ψ = if μ = ψ then 𝟙 K else 0)
    (e₁ : Rq.obj (Lq.obj K) ≅ T) (s : ι → (Lq.obj K ⟶ Lq.obj K))
    (hinc : ∀ μ, inc μ ≫ e₁.inv = a₁.homEquiv K (Lq.obj K) (s μ))
    (hext : ∀ {W : CP} (f g : Lq.obj T ⟶ W),
      (∀ μ, Lq.map (inc μ) ≫ f = Lq.map (inc μ) ≫ g) → f = g)
    {T₂ : CP} (inc₂ : ι → (Lq.obj K ⟶ T₂)) (pr₂ : ι → (T₂ ⟶ Lq.obj K))
    (hip₂ : ∀ μ ψ, inc₂ μ ≫ pr₂ ψ = if μ = ψ then 𝟙 (Lq.obj K) else 0)
    (e₂ : Rq₂.obj (Lq₂.obj (Lq.obj K)) ≅ T₂)
    (s₂ : ι → (Lq₂.obj (Lq.obj K) ⟶ Lq₂.obj (Lq.obj K)))
    (hinc₂ : ∀ μ, inc₂ μ ≫ e₂.inv = a₂.homEquiv (Lq.obj K) (Lq₂.obj (Lq.obj K)) (s₂ μ))
    (σ : ι → (Lr.obj (Lq.obj K) ⟶ Lr.obj (Lq.obj K)))
    (ha : ∀ μ, La.map (s₂ μ) = er.hom.app (Lq.obj K) ≫ σ μ ≫ er.inv.app (Lq.obj K))
    (hb : ∀ μ, θb.hom.app K ≫ Lb.map (s μ) ≫ θb.inv.app K = σ μ)
    (hm : ∀ μ, θm.hom.app K ≫ Lm.map (s μ) ≫ θm.inv.app K = Lr.map (s μ) ≫ σ μ)
    (α : Lq.obj K ⟶ Lq.obj K)
    (hcoc : θm.hom.app K ≫ Lm.map α ≫ θm.inv.app K =
      Lr.map α ≫ θb.hom.app K ≫ Lb.map α ≫ θb.inv.app K)
    (τ : (K ⟶ K) → (T ⟶ T))
    (hnat : ∀ f : K ⟶ K, Rq.map (Lq.map f) ≫ e₁.hom = e₁.hom ≫ τ f)
    (hτ : ∀ (f : K ⟶ K) (χ : ι), τ f ≫ pr χ = pr χ ≫ f)
    (e : ι → (K ⟶ K))
    (he : ∀ χ, e χ = a₁.homEquiv K (Lq.obj K) α ≫ e₁.hom ≫ pr χ)
    (χ ψ : ι) :
    e χ ≫ e ψ = if ψ = χ then e χ else 0 := by
  let M := Lq.obj K
  have hequiv : ∀ ψ, α ≫ Lq.map (e ψ) = Lq.map (e ψ) ≫ s ψ := by
    intro ψ
    rw [he ψ]
    exact coactionProjector_right_of_cocycle a₁ a₂ Lm Lb Lr La er θm θb inc pr hip
      e₁ s hinc hext inc₂ pr₂ hip₂ e₂ s₂ hinc₂ σ ha hb hm α hcoc ψ
  -- idempotence and orthogonality
  have h := congrArg (fun f => a₁.homEquiv K M f ≫ e₁.hom ≫ pr χ) (hequiv ψ)
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, ← hinc] at h
  simp only [Category.assoc] at h
  rw [reassoc_of% (hnat (e ψ)), hτ, e₁.inv_hom_id_assoc, hip] at h
  have hl : a₁.homEquiv K M α ≫ e₁.hom ≫ pr χ ≫ e ψ = e χ ≫ e ψ := by
    rw [he χ]
    simp only [Category.assoc, M]
  rw [hl] at h
  rw [h]
  by_cases hψ : ψ = χ
  · rw [ite_eq_left hψ, ite_eq_left hψ, Category.comp_id, hψ]
  · rw [ite_eq_right hψ, ite_eq_right hψ, comp_zero]

end HodgeAtoms
