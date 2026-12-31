module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_family

public section
open CategoryTheory Opposite

universe w v u

namespace HodgeAtoms.Stack

variable {S : Type u} [Category.{v} S] {M U M₀ U₀ : Type*} [Category* M] [Category* U]
  [Category* M₀] [Category* U₀]

/-- A presentation of the objects with a section is transported along equivalences. -/
theorem SectionFamily.exists_transfer {P₀ : U₀ ⥤ M₀} {b₀ : M₀ ⥤ S} {Φ₀ : M₀ ⥤ Sᵒᵖ ⥤ Type v}
    {p₀ : Φ₀ ⟶ b₀ ⋙ yoneda} (F₀ : SectionFamily P₀ b₀ Φ₀ p₀) {P : U ⥤ M} {b : M ⥤ S}
    {Φ : M ⥤ Sᵒᵖ ⥤ Type v} {p : Φ ⟶ b ⋙ yoneda} (A : M₀ ⥤ M) (B : U₀ ⥤ U)
    [A.IsEquivalence] [B.IsEquivalence] (θ : B ⋙ P ≅ P₀ ⋙ A) (β : A ⋙ b ≅ b₀)
    (ψ : A ⋙ Φ ≅ Φ₀)
    (hp : ∀ z, p.app (A.obj z) ≫ yoneda.map (β.hom.app z) = ψ.hom.app z ≫ p₀.app z) :
    ∃ F : SectionFamily P b Φ p, ∀ v, F.sec (B.obj v) ≫ Φ.map (θ.hom.app v) ≫
        ψ.hom.app (P₀.obj v) =
      yoneda.map (b.map (θ.hom.app v) ≫ β.hom.app (P₀.obj v)) ≫ F₀.sec v := by
  -- The transported section over objects coming from `U₀`.
  let τ : ∀ v₀ : U₀, yoneda.obj (b.obj (P.obj (B.obj v₀))) ⟶ Φ.obj (P.obj (B.obj v₀)) :=
    fun v₀ => yoneda.map (b.map (θ.hom.app v₀) ≫ β.hom.app (P₀.obj v₀)) ≫ F₀.sec v₀ ≫
      ψ.inv.app (P₀.obj v₀) ≫ Φ.map (θ.inv.app v₀)
  have hτ : ∀ v₀ : U₀, τ v₀ = yoneda.map (b.map (θ.hom.app v₀) ≫ β.hom.app (P₀.obj v₀)) ≫
      F₀.sec v₀ ≫ ψ.inv.app (P₀.obj v₀) ≫ Φ.map (θ.inv.app v₀) := fun v₀ => rfl
  -- The transported section over every object of `U`, conjugated by the chosen preimage isos.
  let σ : ∀ v : U, yoneda.obj (b.obj (P.obj v)) ⟶ Φ.obj (P.obj v) :=
    fun v => yoneda.map (b.map (P.map (B.objObjPreimageIso v).inv)) ≫
      τ (B.objPreimage v) ≫ Φ.map (P.map (B.objObjPreimageIso v).hom)
  have hσ : ∀ v : U, σ v = yoneda.map (b.map (P.map (B.objObjPreimageIso v).inv)) ≫
      τ (B.objPreimage v) ≫ Φ.map (P.map (B.objObjPreimageIso v).hom) := fun v => rfl
  -- Naturality of the four comparison isos, in component form.
  have hθhom : ∀ {x y : U₀} (a : x ⟶ y),
      P.map (B.map a) ≫ θ.hom.app y = θ.hom.app x ≫ A.map (P₀.map a) := by
    intro x y a
    have h := θ.hom.naturality a
    simpa only [Functor.comp_map, Functor.comp_obj] using h
  have hθinv : ∀ {x y : U₀} (a : x ⟶ y),
      A.map (P₀.map a) ≫ θ.inv.app y = θ.inv.app x ≫ P.map (B.map a) := by
    intro x y a
    have h := θ.inv.naturality a
    simpa only [Functor.comp_map, Functor.comp_obj] using h
  have hβhom : ∀ {x y : M₀} (f : x ⟶ y),
      b.map (A.map f) ≫ β.hom.app y = β.hom.app x ≫ b₀.map f := by
    intro x y f
    have h := β.hom.naturality f
    simpa only [Functor.comp_map, Functor.comp_obj] using h
  have hψhom : ∀ {x y : M₀} (f : x ⟶ y),
      Φ.map (A.map f) ≫ ψ.hom.app y = ψ.hom.app x ≫ Φ₀.map f := by
    intro x y f
    have h := ψ.hom.naturality f
    simpa only [Functor.comp_map, Functor.comp_obj] using h
  have hψinv : ∀ {x y : M₀} (f : x ⟶ y),
      Φ₀.map f ≫ ψ.inv.app y = ψ.inv.app x ≫ Φ.map (A.map f) := by
    intro x y f
    have h := ψ.inv.naturality f
    simpa only [Functor.comp_map, Functor.comp_obj] using h
  -- The defining equation of `τ`, after cancelling `ψ` and `θ`.
  have hstar : ∀ v₀ : U₀, yoneda.map (b.map (θ.hom.app v₀) ≫ β.hom.app (P₀.obj v₀)) ≫
      F₀.sec v₀ = τ v₀ ≫ Φ.map (θ.hom.app v₀) ≫ ψ.hom.app (P₀.obj v₀) := by
    intro v₀
    have hΦθ : Φ.map (θ.inv.app v₀) ≫ Φ.map (θ.hom.app v₀) = 𝟙 _ := by
      rw [← Φ.map_comp, Iso.inv_hom_id_app, Functor.map_id]
    rw [hτ v₀]
    simp only [Category.assoc]
    rw [reassoc_of% hΦθ]
    simp only [Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
  -- `τ` is natural in `v₀`.
  have hτnat : ∀ {x y : U₀} (a : x ⟶ y),
      τ x ≫ Φ.map (P.map (B.map a)) = yoneda.map (b.map (P.map (B.map a))) ≫ τ y := by
    intro x y a
    have hΦθ : Φ.map (θ.inv.app x) ≫ Φ.map (P.map (B.map a)) =
        Φ.map (A.map (P₀.map a)) ≫ Φ.map (θ.inv.app y) := by
      simp only [← Φ.map_comp, hθinv a]
    have hψa : ψ.inv.app (P₀.obj x) ≫ Φ.map (A.map (P₀.map a)) =
        Φ₀.map (P₀.map a) ≫ ψ.inv.app (P₀.obj y) := (hψinv (P₀.map a)).symm
    have e1 : b.map (θ.hom.app x) ≫ b.map (A.map (P₀.map a)) =
        b.map (P.map (B.map a)) ≫ b.map (θ.hom.app y) := by
      rw [← b.map_comp, ← b.map_comp, hθhom a]
    have hβθ : (b.map (θ.hom.app x) ≫ β.hom.app (P₀.obj x)) ≫ b₀.map (P₀.map a) =
        b.map (P.map (B.map a)) ≫ b.map (θ.hom.app y) ≫ β.hom.app (P₀.obj y) := by
      rw [Category.assoc, ← hβhom (P₀.map a),
        ← Category.assoc (b.map (θ.hom.app x)) (b.map (A.map (P₀.map a))) (β.hom.app (P₀.obj y)),
        e1, Category.assoc]
    calc τ x ≫ Φ.map (P.map (B.map a))
        = yoneda.map (b.map (θ.hom.app x) ≫ β.hom.app (P₀.obj x)) ≫ F₀.sec x ≫
            ψ.inv.app (P₀.obj x) ≫ Φ.map (A.map (P₀.map a)) ≫ Φ.map (θ.inv.app y) := by
          rw [hτ x]
          simp only [Category.assoc]
          rw [hΦθ]
      _ = yoneda.map (b.map (θ.hom.app x) ≫ β.hom.app (P₀.obj x)) ≫ F₀.sec x ≫
            Φ₀.map (P₀.map a) ≫ ψ.inv.app (P₀.obj y) ≫ Φ.map (θ.inv.app y) := by
          rw [reassoc_of% hψa]
      _ = yoneda.map (b.map (θ.hom.app x) ≫ β.hom.app (P₀.obj x)) ≫
            yoneda.map (b₀.map (P₀.map a)) ≫ F₀.sec y ≫ ψ.inv.app (P₀.obj y) ≫
            Φ.map (θ.inv.app y) := by
          rw [reassoc_of% (F₀.nat a)]
      _ = yoneda.map (b.map (P.map (B.map a))) ≫ τ y := by
          rw [hτ y]
          simp only [← Category.assoc, ← yoneda.map_comp, hβθ]
  -- `τ` is a section over `p`.
  have hτover : ∀ v₀ : U₀, τ v₀ ≫ p.app (P.obj (B.obj v₀)) = 𝟙 _ := by
    intro v₀
    have hψinvp : ψ.inv.app (P₀.obj v₀) ≫ p.app (A.obj (P₀.obj v₀)) =
        p₀.app (P₀.obj v₀) ≫ yoneda.map (β.inv.app (P₀.obj v₀)) := by
      calc ψ.inv.app (P₀.obj v₀) ≫ p.app (A.obj (P₀.obj v₀))
          = ψ.inv.app (P₀.obj v₀) ≫ p.app (A.obj (P₀.obj v₀)) ≫
              yoneda.map (β.hom.app (P₀.obj v₀)) ≫ yoneda.map (β.inv.app (P₀.obj v₀)) := by
            simp [← yoneda.map_comp]
        _ = p₀.app (P₀.obj v₀) ≫ yoneda.map (β.inv.app (P₀.obj v₀)) := by
            rw [reassoc_of% (hp (P₀.obj v₀)),
              reassoc_of% (Iso.inv_hom_id_app ψ (P₀.obj v₀))]
    have hpθinv : Φ.map (θ.inv.app v₀) ≫ p.app (P.obj (B.obj v₀)) =
        p.app (A.obj (P₀.obj v₀)) ≫ yoneda.map (b.map (θ.inv.app v₀)) := by
      have h := p.naturality (θ.inv.app v₀)
      simpa only [Functor.comp_map, Functor.comp_obj] using h
    have harg : ((b.map (θ.hom.app v₀) ≫ β.hom.app (P₀.obj v₀)) ≫ β.inv.app (P₀.obj v₀)) ≫
        b.map (θ.inv.app v₀) = 𝟙 _ := by
      simp [← b.map_comp]
    calc τ v₀ ≫ p.app (P.obj (B.obj v₀))
        = yoneda.map (b.map (θ.hom.app v₀) ≫ β.hom.app (P₀.obj v₀)) ≫ F₀.sec v₀ ≫
            ψ.inv.app (P₀.obj v₀) ≫ Φ.map (θ.inv.app v₀) ≫ p.app (P.obj (B.obj v₀)) := by
          rw [hτ v₀]
          simp only [Category.assoc]
      _ = yoneda.map (b.map (θ.hom.app v₀) ≫ β.hom.app (P₀.obj v₀)) ≫ F₀.sec v₀ ≫
            ψ.inv.app (P₀.obj v₀) ≫ p.app (A.obj (P₀.obj v₀)) ≫
            yoneda.map (b.map (θ.inv.app v₀)) := by
          rw [hpθinv]
      _ = yoneda.map (b.map (θ.hom.app v₀) ≫ β.hom.app (P₀.obj v₀)) ≫ F₀.sec v₀ ≫
            p₀.app (P₀.obj v₀) ≫ yoneda.map (β.inv.app (P₀.obj v₀)) ≫
            yoneda.map (b.map (θ.inv.app v₀)) := by
          rw [reassoc_of% hψinvp]
      _ = yoneda.map (b.map (θ.hom.app v₀) ≫ β.hom.app (P₀.obj v₀)) ≫
            yoneda.map (β.inv.app (P₀.obj v₀)) ≫ yoneda.map (b.map (θ.inv.app v₀)) := by
          rw [reassoc_of% (F₀.over v₀)]
      _ = 𝟙 _ := by
          simp only [← Category.assoc, ← yoneda.map_comp, harg, Functor.map_id]
  -- Conjugating a `τ`-level equation by preimage isos gives the `σ`-level equation, and back.
  have hτtoσ : ∀ {w w' : U₀} {x x' : U} (u : B.obj w ≅ x) (u' : B.obj w' ≅ x')
      (t : P.obj x ⟶ P.obj x'),
      τ w ≫ Φ.map (P.map u.hom ≫ t ≫ P.map u'.inv) =
        yoneda.map (b.map (P.map u.hom ≫ t ≫ P.map u'.inv)) ≫ τ w' →
      yoneda.map (b.map (P.map u.inv)) ≫ τ w ≫ Φ.map (P.map u.hom) ≫ Φ.map t =
        yoneda.map (b.map t) ≫ yoneda.map (b.map (P.map u'.inv)) ≫ τ w' ≫
          Φ.map (P.map u'.hom) := by
    intro w w' x x' u u' t hτt
    calc yoneda.map (b.map (P.map u.inv)) ≫ τ w ≫ Φ.map (P.map u.hom) ≫ Φ.map t
        = yoneda.map (b.map (P.map u.inv)) ≫ τ w ≫
            Φ.map (P.map u.hom ≫ t ≫ P.map u'.inv) ≫ Φ.map (P.map u'.hom) := by
          simp only [Category.assoc, ← Φ.map_comp, ← P.map_comp, Iso.inv_hom_id, Functor.map_id,
            Category.comp_id]
      _ = yoneda.map (b.map (P.map u.inv)) ≫
            yoneda.map (b.map (P.map u.hom ≫ t ≫ P.map u'.inv)) ≫ τ w' ≫
            Φ.map (P.map u'.hom) := by
          rw [reassoc_of% hτt]
      _ = yoneda.map (b.map t) ≫ yoneda.map (b.map (P.map u'.inv)) ≫ τ w' ≫
            Φ.map (P.map u'.hom) := by
          simp only [← Category.assoc, ← yoneda.map_comp, ← b.map_comp, ← P.map_comp,
            Iso.inv_hom_id, Functor.map_id, Category.id_comp]
  have hσtoτ : ∀ {w w' : U₀} {x x' : U} (u : B.obj w ≅ x) (u' : B.obj w' ≅ x')
      (t : P.obj x ⟶ P.obj x'),
      yoneda.map (b.map (P.map u.inv)) ≫ τ w ≫ Φ.map (P.map u.hom) ≫ Φ.map t =
        yoneda.map (b.map t) ≫ yoneda.map (b.map (P.map u'.inv)) ≫ τ w' ≫
          Φ.map (P.map u'.hom) →
      τ w ≫ Φ.map (P.map u.hom ≫ t ≫ P.map u'.inv) =
        yoneda.map (b.map (P.map u.hom ≫ t ≫ P.map u'.inv)) ≫ τ w' := by
    intro w w' x x' u u' t hσt
    calc τ w ≫ Φ.map (P.map u.hom ≫ t ≫ P.map u'.inv)
        = yoneda.map (b.map (P.map u.hom)) ≫ yoneda.map (b.map (P.map u.inv)) ≫ τ w ≫
            Φ.map (P.map u.hom) ≫ Φ.map t ≫ Φ.map (P.map u'.inv) := by
          simp only [← Φ.map_comp, ← P.map_comp, Iso.inv_hom_id, Functor.map_id,
            Category.comp_id]
          simp only [← Category.assoc, ← yoneda.map_comp, ← b.map_comp, ← P.map_comp,
            Iso.hom_inv_id, Functor.map_id, Category.id_comp]
      _ = yoneda.map (b.map (P.map u.hom)) ≫ yoneda.map (b.map t) ≫
            yoneda.map (b.map (P.map u'.inv)) ≫ τ w' ≫ Φ.map (P.map u'.hom) ≫
            Φ.map (P.map u'.inv) := by
          rw [reassoc_of% hσt]
      _ = yoneda.map (b.map (P.map u.hom ≫ t ≫ P.map u'.inv)) ≫ τ w' := by
          simp only [← Φ.map_comp, ← P.map_comp, Iso.hom_inv_id, Functor.map_id,
            Category.comp_id]
          simp only [← Category.assoc, ← yoneda.map_comp, ← b.map_comp, ← P.map_comp]
  -- `σ` agrees with `τ` on objects in the image of `B`.
  have hσB : ∀ v₀ : U₀, σ (B.obj v₀) = τ v₀ := by
    intro v₀
    have hBa0 : B.map (B.preimageIso (B.objObjPreimageIso (B.obj v₀))).hom =
        (B.objObjPreimageIso (B.obj v₀)).hom := by
      rw [Functor.preimageIso_hom]
      exact CategoryTheory.Functor.map_preimage B _
    have hτu : τ (B.objPreimage (B.obj v₀)) ≫
        Φ.map (P.map (B.objObjPreimageIso (B.obj v₀)).hom) =
        yoneda.map (b.map (P.map (B.objObjPreimageIso (B.obj v₀)).hom)) ≫ τ v₀ := by
      have h := hτnat (B.preimageIso (B.objObjPreimageIso (B.obj v₀))).hom
      rw [hBa0] at h
      exact h
    calc σ (B.obj v₀)
        = yoneda.map (b.map (P.map (B.objObjPreimageIso (B.obj v₀)).inv)) ≫
            τ (B.objPreimage (B.obj v₀)) ≫
            Φ.map (P.map (B.objObjPreimageIso (B.obj v₀)).hom) := hσ _
      _ = yoneda.map (b.map (P.map (B.objObjPreimageIso (B.obj v₀)).inv)) ≫
            yoneda.map (b.map (P.map (B.objObjPreimageIso (B.obj v₀)).hom)) ≫ τ v₀ := by
          rw [hτu]
      _ = τ v₀ := by
          simp only [← Category.assoc, ← yoneda.map_comp, ← b.map_comp, ← P.map_comp,
            Iso.inv_hom_id, Functor.map_id, Category.id_comp]
  -- `σ` is natural.
  have hσnat : ∀ {x x' : U} (a : x ⟶ x'),
      σ x ≫ Φ.map (P.map a) = yoneda.map (b.map (P.map a)) ≫ σ x' := by
    intro x x' a
    have hk0 : B.map (B.preimage ((B.objObjPreimageIso x).hom ≫ a ≫
        (B.objObjPreimageIso x').inv)) =
        (B.objObjPreimageIso x).hom ≫ a ≫ (B.objObjPreimageIso x').inv :=
      CategoryTheory.Functor.map_preimage B _
    have hτk := hτnat (B.preimage ((B.objObjPreimageIso x).hom ≫ a ≫
      (B.objObjPreimageIso x').inv))
    rw [hk0] at hτk
    have hτt : τ (B.objPreimage x) ≫
        Φ.map (P.map (B.objObjPreimageIso x).hom ≫ P.map a ≫
          P.map (B.objObjPreimageIso x').inv) =
        yoneda.map (b.map (P.map (B.objObjPreimageIso x).hom ≫ P.map a ≫
          P.map (B.objObjPreimageIso x').inv)) ≫ τ (B.objPreimage x') := by
      simpa only [← P.map_comp] using hτk
    rw [hσ x, hσ x']
    simp only [Category.assoc]
    exact hτtoσ (B.objObjPreimageIso x) (B.objObjPreimageIso x') (P.map a) hτt
  -- `σ` is a section over `p`.
  have hσover : ∀ v : U, σ v ≫ p.app (P.obj v) = 𝟙 _ := by
    intro x
    have hpnat : Φ.map (P.map (B.objObjPreimageIso x).hom) ≫ p.app (P.obj x) =
        p.app (P.obj (B.obj (B.objPreimage x))) ≫
          yoneda.map (b.map (P.map (B.objObjPreimageIso x).hom)) := by
      have h := p.naturality (P.map (B.objObjPreimageIso x).hom)
      simpa only [Functor.comp_map, Functor.comp_obj] using h
    calc σ x ≫ p.app (P.obj x)
        = yoneda.map (b.map (P.map (B.objObjPreimageIso x).inv)) ≫ τ (B.objPreimage x) ≫
            Φ.map (P.map (B.objObjPreimageIso x).hom) ≫ p.app (P.obj x) := by
          rw [hσ x]
          simp only [Category.assoc]
      _ = yoneda.map (b.map (P.map (B.objObjPreimageIso x).inv)) ≫ τ (B.objPreimage x) ≫
            p.app (P.obj (B.obj (B.objPreimage x))) ≫
            yoneda.map (b.map (P.map (B.objObjPreimageIso x).hom)) := by
          rw [hpnat]
      _ = yoneda.map (b.map (P.map (B.objObjPreimageIso x).inv)) ≫
            yoneda.map (b.map (P.map (B.objObjPreimageIso x).hom)) := by
          rw [reassoc_of% (hτover (B.objPreimage x))]
      _ = 𝟙 _ := by
          simp only [← Category.assoc, ← yoneda.map_comp, ← b.map_comp, ← P.map_comp,
            Iso.inv_hom_id, Functor.map_id, Category.id_comp]
  -- Every respecting arrow lifts uniquely.
  have hσlift : ∀ {x x' : U} (t : P.obj x ⟶ P.obj x'),
      σ x ≫ Φ.map t = yoneda.map (b.map t) ≫ σ x' → ∃! a : x ⟶ x', P.map a = t := by
    intro x x' t ht
    have ht2 := ht
    rw [hσ x, hσ x'] at ht2
    simp only [Category.assoc] at ht2
    have hsτ := hσtoτ (B.objObjPreimageIso x) (B.objObjPreimageIso x') t ht2
    obtain ⟨s, hs⟩ : ∃ s : P₀.obj (B.objPreimage x) ⟶ P₀.obj (B.objPreimage x'),
        A.map s = θ.inv.app (B.objPreimage x) ≫
          (P.map (B.objObjPreimageIso x).hom ≫ t ≫ P.map (B.objObjPreimageIso x').inv) ≫
          θ.hom.app (B.objPreimage x') :=
      ⟨A.preimage _, CategoryTheory.Functor.map_preimage A _⟩
    have hθs : θ.hom.app (B.objPreimage x) ≫ A.map s =
        (P.map (B.objObjPreimageIso x).hom ≫ t ≫ P.map (B.objObjPreimageIso x').inv) ≫
          θ.hom.app (B.objPreimage x') := by
      rw [hs, ← Category.assoc (θ.hom.app (B.objPreimage x)) (θ.inv.app (B.objPreimage x))
          ((P.map (B.objObjPreimageIso x).hom ≫ t ≫ P.map (B.objObjPreimageIso x').inv) ≫
            θ.hom.app (B.objPreimage x')), Iso.hom_inv_id_app, Category.id_comp]
    have hsrespect : F₀.sec (B.objPreimage x) ≫ Φ₀.map s =
        yoneda.map (b₀.map s) ≫ F₀.sec (B.objPreimage x') := by
      have harg : b.map (P.map (B.objObjPreimageIso x).hom ≫ t ≫
            P.map (B.objObjPreimageIso x').inv) ≫ b.map (θ.hom.app (B.objPreimage x')) ≫
          β.hom.app (P₀.obj (B.objPreimage x')) =
          b.map (θ.hom.app (B.objPreimage x)) ≫ β.hom.app (P₀.obj (B.objPreimage x)) ≫
            b₀.map s := by
        calc b.map (P.map (B.objObjPreimageIso x).hom ≫ t ≫
              P.map (B.objObjPreimageIso x').inv) ≫ b.map (θ.hom.app (B.objPreimage x')) ≫
            β.hom.app (P₀.obj (B.objPreimage x'))
            = (b.map (P.map (B.objObjPreimageIso x).hom ≫ t ≫
                P.map (B.objObjPreimageIso x').inv) ≫ b.map (θ.hom.app (B.objPreimage x'))) ≫
              β.hom.app (P₀.obj (B.objPreimage x')) := by
              rw [← Category.assoc]
          _ = b.map (θ.hom.app (B.objPreimage x) ≫ A.map s) ≫
                β.hom.app (P₀.obj (B.objPreimage x')) := by
              rw [← b.map_comp, hθs]
          _ = b.map (θ.hom.app (B.objPreimage x)) ≫ β.hom.app (P₀.obj (B.objPreimage x)) ≫
                b₀.map s := by
              rw [b.map_comp, Category.assoc, hβhom s]
      apply (cancel_epi (yoneda.map (b.map (θ.hom.app (B.objPreimage x)) ≫
        β.hom.app (P₀.obj (B.objPreimage x))))).mp
      calc yoneda.map (b.map (θ.hom.app (B.objPreimage x)) ≫
              β.hom.app (P₀.obj (B.objPreimage x))) ≫
            (F₀.sec (B.objPreimage x) ≫ Φ₀.map s)
          = τ (B.objPreimage x) ≫ Φ.map (θ.hom.app (B.objPreimage x)) ≫
              ψ.hom.app (P₀.obj (B.objPreimage x)) ≫ Φ₀.map s := by
            rw [reassoc_of% (hstar (B.objPreimage x))]
        _ = τ (B.objPreimage x) ≫ Φ.map (θ.hom.app (B.objPreimage x)) ≫ Φ.map (A.map s) ≫
              ψ.hom.app (P₀.obj (B.objPreimage x')) := by
            rw [← hψhom s]
        _ = τ (B.objPreimage x) ≫
              Φ.map (P.map (B.objObjPreimageIso x).hom ≫ t ≫
                P.map (B.objObjPreimageIso x').inv) ≫
              Φ.map (θ.hom.app (B.objPreimage x')) ≫
              ψ.hom.app (P₀.obj (B.objPreimage x')) := by
            have hΦs : Φ.map (θ.hom.app (B.objPreimage x)) ≫ Φ.map (A.map s) =
                Φ.map (P.map (B.objObjPreimageIso x).hom ≫ t ≫
                  P.map (B.objObjPreimageIso x').inv) ≫
                  Φ.map (θ.hom.app (B.objPreimage x')) := by
              simp only [← Φ.map_comp, hθs]
            rw [reassoc_of% hΦs]
        _ = yoneda.map (b.map (P.map (B.objObjPreimageIso x).hom ≫ t ≫
              P.map (B.objObjPreimageIso x').inv)) ≫ τ (B.objPreimage x') ≫
              Φ.map (θ.hom.app (B.objPreimage x')) ≫
              ψ.hom.app (P₀.obj (B.objPreimage x')) := by
            rw [reassoc_of% hsτ]
        _ = yoneda.map (b.map (P.map (B.objObjPreimageIso x).hom ≫ t ≫
              P.map (B.objObjPreimageIso x').inv)) ≫
              yoneda.map (b.map (θ.hom.app (B.objPreimage x')) ≫
                β.hom.app (P₀.obj (B.objPreimage x'))) ≫ F₀.sec (B.objPreimage x') := by
            rw [← hstar (B.objPreimage x')]
        _ = yoneda.map (b.map (θ.hom.app (B.objPreimage x)) ≫
              β.hom.app (P₀.obj (B.objPreimage x))) ≫
              (yoneda.map (b₀.map s) ≫ F₀.sec (B.objPreimage x')) := by
            simp only [← Category.assoc, ← yoneda.map_comp]
            simp only [Category.assoc, harg]
    obtain ⟨a0, ha0, ha0u⟩ := F₀.lift s hsrespect
    have hPB : P.map (B.map a0) =
        P.map (B.objObjPreimageIso x).hom ≫ t ≫ P.map (B.objObjPreimageIso x').inv := by
      apply (cancel_mono (θ.hom.app (B.objPreimage x'))).mp
      calc P.map (B.map a0) ≫ θ.hom.app (B.objPreimage x')
          = θ.hom.app (B.objPreimage x) ≫ A.map (P₀.map a0) := hθhom a0
        _ = θ.hom.app (B.objPreimage x) ≫ A.map s := by rw [ha0]
        _ = (P.map (B.objObjPreimageIso x).hom ≫ t ≫ P.map (B.objObjPreimageIso x').inv) ≫
              θ.hom.app (B.objPreimage x') := hθs
    refine ⟨(B.objObjPreimageIso x).inv ≫ B.map a0 ≫ (B.objObjPreimageIso x').hom, ?_, ?_⟩
    · calc P.map ((B.objObjPreimageIso x).inv ≫ B.map a0 ≫ (B.objObjPreimageIso x').hom)
          = P.map (B.objObjPreimageIso x).inv ≫ P.map (B.map a0) ≫
              P.map (B.objObjPreimageIso x').hom := by
            simp only [P.map_comp]
        _ = t := by
            rw [hPB]
            simp only [Category.assoc, ← P.map_comp, Iso.inv_hom_id, Functor.map_id,
              Category.comp_id]
            simp only [← Category.assoc, ← P.map_comp, Iso.inv_hom_id, Functor.map_id,
              Category.id_comp]
    · intro a' ha'
      have hBa0' : B.map (B.preimage ((B.objObjPreimageIso x).hom ≫ a' ≫
          (B.objObjPreimageIso x').inv)) =
          (B.objObjPreimageIso x).hom ≫ a' ≫ (B.objObjPreimageIso x').inv :=
        CategoryTheory.Functor.map_preimage B _
      have hP0a0' : P₀.map (B.preimage ((B.objObjPreimageIso x).hom ≫ a' ≫
          (B.objObjPreimageIso x').inv)) = s := by
        apply CategoryTheory.Functor.Faithful.map_injective (F := A)
        apply (cancel_epi (θ.hom.app (B.objPreimage x))).mp
        calc θ.hom.app (B.objPreimage x) ≫
              A.map (P₀.map (B.preimage ((B.objObjPreimageIso x).hom ≫ a' ≫
                (B.objObjPreimageIso x').inv)))
            = P.map (B.map (B.preimage ((B.objObjPreimageIso x).hom ≫ a' ≫
                (B.objObjPreimageIso x').inv))) ≫ θ.hom.app (B.objPreimage x') :=
              (hθhom _).symm
          _ = (P.map (B.objObjPreimageIso x).hom ≫ t ≫
                P.map (B.objObjPreimageIso x').inv) ≫ θ.hom.app (B.objPreimage x') := by
              simp only [hBa0', P.map_comp, ha']
          _ = θ.hom.app (B.objPreimage x) ≫ A.map s := hθs.symm
      have ha0' : B.preimage ((B.objObjPreimageIso x).hom ≫ a' ≫
          (B.objObjPreimageIso x').inv) = a0 := ha0u _ hP0a0'
      calc a' = (B.objObjPreimageIso x).inv ≫
            B.map (B.preimage ((B.objObjPreimageIso x).hom ≫ a' ≫
              (B.objObjPreimageIso x').inv)) ≫ (B.objObjPreimageIso x').hom := by
            rw [hBa0']
            simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
        _ = (B.objObjPreimageIso x).inv ≫ B.map a0 ≫ (B.objObjPreimageIso x').hom := by
            rw [ha0']
  -- Every section of a restriction arises.
  have hσexist : ∀ (z : M) {T : S} (q : yoneda.obj T ⟶ Φ.obj z),
      ∃ (x : U) (e : T ≅ b.obj (P.obj x)) (c : P.obj x ⟶ z),
        yoneda.map e.hom ≫ σ x ≫ Φ.map c = q := by
    intro z T q
    obtain ⟨v0, e0, c0, hc0⟩ := F₀.exist (A.objPreimage z)
      (q ≫ Φ.map (A.objObjPreimageIso z).inv ≫ ψ.hom.app (A.objPreimage z))
    have hargY : (e0.hom ≫ β.inv.app (P₀.obj v0) ≫ b.map (θ.inv.app v0)) ≫
        (b.map (θ.hom.app v0) ≫ β.hom.app (P₀.obj v0)) = e0.hom := by
      simp only [Category.assoc]
      rw [← Category.assoc (b.map (θ.inv.app v0)) (b.map (θ.hom.app v0))
          (β.hom.app (P₀.obj v0)), ← b.map_comp, Iso.inv_hom_id_app, Functor.map_id,
        Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
    have hargΦ : θ.inv.app v0 ≫
        (θ.hom.app v0 ≫ A.map c0 ≫ (A.objObjPreimageIso z).hom) =
        A.map c0 ≫ (A.objObjPreimageIso z).hom := by
      rw [← Category.assoc (θ.inv.app v0) (θ.hom.app v0)
        (A.map c0 ≫ (A.objObjPreimageIso z).hom), Iso.inv_hom_id_app, Category.id_comp]
    refine ⟨B.obj v0, ⟨e0.hom ≫ β.inv.app (P₀.obj v0) ≫ b.map (θ.inv.app v0),
        b.map (θ.hom.app v0) ≫ β.hom.app (P₀.obj v0) ≫ e0.inv, ?_, ?_⟩,
      θ.hom.app v0 ≫ A.map c0 ≫ (A.objObjPreimageIso z).hom, ?_⟩
    · simp only [Category.assoc]
      rw [← Category.assoc (b.map (θ.inv.app v0)) (b.map (θ.hom.app v0))
          (β.hom.app (P₀.obj v0) ≫ e0.inv), ← b.map_comp, Iso.inv_hom_id_app, Functor.map_id,
        Category.id_comp, reassoc_of% (Iso.inv_hom_id_app β (P₀.obj v0)), e0.hom_inv_id]
    · simp only [Category.assoc]
      rw [reassoc_of% (Iso.inv_hom_id e0), reassoc_of% (Iso.hom_inv_id_app β (P₀.obj v0)),
        ← b.map_comp, Iso.hom_inv_id_app]
      exact CategoryTheory.Functor.map_id _ _
    · show yoneda.map (e0.hom ≫ β.inv.app (P₀.obj v0) ≫ b.map (θ.inv.app v0)) ≫
          σ (B.obj v0) ≫
          Φ.map (θ.hom.app v0 ≫ A.map c0 ≫ (A.objObjPreimageIso z).hom) = q
      calc yoneda.map (e0.hom ≫ β.inv.app (P₀.obj v0) ≫ b.map (θ.inv.app v0)) ≫
            σ (B.obj v0) ≫ Φ.map (θ.hom.app v0 ≫ A.map c0 ≫ (A.objObjPreimageIso z).hom)
          = yoneda.map (e0.hom ≫ β.inv.app (P₀.obj v0) ≫ b.map (θ.inv.app v0)) ≫ τ v0 ≫
              Φ.map (θ.hom.app v0 ≫ A.map c0 ≫ (A.objObjPreimageIso z).hom) := by
            rw [hσB v0]
        _ = yoneda.map ((e0.hom ≫ β.inv.app (P₀.obj v0) ≫ b.map (θ.inv.app v0)) ≫
              (b.map (θ.hom.app v0) ≫ β.hom.app (P₀.obj v0))) ≫ F₀.sec v0 ≫
              ψ.inv.app (P₀.obj v0) ≫
              Φ.map (θ.inv.app v0 ≫
                (θ.hom.app v0 ≫ A.map c0 ≫ (A.objObjPreimageIso z).hom)) := by
            rw [hτ v0]
            simp only [Category.assoc, ← Φ.map_comp]
            simp only [← Category.assoc, ← yoneda.map_comp]
        _ = yoneda.map e0.hom ≫ F₀.sec v0 ≫ ψ.inv.app (P₀.obj v0) ≫ Φ.map (A.map c0) ≫
              Φ.map (A.objObjPreimageIso z).hom := by
            rw [hargY, hargΦ, Φ.map_comp]
        _ = q ≫ Φ.map (A.objObjPreimageIso z).inv ≫ ψ.hom.app (A.objPreimage z) ≫
              ψ.inv.app (A.objPreimage z) ≫ Φ.map (A.objObjPreimageIso z).hom := by
            rw [← reassoc_of% (hψinv c0), reassoc_of% hc0]
        _ = q := by
            rw [reassoc_of% (Iso.hom_inv_id_app ψ (A.objPreimage z)), ← Φ.map_comp,
              Iso.inv_hom_id, Functor.map_id, Category.comp_id]
  refine ⟨{ sec := σ, over := hσover, nat := hσnat, lift := hσlift, exist := hσexist }, ?_⟩
  intro v₀
  show σ (B.obj v₀) ≫ Φ.map (θ.hom.app v₀) ≫ ψ.hom.app (P₀.obj v₀) = _
  rw [hσB v₀]
  exact (hstar v₀).symm

end HodgeAtoms.Stack
