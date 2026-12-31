module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import HodgeAtoms.Nodes.«def».stack_layer.filtered_bicolimit_of_stacks_public.IsFilteredStackBicolimit

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms

/-- A bicolimit in pseudofunctors induces a stack bicolimit by postcomposition
with the stackification unit, whose comparison cells are those of the given cocone
whiskered by the unit. -/
theorem stackificationOfBicolimitCocone_spec
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {I : Type z} [Category.{w} I] [IsFiltered I]
    (D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn (C := C) J)
    (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (hQ : ∀ U : Cᵒᵖ, IsGroupoid (Q.obj ⟨U⟩))
    (q : BicategoricalCocone
      (D.comp ((Bicategory.InducedBicategory.forget :
        StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
          (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Q)
    (hq : q.IsBicolimit)
    (S : Stackification J Q hQ) :
    ∃ p : BicategoricalCocone D S.stack, IsFilteredStackBicolimit J D S q.leg p ∧
      ∀ {i j : I} (a : i ⟶ j),
        HEq (p.compare a).hom.hom
          ((α_ ((D.comp ((Bicategory.InducedBicategory.forget :
              StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
                (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)).map ⟨a⟩)
              (q.leg j) S.η).inv ≫ (q.compare a).hom ▷ S.η) := by
  let U := (Bicategory.InducedBicategory.forget :
    StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
      (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor
  have hmapId : ∀ i : I, ((D.comp U).mapId ⟨i⟩).hom = (D.mapId ⟨i⟩).hom.hom := by
    intro i
    change ((D.mapId ⟨i⟩).hom.hom ≫ (eqToIso _).hom) = (D.mapId ⟨i⟩).hom.hom
    simp
  have hmapComp : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k),
      ((D.comp U).mapComp (show (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩ from ⟨f⟩)
        (show (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨k⟩ from ⟨g⟩)).hom =
      (D.mapComp (show (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩ from ⟨f⟩)
        (show (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨k⟩ from ⟨g⟩)).hom.hom := by
    intro i j k f g
    change ((D.mapComp ⟨f⟩ ⟨g⟩).hom.hom ≫ (eqToIso _).hom) = (D.mapComp ⟨f⟩ ⟨g⟩).hom.hom
    simp
  have hcmp_id : ∀ {X Y Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      {d : X ⟶ X} (μ : d ⟶ 𝟙 X) (l : X ⟶ Y) (η : Y ⟶ Z)
      {c : d ≫ l ⟶ l} (_ : c = μ ▷ l ≫ (λ_ l).hom),
      (α_ d l η).inv ≫ c ▷ η = μ ▷ (l ≫ η) ≫ (λ_ (l ≫ η)).hom := by
    intro X Y Z d μ l η c hc
    rw [hc, Bicategory.comp_whiskerRight, ← Category.assoc,
      ← Bicategory.associator_inv_naturality_left, Category.assoc]
    congr 1
    rw [← cancel_epi (λ_ (l ≫ η)).inv, Iso.inv_hom_id, Bicategory.leftUnitor_comp_inv]
    simp
  have hcmp_comp : ∀ {X₀ X₁ X₂ Y Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      {d₀₁ : X₀ ⟶ X₁} {d₁₂ : X₁ ⟶ X₂} {d₀₂ : X₀ ⟶ X₂}
      (μ : d₀₂ ⟶ d₀₁ ≫ d₁₂) (l₀ : X₀ ⟶ Y) (l₁ : X₁ ⟶ Y) (l₂ : X₂ ⟶ Y) (η : Y ⟶ Z)
      {c₀₁ : d₀₁ ≫ l₁ ⟶ l₀} {c₁₂ : d₁₂ ≫ l₂ ⟶ l₁} {c₀₂ : d₀₂ ≫ l₂ ⟶ l₀}
      (_ : c₀₂ = μ ▷ l₂ ≫ (α_ d₀₁ d₁₂ l₂).hom ≫ d₀₁ ◁ c₁₂ ≫ c₀₁),
      (α_ d₀₂ l₂ η).inv ≫ c₀₂ ▷ η =
        μ ▷ (l₂ ≫ η) ≫ (α_ d₀₁ d₁₂ (l₂ ≫ η)).hom ≫
          d₀₁ ◁ ((α_ d₁₂ l₂ η).inv ≫ c₁₂ ▷ η) ≫
          (α_ d₀₁ l₁ η).inv ≫ c₀₁ ▷ η := by
    intro X₀ X₁ X₂ Y Z d₀₁ d₁₂ d₀₂ μ l₀ l₁ l₂ η c₀₁ c₁₂ c₀₂ hc
    rw [hc]
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← Category.assoc _ ((μ ▷ l₂) ▷ η), ← Bicategory.associator_inv_naturality_left,
      Category.assoc]
    congr 1
    have hpent :
        (α_ (d₀₁ ≫ d₁₂) l₂ η).inv ≫ (α_ d₀₁ d₁₂ l₂).hom ▷ η =
          (α_ d₀₁ d₁₂ (l₂ ≫ η)).hom ≫ d₀₁ ◁ (α_ d₁₂ l₂ η).inv ≫ (α_ d₀₁ (d₁₂ ≫ l₂) η).inv := by
      rw [Iso.inv_comp_eq]
      calc
        (α_ d₀₁ d₁₂ l₂).hom ▷ η
            = ((α_ d₀₁ d₁₂ l₂).hom ▷ η ≫ (α_ d₀₁ (d₁₂ ≫ l₂) η).hom ≫ d₀₁ ◁ (α_ d₁₂ l₂ η).hom) ≫
                d₀₁ ◁ (α_ d₁₂ l₂ η).inv ≫ (α_ d₀₁ (d₁₂ ≫ l₂) η).inv := by
              simp
        _ = (α_ (d₀₁ ≫ d₁₂) l₂ η).hom ≫ (α_ d₀₁ d₁₂ (l₂ ≫ η)).hom ≫
              d₀₁ ◁ (α_ d₁₂ l₂ η).inv ≫ (α_ d₀₁ (d₁₂ ≫ l₂) η).inv := by
              rw [Bicategory.pentagon]
              simp only [Category.assoc]
    rw [← Category.assoc _ ((α_ d₀₁ d₁₂ l₂).hom ▷ η), hpent]
    simp only [Category.assoc]
    congr 2
    rw [← Category.assoc _ ((d₀₁ ◁ c₁₂) ▷ η), ← Bicategory.associator_inv_naturality_middle,
      Category.assoc]
  have hdesc_compat : ∀ {X₀ X₁ Y Z W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      {d : X₀ ⟶ X₁} {l₀ : X₀ ⟶ Y} {l₁ : X₁ ⟶ Y} {η : Y ⟶ Z}
      {f₀ : Y ⟶ W} {f₁ : Z ⟶ W} {r₀ : X₀ ⟶ W} {r₁ : X₁ ⟶ W}
      (c : d ≫ l₁ ⟶ l₀) (ε : η ≫ f₁ ⟶ f₀) (e₀ : l₀ ≫ f₀ ⟶ r₀) (e₁ : l₁ ≫ f₀ ⟶ r₁)
      (rc : d ≫ r₁ ⟶ r₀)
      (_ : c ▷ f₀ ≫ e₀ = (α_ d l₁ f₀).hom ≫ d ◁ e₁ ≫ rc),
      ((α_ d l₁ η).inv ≫ c ▷ η) ▷ f₁ ≫ ((α_ l₀ η f₁).hom ≫ l₀ ◁ ε ≫ e₀) =
        (α_ d (l₁ ≫ η) f₁).hom ≫ d ◁ ((α_ l₁ η f₁).hom ≫ l₁ ◁ ε ≫ e₁) ≫ rc := by
    intro X₀ X₁ Y Z W d l₀ l₁ η f₀ f₁ r₀ r₁ c ε e₀ e₁ rc ha
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← Category.assoc ((c ▷ η) ▷ f₁), Bicategory.associator_naturality_left, Category.assoc,
      ← Category.assoc (c ▷ (η ≫ f₁)), ← Bicategory.whisker_exchange, Category.assoc, ha,
      ← Category.assoc ((d ≫ l₁) ◁ ε), Bicategory.associator_naturality_right]
    simp only [Category.assoc]
    have hpent2 :
        (α_ d l₁ η).inv ▷ f₁ ≫ (α_ (d ≫ l₁) η f₁).hom ≫ (α_ d l₁ (η ≫ f₁)).hom =
          (α_ d (l₁ ≫ η) f₁).hom ≫ d ◁ (α_ l₁ η f₁).hom := by
      rw [← Bicategory.pentagon, ← Category.assoc, ← Category.assoc,
        ← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight,
        Category.id_comp]
    rw [← Category.assoc _ ((α_ (d ≫ l₁) η f₁).hom),
      ← Category.assoc _ ((α_ d l₁ (η ≫ f₁)).hom),
      Category.assoc ((α_ d l₁ η).inv ▷ f₁), hpent2]
    simp only [Category.assoc]
  have hcell_compat : ∀ {X₀ X₁ Y Z W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      {d : X₀ ⟶ X₁} {l₀ : X₀ ⟶ Y} {l₁ : X₁ ⟶ Y} {η : Y ⟶ Z}
      {f g : Z ⟶ W} (c : d ≫ l₁ ⟶ l₀)
      (α₀ : (l₀ ≫ η) ≫ f ⟶ (l₀ ≫ η) ≫ g) (α₁ : (l₁ ≫ η) ≫ f ⟶ (l₁ ≫ η) ≫ g)
      (_ : ((α_ d l₁ η).inv ≫ c ▷ η) ▷ f ≫ α₀ =
        (α_ d (l₁ ≫ η) f).hom ≫ d ◁ α₁ ≫ (α_ d (l₁ ≫ η) g).inv ≫
          ((α_ d l₁ η).inv ≫ c ▷ η) ▷ g),
      c ▷ (η ≫ f) ≫ ((α_ l₀ η f).inv ≫ α₀ ≫ (α_ l₀ η g).hom) =
        (α_ d l₁ (η ≫ f)).hom ≫
          d ◁ ((α_ l₁ η f).inv ≫ α₁ ≫ (α_ l₁ η g).hom) ≫
          (α_ d l₁ (η ≫ g)).inv ≫ c ▷ (η ≫ g) := by
    intro X₀ X₁ Y Z W d l₀ l₁ η f g c α₀ α₁ ha
    simp only [Bicategory.comp_whiskerRight, Category.assoc] at ha
    have hsub : (c ▷ η) ▷ f ≫ α₀ =
        (α_ d l₁ η).hom ▷ f ≫ (α_ d (l₁ ≫ η) f).hom ≫ d ◁ α₁ ≫
          (α_ d (l₁ ≫ η) g).inv ≫ (α_ d l₁ η).inv ▷ g ≫ (c ▷ η) ▷ g := by
      rw [← ha, ← Category.assoc ((α_ d l₁ η).hom ▷ f),
        ← Bicategory.comp_whiskerRight, Iso.hom_inv_id, Bicategory.id_whiskerRight,
        Category.id_comp]
    have hpentL :
        (α_ (d ≫ l₁) η f).inv ≫ (α_ d l₁ η).hom ▷ f ≫ (α_ d (l₁ ≫ η) f).hom =
          (α_ d l₁ (η ≫ f)).hom ≫ d ◁ (α_ l₁ η f).inv := by
      rw [Iso.inv_comp_eq]
      calc
        (α_ d l₁ η).hom ▷ f ≫ (α_ d (l₁ ≫ η) f).hom
            = ((α_ d l₁ η).hom ▷ f ≫ (α_ d (l₁ ≫ η) f).hom ≫ d ◁ (α_ l₁ η f).hom) ≫
                d ◁ (α_ l₁ η f).inv := by
              simp
        _ = (α_ (d ≫ l₁) η f).hom ≫ (α_ d l₁ (η ≫ f)).hom ≫ d ◁ (α_ l₁ η f).inv := by
              rw [Bicategory.pentagon]
              simp only [Category.assoc]
    have hpentR :
        (α_ d (l₁ ≫ η) g).inv ≫ (α_ d l₁ η).inv ▷ g ≫ (α_ (d ≫ l₁) η g).hom =
          d ◁ (α_ l₁ η g).hom ≫ (α_ d l₁ (η ≫ g)).inv := by
      rw [Iso.eq_comp_inv]
      simp only [Category.assoc]
      rw [← Bicategory.pentagon]
      rw [← Category.assoc ((α_ d l₁ η).inv ▷ g), ← Bicategory.comp_whiskerRight,
        Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    calc
      c ▷ (η ≫ f) ≫ ((α_ l₀ η f).inv ≫ α₀ ≫ (α_ l₀ η g).hom)
          = (c ▷ (η ≫ f) ≫ (α_ l₀ η f).inv) ≫ α₀ ≫ (α_ l₀ η g).hom := by
            simp only [Category.assoc]
      _ = (α_ (d ≫ l₁) η f).inv ≫ ((c ▷ η) ▷ f ≫ α₀) ≫ (α_ l₀ η g).hom := by
            rw [Bicategory.associator_inv_naturality_left]
            simp only [Category.assoc]
      _ = ((α_ (d ≫ l₁) η f).inv ≫ (α_ d l₁ η).hom ▷ f ≫ (α_ d (l₁ ≫ η) f).hom) ≫
            d ◁ α₁ ≫
            ((α_ d (l₁ ≫ η) g).inv ≫ (α_ d l₁ η).inv ▷ g ≫ (α_ (d ≫ l₁) η g).hom) ≫
            c ▷ (η ≫ g) := by
            rw [hsub]
            simp only [Category.assoc]
            rw [Bicategory.associator_naturality_left]
      _ = (α_ d l₁ (η ≫ f)).hom ≫
            d ◁ ((α_ l₁ η f).inv ≫ α₁ ≫ (α_ l₁ η g).hom) ≫
            (α_ d l₁ (η ≫ g)).inv ≫ c ▷ (η ≫ g) := by
            rw [hpentL, hpentR]
            simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  have hwhisker_iff : ∀ {X Y Z W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      (l : X ⟶ Y) (η : Y ⟶ Z) {f g : Z ⟶ W} (θ : f ⟶ g)
      (α : (l ≫ η) ≫ f ⟶ (l ≫ η) ≫ g),
      (l ≫ η) ◁ θ = α ↔ l ◁ (η ◁ θ) = (α_ l η f).inv ≫ α ≫ (α_ l η g).hom := by
    intro X Y Z W l η f g θ α
    constructor
    · intro h
      rw [← cancel_epi (α_ l η f).hom]
      calc
        (α_ l η f).hom ≫ l ◁ (η ◁ θ)
            = (l ≫ η) ◁ θ ≫ (α_ l η g).hom :=
              (Bicategory.associator_naturality_right l η θ).symm
        _ = α ≫ (α_ l η g).hom := by rw [h]
        _ = (α_ l η f).hom ≫ (α_ l η f).inv ≫ α ≫ (α_ l η g).hom := by simp
    · intro h
      rw [← cancel_mono (α_ l η g).hom, Bicategory.associator_naturality_right, h]
      simp
  let p : BicategoricalCocone D S.stack :=
    { leg := fun i => Bicategory.InducedBicategory.mkHom (q.leg i ≫ S.η)
      compare := fun {i j} a =>
        Bicategory.InducedBicategory.isoMk
          ((α_ (D.map (show (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩ from ⟨a⟩)).hom (q.leg j) S.η).symm ≪≫
            Bicategory.whiskerRightIso (q.compare a) S.η)
      compare_id := fun i => by
        apply Bicategory.InducedBicategory.hom₂_ext
        exact hcmp_id (D.mapId ⟨i⟩).hom.hom (q.leg i) S.η (by rw [q.compare_id i, hmapId i]; rfl)
      compare_comp := fun {i j k} f g => by
        apply Bicategory.InducedBicategory.hom₂_ext
        exact hcmp_comp (D.mapComp ⟨f⟩ ⟨g⟩).hom.hom (q.leg i) (q.leg j) (q.leg k) S.η
          (by rw [q.compare_comp f g, hmapComp f g]; rfl) }
  refine ⟨p, ⟨fun _ => rfl, ?_, ?_⟩, fun _ => HEq.rfl⟩
  · intro Y r
    let r' : BicategoricalCocone (D.comp U) Y.val :=
      { leg := fun i => (r.leg i).hom
        compare := fun {i j} a =>
          { hom := (r.compare a).hom.hom
            inv := (r.compare a).inv.hom
            hom_inv_id := congrArg Bicategory.InducedBicategory.Hom₂.hom (r.compare a).hom_inv_id
            inv_hom_id := congrArg Bicategory.InducedBicategory.Hom₂.hom (r.compare a).inv_hom_id }
        compare_id := fun i => by
          rw [hmapId i]
          exact congrArg Bicategory.InducedBicategory.Hom₂.hom (r.compare_id i)
        compare_comp := fun {i j k} f g => by
          rw [hmapComp f g]
          exact congrArg Bicategory.InducedBicategory.Hom₂.hom (r.compare_comp f g) }
    obtain ⟨f₀, e₀, he₀⟩ := hq.1 Y.val r'
    have : (Bicategory.precomp Y.val S.η).IsEquivalence := S.universal Y
    let P := Bicategory.precomp Y.val S.η
    let f₁ : S.stack.val ⟶ Y.val := P.objPreimage f₀
    let ε : S.η ≫ f₁ ≅ f₀ := P.objObjPreimageIso f₀
    let f : S.stack ⟶ Y := Bicategory.InducedBicategory.mkHom f₁
    let e : ∀ i : I, p.leg i ≫ f ≅ r.leg i := fun i =>
      Bicategory.InducedBicategory.isoMk
        (α_ (q.leg i) S.η f₁ ≪≫ Bicategory.whiskerLeftIso (q.leg i) ε ≪≫ e₀ i)
    refine ⟨f, e, ?_⟩
    intro i j a
    apply Bicategory.InducedBicategory.hom₂_ext
    exact hdesc_compat (q.compare a).hom ε.hom (e₀ i).hom (e₀ j).hom (r.compare a).hom.hom
      (he₀ i j a)
  · intro Y f g η hη
    have : (Bicategory.precomp Y.val S.η).IsEquivalence := S.universal Y
    let P := Bicategory.precomp Y.val S.η
    let η₀ : ∀ i : I, q.leg i ≫ (S.η ≫ f.hom) ⟶ q.leg i ≫ (S.η ≫ g.hom) := fun i =>
      (α_ (q.leg i) S.η f.hom).inv ≫ (η i).hom ≫ (α_ (q.leg i) S.η g.hom).hom
    have hη₀ : ∀ (i j : I) (a : i ⟶ j),
        (q.compare a).hom ▷ (S.η ≫ f.hom) ≫ η₀ i =
          (α_ ((D.comp U).map ⟨a⟩) (q.leg j) (S.η ≫ f.hom)).hom ≫
            (D.comp U).map ⟨a⟩ ◁ η₀ j ≫
              (α_ ((D.comp U).map ⟨a⟩) (q.leg j) (S.η ≫ g.hom)).inv ≫
                (q.compare a).hom ▷ (S.η ≫ g.hom) := fun i j a =>
      hcell_compat (q.compare a).hom (η i).hom (η j).hom
        (congrArg Bicategory.InducedBicategory.Hom₂.hom (hη i j a))
    obtain ⟨θ₀, hθ₀, hθ₀_uniq⟩ := hq.2 Y.val (S.η ≫ f.hom) (S.η ≫ g.hom) η₀ hη₀
    let θ₁ : f.hom ⟶ g.hom := P.preimage θ₀
    let θ : f ⟶ g := Bicategory.InducedBicategory.mkHom₂ θ₁
    refine ⟨θ, ?_, ?_⟩
    · intro i
      apply Bicategory.InducedBicategory.hom₂_ext
      exact (hwhisker_iff (q.leg i) S.η θ₁ (η i).hom).2 (by
        have hpre : S.η ◁ θ₁ = θ₀ := P.map_preimage θ₀
        rw [hpre, hθ₀ i]
        rfl)
    · intro θ' hθ'
      apply Bicategory.InducedBicategory.hom₂_ext
      have hθ'_map : P.map θ'.hom = θ₀ :=
        hθ₀_uniq (P.map θ'.hom) fun i =>
          (hwhisker_iff (q.leg i) S.η θ'.hom (η i).hom).1
            (congrArg Bicategory.InducedBicategory.Hom₂.hom (hθ' i))
      have hθ_map : P.map θ₁ = θ₀ := P.map_preimage θ₀
      exact P.map_injective (hθ'_map.trans hθ_map.symm)


/-- A bicolimit in pseudofunctors induces a stack bicolimit by postcomposition
with the stackification unit. -/
@[blueprint "stackification_of_bicolimit_cocone"]
theorem stackificationOfBicolimitCocone
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {I : Type z} [Category.{w} I] [IsFiltered I]
    (D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn (C := C) J)
    (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (hQ : ∀ U : Cᵒᵖ, IsGroupoid (Q.obj ⟨U⟩))
    (q : BicategoricalCocone
      (D.comp ((Bicategory.InducedBicategory.forget :
        StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
          (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Q)
    (hq : q.IsBicolimit)
    (S : Stackification J Q hQ) :
    ∃ p : BicategoricalCocone D S.stack, IsFilteredStackBicolimit J D S q.leg p := by
  obtain ⟨p, hp, -⟩ := stackificationOfBicolimitCocone_spec J D Q hQ q hq S
  exact ⟨p, hp⟩

end HodgeAtoms
