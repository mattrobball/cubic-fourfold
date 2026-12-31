module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-! # A presheaf over an algebraic space with algebraic-space base changes is an algebraic space -/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `p : P ⟶ X` be a morphism of presheaves of sets on schemes with `X` an algebraic space.
If for every scheme `Z` and `z : h_Z ⟶ X` the fibre product `P ×_X h_Z` is an algebraic space,
then `P` is an algebraic space. -/
@[blueprint "def.stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space"]
theorem isAlgebraicSpace_of_relative {P X : SchemePresheaf.{u}} (p : P ⟶ X)
    (hX : IsAlgebraicSpace X)
    (h : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ X), ∃ (Y : SchemePresheaf.{u}) (k : Y ⟶ P)
      (q : Y ⟶ yoneda.obj Z), IsPullback k q p z ∧ IsAlgebraicSpace Y) :
    IsAlgebraicSpace P := by
  have hSheaf : Presheaf.IsSheaf Scheme.fppfTopology P := by
    have hXs := (isSheaf_iff_isSheaf_of_type _ _).1 hX.isSheaf
    rw [isSheaf_iff_isSheaf_of_type]
    intro W S hS (x : Presieve.FamilyOfElements P S.arrows) (hx : x.Compatible)
    obtain ⟨ξ, hξ, hξu⟩ := hXs S hS (x.map p) (hx.map p)
    obtain ⟨Y, k, q, hpb, hY⟩ := h W (yonedaEquiv.symm ξ)
    have hYs := (isSheaf_iff_isSheaf_of_type _ _).1 hY.isSheaf
    have hb := fun V : Scheme.{u}ᵒᵖ => (Types.isPullback_iff _ _ _ _).1 (hpb.app V)
    have hz : ∀ {V : Scheme.{u}} (g : V ⟶ W),
        (yonedaEquiv.symm ξ).app (op V) (show (yoneda.obj W).obj (op V) from g) =
          X.map g.op ξ := fun _ => rfl
    have hex : ∀ (V : Scheme.{u}) (g : V ⟶ W) (hg : S.arrows g),
        ∃ y : Y.obj (op V), k.app _ y = x g hg ∧
          q.app _ y = (show (yoneda.obj W).obj (op V) from g) := fun V g hg =>
      (hb (op V)).2.2 (x g hg) (show (yoneda.obj W).obj (op V) from g) (by
        rw [hz]
        exact (hξ g hg).symm)
    choose y hyk hyq using hex
    let yF : Presieve.FamilyOfElements Y S.arrows := fun V (g : V ⟶ W) (hg : S.arrows g) => y V g hg
    have hyc : yF.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro V V' g l hg
      refine (hb (op V')).2.1 _ _ ⟨?_, ?_⟩
      · rw [hyk, NatTrans.naturality_apply k l.op (y _ g hg), hyk]
        exact (Presieve.compatible_iff_sieveCompatible _).1 hx g l hg
      · rw [hyq, NatTrans.naturality_apply q l.op (y _ g hg), hyq]
        rfl
    obtain ⟨η, hη, hηu⟩ := hYs S hS yF hyc
    refine ⟨k.app _ η, fun V g hg => ?_, fun a ha => ?_⟩
    · rw [← NatTrans.naturality_apply k g.op η, hη g hg, hyk]
    · have hpa : p.app _ a = ξ := hξu _ fun V g hg => by
        rw [← NatTrans.naturality_apply p g.op a, ha g hg]
        rfl
      obtain ⟨ya, hya, hyq'⟩ := (hb (op W)).2.2 a
        (show (yoneda.obj W).obj (op W) from 𝟙 W) (by
          rw [hz, hpa]
          simp)
      have : ya = η := hηu ya fun V g hg => (hb (op V)).2.1 _ _ ⟨by
          rw [NatTrans.naturality_apply k g.op ya, hya, ha g hg, hyk], by
          rw [NatTrans.naturality_apply q g.op ya, hyq', hyq]
          exact Category.comp_id g⟩
      rw [← hya, this]
  have hDiag : RepresentableDiagonal P := by
    refine representableDiagonal_iff.2 fun U a V b => ?_
    obtain ⟨W, snd, fst, hW⟩ := hX.representableDiagonal.relativelyRepresentable (a ≫ p) (b ≫ p)
    have hw : (fst ≫ a) ≫ p = (yoneda.map snd ≫ b) ≫ p := by
      simpa only [Category.assoc] using hW.w
    obtain ⟨Y, k, q, hpb, hY⟩ := h W ((fst ≫ a) ≫ p)
    let σ₁ : yoneda.obj W ⟶ Y := hpb.lift (fst ≫ a) (𝟙 _) (by simp)
    let σ₂ : yoneda.obj W ⟶ Y := hpb.lift (yoneda.map snd ≫ b) (𝟙 _) (by simp [hw])
    have h₁k : σ₁ ≫ k = fst ≫ a := hpb.lift_fst _ _ _
    have h₁q : σ₁ ≫ q = 𝟙 _ := hpb.lift_snd _ _ _
    have h₂k : σ₂ ≫ k = yoneda.map snd ≫ b := hpb.lift_fst _ _ _
    have h₂q : σ₂ ≫ q = 𝟙 _ := hpb.lift_snd _ _ _
    obtain ⟨E, e₂, e₁, hE⟩ := hY.representableDiagonal.relativelyRepresentable σ₁ σ₂
    have he : e₁ = yoneda.map e₂ := by
      calc e₁ = e₁ ≫ σ₁ ≫ q := by simp [h₁q]
        _ = yoneda.map e₂ ≫ σ₂ ≫ q := by rw [← Category.assoc, hE.w, Category.assoc]
        _ = yoneda.map e₂ := by simp [h₂q]
    subst he
    have hcomm : (yoneda.map e₂ ≫ fst) ≫ a = yoneda.map (e₂ ≫ snd) ≫ b := by
      have := congrArg (· ≫ k) hE.w
      simpa only [Category.assoc, h₁k, h₂k, Functor.map_comp] using this
    have hγ : ∀ s : PullbackCone a b, s.fst ≫ a ≫ p = s.snd ≫ b ≫ p := fun s => by
      rw [← Category.assoc, s.condition, Category.assoc]
    have hσ : ∀ s : PullbackCone a b,
        hW.lift s.fst s.snd (hγ s) ≫ σ₁ = hW.lift s.fst s.snd (hγ s) ≫ σ₂ := fun s => by
      refine hpb.hom_ext ?_ (by simp [h₁q, h₂q])
      simp only [Category.assoc, h₁k, h₂k]
      rw [← Category.assoc, hW.lift_fst, ← Category.assoc _ (yoneda.map snd), hW.lift_snd]
      exact s.condition
    refine ⟨E, e₂ ≫ snd, yoneda.map e₂ ≫ fst, IsPullback.mk ⟨hcomm⟩ ⟨PullbackCone.IsLimit.mk hcomm
      (fun s => hE.lift _ _ (hσ s)) (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
    · rw [← Category.assoc, hE.lift_fst, hW.lift_fst]
    · rw [Functor.map_comp, ← Category.assoc, hE.lift_snd, hW.lift_snd]
    · have hm : m ≫ yoneda.map e₂ = hW.lift s.fst s.snd (hγ s) := by
        refine hW.hom_ext ?_ ?_
        · rw [hW.lift_fst, Category.assoc]
          exact h₁
        · rw [hW.lift_snd, Category.assoc, ← Functor.map_comp]
          exact h₂
      exact hE.hom_ext (by rw [hE.lift_fst, hm]) (by rw [hE.lift_snd, hm])
  obtain ⟨U₀, a₀, ha₀⟩ := hX.exists_etaleAtlas
  obtain ⟨Y, k, q, hpb, hY⟩ := h U₀ a₀
  obtain ⟨V, c, hc⟩ := hY.exists_etaleAtlas
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
  have hkE : MorphismProperty.presheaf @Etale.{u} k :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale).of_isPullback
      hpb.flip ha₀.etale
  have hkS : MorphismProperty.presheaf @Surjective.{u} k :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Surjective).of_isPullback
      hpb.flip ha₀.surjective
  exact ⟨hSheaf, hDiag, V, c ≫ k,
    ⟨MorphismProperty.comp_mem _ _ _ hc.etale hkE,
      MorphismProperty.comp_mem _ _ _ hc.surjective hkS⟩⟩

end HodgeAtoms.Stack
