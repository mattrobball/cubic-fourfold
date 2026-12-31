module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.def.chow.pointed_etale_chart_refinement_swap_naturality
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public section

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two locally Noetherian étale scheme atlases through the same stack point have a common
étale refinement with a point over the given atlas points. -/
@[blueprint "dm_stack_inverse_image_atlas_common_refinement_same_point"]
theorem inverseImageAtlasCommonRefinementOfSamePoint
    {P : StackInGroupoids.{u}}
    (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
    (p : (schemeStack A).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p)
    (a : A)
    (C' : Scheme.{u}) (hC' : IsLocallyNoetherian C')
    (q : (schemeStack C').toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (hqe : IsRepresentableWith (HoldsViaSome @Etale) q)
    (b : C')
    (hP : dmFiniteTypeProperStacks.pointOfScheme P A p a =
      dmFiniteTypeProperStacks.pointOfScheme P C' q b) :
    ∃ (C : Scheme.{u}) (hC : IsLocallyNoetherian C) (u : C ⟶ A) (v : C ⟶ C') (c : C),
      AlgebraicGeometry.Etale u ∧ AlgebraicGeometry.Etale v ∧ u c = a ∧ v c = b := by
    classical
    have hxy : StackPoints.ofScheme p a = StackPoints.ofScheme q b := by
      change StackPoints.ofScheme p a = StackPoints.ofScheme q b at hP
      exact hP
    obtain ⟨L, hL, i, j, hi, hj, ⟨hiso⟩⟩ :=
      HodgeAtoms.Stack.pointedEtaleChartRefinementCommonFieldPoint p q a b hxy
    have hRefinement :
        ∃ (C : Scheme.{u}) (hC : IsLocallyNoetherian C) (u : C ⟶ A) (v : C ⟶ C') (c : C),
          AlgebraicGeometry.Etale u ∧ AlgebraicGeometry.Etale v ∧ u c = a ∧ v c = b := by
      obtain ⟨O, π, hπ₁⟩ := hpe.2.2 C' q
      let b₁ : π.U ⟶ C' := yoneda.preimage (π.a ≫ O.toBase)
      have hπ₁_eq : yoneda.map b₁ = π.a ≫ O.toBase := yoneda.map_preimage _
      let swapFunctor : ∀ (S : Scheme.{u}ᵒᵖ),
          CategoricalPullback (p.app ⟨S⟩).toFunctor (q.app ⟨S⟩).toFunctor ⥤
            CategoricalPullback (q.app ⟨S⟩).toFunctor (p.app ⟨S⟩).toFunctor := fun S =>
        ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p q).app ⟨S⟩).toFunctor
      have swapIsEquiv : ∀ (S : Scheme.{u}ᵒᵖ), (swapFunctor S).IsEquivalence := fun S =>
        TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} p q ⟨S⟩
      have swapNat : ∀ {S T : Scheme.{u}ᵒᵖ} (f : S ⟶ T),
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q f ⋙ swapFunctor T ≅
            swapFunctor S ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q p f := fun {S T} f =>
        (pointedEtaleChartRefinementSwapNaturality p q f).choose
      let O' : SpaceRep q p :=
        { space := O.space
          isAlgebraicSpace := O.isAlgebraicSpace
          equiv := fun S => O.equiv S ⋙ swapFunctor S
          isEquivalence := fun S =>
            @Functor.isEquivalence_trans _ _ _ _ _ _ (O.equiv S) (swapFunctor S)
              (O.isEquivalence S) (swapIsEquiv S)
          naturality := fun {S T} f =>
            (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight (O.naturality f) (swapFunctor T) ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft (O.equiv S) (swapNat f) ≪≫
              (Functor.associator _ _ _).symm }
      obtain ⟨R', π₀, hπ₀⟩ := hqe.2.2 A p
      obtain ⟨eSpace, heSpace⟩ := space_representation_iso_over_base R' O'
      let π' : EtalePresentation O.space :=
        ⟨π₀.U, π₀.a ≫ eSpace.hom, π₀.isEtaleAtlas.comp_iso eSpace⟩
      have hπ'_eq : π'.a ≫ O'.toBase = π₀.a ≫ R'.toBase := by
        simp [π', Category.assoc, heSpace]
      let a₂ : π'.U ⟶ A := yoneda.preimage (π'.a ≫ O'.toBase)
      have ha₂ : Etale a₂ := by
        change Etale (yoneda.preimage (π'.a ≫ O'.toBase))
        rw [hπ'_eq]
        exact hπ₀
      have ha₂_eq : yoneda.map a₂ = π'.a ≫ O'.toBase := yoneda.map_preimage _
      let hrep := π.isEtaleAtlas.relativelyRepresentable
      let W : Scheme.{u} := hrep.pullback π'.a
      let f₁ : W ⟶ π.U := hrep.fst' π'.a
      let f₂ : W ⟶ π'.U := hrep.snd π'.a
      have hsq : IsPullback (yoneda.map f₁) (yoneda.map f₂) π.a π'.a :=
        hrep.isPullback' π'.a
      have hf₂ : Etale f₂ := π.isEtaleAtlas.etale_snd π'.a
      have hf₁ : Etale f₁ :=
        π'.isEtaleAtlas.etale.property π.a (yoneda.map f₂) f₁ hsq.flip
      have hf₁_surj : Surjective f₁ :=
        π'.isEtaleAtlas.surjective.property π.a (yoneda.map f₂) f₁ hsq.flip
      let u : W ⟶ A := f₂ ≫ a₂
      let v : W ⟶ C' := f₁ ≫ b₁
      have hu : Etale u := by
        have : Etale f₂ := hf₂
        have : Etale a₂ := ha₂
        exact inferInstance
      have hv : Etale v := by
        have : Etale f₁ := hf₁
        have : Etale b₁ := hπ₁
        exact inferInstance
      let φ : yoneda.obj W ⟶ O.space := yoneda.map f₁ ≫ π.a
      have hφ_v : φ ≫ O.toBase = yoneda.map v := by
        rw [show φ = yoneda.map f₁ ≫ π.a from rfl, Category.assoc, ← hπ₁_eq,
          ← Functor.map_comp]
      have hφ_u : φ ≫ O'.toBase = yoneda.map u := by
        calc
          φ ≫ O'.toBase = (yoneda.map f₁ ≫ π.a) ≫ O'.toBase := rfl
          _ = (yoneda.map f₂ ≫ π'.a) ≫ O'.toBase := by rw [hsq.w]
          _ = yoneda.map f₂ ≫ (π'.a ≫ O'.toBase) := Category.assoc _ _ _
          _ = yoneda.map f₂ ≫ yoneda.map a₂ := by rw [← ha₂_eq]
          _ = yoneda.map u := (Functor.map_comp _ _ _).symm
      let cL : CategoricalPullback (p.app ⟨op L⟩).toFunctor (q.app ⟨op L⟩).toFunctor :=
        ⟨ULift.up (Discrete.mk i), ULift.up (Discrete.mk j), hiso⟩
      have hequiv : (O.equiv (op L)).IsEquivalence := O.isEquivalence (op L)
      obtain ⟨zObj, ⟨hzIso⟩⟩ :=
        Functor.EssSurj.mem_essImage (F := O.equiv (op L)) cL
      let z : O.space.obj (op L) := pt O.space zObj
      have hz_v : O.toBase.app (op L) z = j := hom_eq (yoneda.obj C') hzIso.hom.snd
      have hz_u : O'.toBase.app (op L) z = i := hom_eq (yoneda.obj A) hzIso.hom.fst
      let g : yoneda.obj L ⟶ O.space := yonedaEquiv.symm z
      have hg_v : g ≫ O.toBase = yoneda.map j := by
        apply yonedaEquiv.injective
        change O.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ j
        have hg0 : g.app (op L) (𝟙 L) = z := by simp [g, yonedaEquiv]
        rw [hg0, hz_v, Category.id_comp]
      have hg_u : g ≫ O'.toBase = yoneda.map i := by
        apply yonedaEquiv.injective
        change O'.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ i
        have hg0 : g.app (op L) (𝟙 L) = z := by simp [g, yonedaEquiv]
        rw [hg0, hz_u, Category.id_comp]
      let P₁ : Scheme.{u} := hrep.pullback g
      let t₁ : P₁ ⟶ π.U := hrep.fst' g
      let s₁ : P₁ ⟶ L := hrep.snd g
      have hs₁ : Surjective s₁ := π.isEtaleAtlas.surjective_snd g
      have hsq₁ : IsPullback (yoneda.map t₁) (yoneda.map s₁) π.a g :=
        hrep.isPullback' g
      let a₁ : π.U ⟶ A := yoneda.preimage (π.a ≫ O'.toBase)
      have ha₁_eq : yoneda.map a₁ = π.a ≫ O'.toBase := yoneda.map_preimage _
      have hu_fac : f₁ ≫ a₁ = u := by
        apply yoneda.map_injective
        rw [Functor.map_comp, ha₁_eq, ← Category.assoc]
        exact hφ_u
      have ht₁_u : t₁ ≫ a₁ = s₁ ≫ i := by
        apply yoneda.map_injective
        rw [Functor.map_comp, ha₁_eq, ← Category.assoc, hsq₁.w, Category.assoc, hg_u,
          ← Functor.map_comp]
      have ht₁_v : t₁ ≫ b₁ = s₁ ≫ j := by
        apply yoneda.map_injective
        rw [Functor.map_comp, hπ₁_eq, ← Category.assoc, hsq₁.w, Category.assoc, hg_v,
          ← Functor.map_comp]
      have fieldPoints : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
        intro S hS
        obtain ⟨K, hK, ⟨e⟩⟩ := hS
        let _ := hK.toField
        let e : S ≅ Spec (CommRingCat.of K) := e
        refine ⟨⟨fun s₁ s₂ => ?_⟩, ⟨e.inv default⟩⟩
        rw [← Scheme.hom_inv_apply e s₁, ← Scheme.hom_inv_apply e s₂,
          Subsingleton.elim (e.hom s₁) (e.hom s₂)]
      obtain ⟨l₀⟩ := (fieldPoints hL).2
      obtain ⟨p₁, hp₁⟩ := hs₁.surj l₀
      obtain ⟨c, hc⟩ := hf₁_surj.surj (t₁ p₁)
      have huc : u c = a := by
        rw [← hu_fac, Scheme.Hom.comp_apply, hc, ← Scheme.Hom.comp_apply, ht₁_u,
          Scheme.Hom.comp_apply, hp₁]
        exact hi l₀
      have hvc : v c = b := by
        change (f₁ ≫ b₁) c = b
        rw [Scheme.Hom.comp_apply, hc, ← Scheme.Hom.comp_apply, ht₁_v,
          Scheme.Hom.comp_apply, hp₁]
        exact hj l₀
      have hW : IsLocallyNoetherian W := by
        letI : IsLocallyNoetherian A := hA
        letI : Etale u := hu
        exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian u
      exact ⟨W, hW, u, v, c, hu, hv, huc, hvc⟩
    exact hRefinement

end HodgeAtoms.Stack
