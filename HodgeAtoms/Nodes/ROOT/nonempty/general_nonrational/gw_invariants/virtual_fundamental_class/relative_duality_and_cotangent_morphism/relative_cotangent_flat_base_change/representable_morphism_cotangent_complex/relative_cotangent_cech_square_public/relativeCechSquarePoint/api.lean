module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

/-- Equation lemma unfolding `relativeCechSquarePoint` to its explicit `CategoricalPullback`
object, whose source is carried along `h'`, whose `I`-indexed lifts are carried along `b`,
and whose lift isomorphisms are conjugated by `comm` and `e.symm`. -/
theorem relativeCechSquarePoint_eq {C : Type u} [Category.{v} C]
    {F G F' G' H H' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
    {f : F ⟶ G} {f' : F' ⟶ G'} {h : G' ⟶ G} {h' : F' ⟶ F}
    {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
    (comm : h' ≫ f ≅ f' ≫ h) (e : b ≫ t ≅ t' ≫ h)
    (I : Type) (W : LocallyDiscrete Cᵒᵖ)
    (x : (relativeCechLevel.{u, v, w, z} I f' t').obj W) :
    relativeCechSquarePoint.{u, v, w, z} comm e I W x =
      let θ (i : I) :
          (f.app W).toFunctor.obj ((h'.app W).toFunctor.obj x.fst) ≅
            (t.app W).toFunctor.obj ((b.app W).toFunctor.obj (x.snd i)) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app x.fst ≪≫
          (h.app W).toFunctor.mapIso
            ⟨x.iso.hom i, x.iso.inv i, congrFun x.iso.hom_inv_id i, congrFun x.iso.inv_hom_id i⟩ ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e W)).app (x.snd i)).symm
      ⟨(h'.app W).toFunctor.obj x.fst, fun i => (b.app W).toFunctor.obj (x.snd i),
        ⟨fun i => (θ i).hom, fun i => (θ i).inv,
          funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩ := by
  rfl

/-- The prescribed operation on a Čech point is unchanged, up to isomorphism,
when the two horizontal maps of the square are replaced along invertible
2-cells satisfying the transport compatibility: use the source 2-cell at the
first coordinate, identities on the atlas coordinates, and naturality of the
target 2-cell at each lift isomorphism to cancel the new inverse whisker in the
atlas comparison. -/
theorem relativeCechSquarePoint_whiskerLeft {C : Type u} [Category.{v} C]
    {F G F' G' H H' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
    {f : F ⟶ G} {f' : F' ⟶ G'} {h : G' ⟶ G} {h' : F' ⟶ F}
    {h₂ : G' ⟶ G} {h₂' : F' ⟶ F} {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
    (comm : h' ≫ f ≅ f' ≫ h) (comm₂ : h₂' ≫ f ≅ f' ≫ h₂)
    (e : b ≫ t ≅ t' ≫ h)
    (α : h' ≅ h₂') (β : h ≅ h₂)
    (hcomm : Bicategory.whiskerRightIso α f ≪≫ comm₂ =
      comm ≪≫ Bicategory.whiskerLeftIso f' β)
    (I : Type) (W : LocallyDiscrete Cᵒᵖ)
    (x : (relativeCechLevel.{u, v, w, z} I f' t').obj W) :
    Nonempty (relativeCechSquarePoint.{u, v, w, z} comm e I W x ≅
      relativeCechSquarePoint.{u, v, w, z} comm₂
        (e ≪≫ Bicategory.whiskerLeftIso t' β) I W x) := by
  rw [relativeCechSquarePoint_eq, relativeCechSquarePoint_eq]
  let αW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α W)
  refine ⟨CategoricalPullback.mkIso (αW.app x.fst) (Iso.refl _) ?_⟩
  funext i
  have hcompapp : ∀ {F₀ G₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
      {f₀ g₀ h₀ : F₀ ⟶ G₀} (η : f₀ ⟶ g₀) (μ : g₀ ⟶ h₀)
      (W₀ : LocallyDiscrete Cᵒᵖ) (y₀ : F₀.obj W₀),
      ((η ≫ μ).as.app W₀).toNatTrans.app y₀ =
        ((η.as.app W₀).toNatTrans.app y₀) ≫ ((μ.as.app W₀).toNatTrans.app y₀) := by
    intro F₀ G₀ f₀ g₀ h₀ η μ W₀ y₀
    rfl
  have hWRm : ∀ {F₀ G₀ Y₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
      {f₀ g₀ : F₀ ⟶ G₀} (η : f₀ ⟶ g₀) (φ : G₀ ⟶ Y₀)
      (W₀ : LocallyDiscrete Cᵒᵖ) (y₀ : F₀.obj W₀),
      (((η ▷ φ).as.app W₀).toNatTrans.app y₀) =
        ((φ.app W₀).toFunctor.map ((η.as.app W₀).toNatTrans.app y₀)) := by
    intro F₀ G₀ Y₀ f₀ g₀ η φ W₀ y₀
    rfl
  have hWLm : ∀ {F₀ G₀ Y₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
      {f₀ g₀ : G₀ ⟶ Y₀} (φ : F₀ ⟶ G₀) (η : f₀ ⟶ g₀)
      (W₀ : LocallyDiscrete Cᵒᵖ) (y₀ : F₀.obj W₀),
      (((φ ◁ η).as.app W₀).toNatTrans.app y₀) =
        ((η.as.app W₀).toNatTrans.app ((φ.app W₀).toFunctor.obj y₀)) := by
    intro F₀ G₀ Y₀ f₀ g₀ φ η W₀ y₀
    rfl
  have hcommCraw : (f.app W).toFunctor.map
        ((α.hom.as.app W).toNatTrans.app x.fst) ≫
      ((comm₂.hom.as.app W).toNatTrans.app x.fst) =
    ((comm.hom.as.app W).toNatTrans.app x.fst) ≫
      ((β.hom.as.app W).toNatTrans.app ((f'.app W).toFunctor.obj x.fst)) :=
    congrArg (fun μ => (μ.hom.as.app W).toNatTrans.app x.fst) hcomm
  have hcommC : (f.app W).toFunctor.map
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α W)).hom.app x.fst) ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm₂ W)).hom.app x.fst) =
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).hom.app x.fst) ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β W)).hom.app
        ((f'.app W).toFunctor.obj x.fst)) := by
    have h := hcommCraw
    simp only [← Pseudofunctor.StrongTrans.isoApp_hom, ← Cat.Hom.toNatIso_hom] at h
    exact h
  have hnatβ := (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp β W)).hom.naturality (x.iso.hom i)
  have he₂invraw : (((e ≪≫ Bicategory.whiskerLeftIso t' β).inv.as.app W).toNatTrans.app
        (x.snd i)) =
      ((β.inv.as.app W).toNatTrans.app ((t'.app W).toFunctor.obj (x.snd i))) ≫
        ((e.inv.as.app W).toNatTrans.app (x.snd i)) :=
    congrArg (fun μ => (μ.as.app W).toNatTrans.app (x.snd i))
      (Iso.trans_inv e (Bicategory.whiskerLeftIso t' β))
  have he₂inv : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (e ≪≫ Bicategory.whiskerLeftIso t' β) W)).inv.app (x.snd i) =
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β W)).inv.app
          ((t'.app W).toFunctor.obj (x.snd i)) ≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e W)).inv.app (x.snd i) := by
    have h := he₂invraw
    simp only [← Pseudofunctor.StrongTrans.isoApp_inv, ← Cat.Hom.toNatIso_inv] at h
    exact h
  have hβinv : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β W)).hom.app
        ((t'.app W).toFunctor.obj (x.snd i)) ≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β W)).inv.app
        ((t'.app W).toFunctor.obj (x.snd i)) = 𝟙 _ := by
    have h := congrArg (fun τ => τ.app ((t'.app W).toFunctor.obj (x.snd i)))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β W)).hom_inv_id
    simpa using h
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  change (f.app W).toFunctor.map
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α W)).hom.app x.fst) ≫
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm₂ W)).hom.app x.fst) ≫
        (h₂.app W).toFunctor.map (x.iso.hom i) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (e ≪≫ Bicategory.whiskerLeftIso t' β) W)).inv.app (x.snd i))) =
    (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).hom.app x.fst) ≫
      (h.app W).toFunctor.map (x.iso.hom i) ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e W)).inv.app (x.snd i))) ≫
      (t.app W).toFunctor.map (𝟙 _)
  erw [CategoryTheory.Functor.map_id, Category.comp_id, he₂inv, ← Category.assoc,
    hcommC, Category.assoc, reassoc_of% hnatβ.symm, reassoc_of% hβinv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise inverse transport for the levelwise augmentation comparison:
transporting the square along compatible invertible 2-cells whiskers the
inverse comparison along the source 2-cell. -/
theorem relativeCechSquareAugmentationIso_symm_hom_app_whiskerLeft
    {X S X' S' : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {hf : IsRepresentableWith (fun _ _ _ => True) f}
    {hf' : IsRepresentableWith (fun _ _ _ => True) f'}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {h₁' h₂' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {comm₁ : h₁' ≫ f ≅ f' ≫ h₁} {comm₂ : h₂' ≫ f ≅ f' ≫ h₂}
    (α : h₁' ≅ h₂') (β : h₁ ≅ h₂)
    (hcomm : Bicategory.whiskerRightIso α f ≪≫ comm₂ =
      comm₁ ≪≫ Bicategory.whiskerLeftIso f' β)
    {a : SmoothAtlas S.toSchPseudofunctor} {a' : SmoothAtlas S'.toSchPseudofunctor}
    {b : a'.U ⟶ a.U} {b₂ : a'.U ⟶ a.U} (hb : b₂ = b)
    (e₁ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ h₁)
    (e₂ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b₂) ≫ a.map ≅ a'.map ≫ h₂)
    (he₂ : HEq e₂ (e₁ ≪≫ Bicategory.whiskerLeftIso a'.map β))
    {p : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f' a'.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    (v₁ : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAtForStacks
        (hS := hS) (hS' := hS') (f := f) (f' := f') (hf := hf) (hf' := hf')
        (h := h₁) (h' := h₁') (comm := comm₁) (a := a) (a' := a') (b := b) (e := e₁) p n W)
    (v₂ : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAtForStacks
        (hS := hS) (hS' := hS') (f := f) (f' := f') (hf := hf) (hf' := hf')
        (h := h₂) (h' := h₂') (comm := comm₂) (a := a) (a' := a') (b := b₂)
        (e := e₂) p n W)
    (n : SemiSimplexCategoryᵒᵖ) :
    relativeCechSquareAugmentationIso (p := p) hS hS' f f' hf hf' h₂ h₂' comm₂ a a' b₂
        e₂ v₂ n =
      relativeCechSquareAugmentationIso (p := p) hS hS' f f' hf hf' h₁ h₁' comm₁ a a' b e₁ v₁ n ≪≫
        Bicategory.whiskerLeftIso (relativeCechSourceAugmentation hS' f' hf' a' n) α := by
  subst hb
  have he₂' : e₂ = e₁ ≪≫ Bicategory.whiskerLeftIso a'.map β := eq_of_heq he₂
  apply Iso.symm_eq_iff.mp
  apply Iso.ext
  ext W pt
  obtain ⟨πinv₂, hπ₂⟩ := relativeCechSquareAugmentationIso_inv_app_aux
    hS hS' f f' hf hf' h₂ h₂' comm₂ a a' b₂ e₂ v₂ n W pt
  obtain ⟨πinv₁, hπ₁⟩ := relativeCechSquareAugmentationIso_inv_app_aux
    hS hS' f f' hf hf' h₁ h₁' comm₁ a a' b₂ e₁ v₁ n W pt
  obtain ⟨δ₁, hδ₁hom, hδ₁inv⟩ := relativeCechSquareLevelMap_point_fst_eq
    comm₁ e₁ (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt)
  obtain ⟨δ₂, hδ₂hom, hδ₂inv⟩ := relativeCechSquareLevelMap_point_fst_eq
    comm₂ e₂ (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt)
  let αW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α W)
  obtain ⟨σ, hσinv⟩ : ∃ σ : relativeCechSquarePoint.{u + 1, u, u, u + 1} comm₁ e₁ (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt) ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} comm₂ (e₁ ≪≫ Bicategory.whiskerLeftIso a'.map β) (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt),
      HEq σ.inv.fst ((α.inv.as.app W).toNatTrans.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) := by
    rw [relativeCechSquarePoint_eq, relativeCechSquarePoint_eq]
    refine ⟨CategoricalPullback.mkIso (αW.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) (Iso.refl _) ?_, ?_⟩
    · funext i
      have hcommCraw : (f.app W).toFunctor.map
            ((α.hom.as.app W).toNatTrans.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) ≫
          ((comm₂.hom.as.app W).toNatTrans.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) =
        ((comm₁.hom.as.app W).toNatTrans.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) ≫
          ((β.hom.as.app W).toNatTrans.app ((f'.app W).toFunctor.obj (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst)) :=
        congrArg (fun μ => (μ.hom.as.app W).toNatTrans.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) hcomm
      have hcommC : (f.app W).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α W)).hom.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm₂ W)).hom.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm₁ W)).hom.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β W)).hom.app
            ((f'.app W).toFunctor.obj (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst)) := by
        have h := hcommCraw
        simp only [← Pseudofunctor.StrongTrans.isoApp_hom, ← Cat.Hom.toNatIso_hom] at h
        exact h
      have hnatβ := (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp β W)).hom.naturality ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).iso.hom i)
      have he₂invraw : (((e₁ ≪≫ Bicategory.whiskerLeftIso a'.map β).inv.as.app W).toNatTrans.app
            ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i)) =
          ((β.inv.as.app W).toNatTrans.app ((a'.map.app W).toFunctor.obj ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i))) ≫
            ((e₁.inv.as.app W).toNatTrans.app ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i)) :=
        congrArg (fun μ => (μ.as.app W).toNatTrans.app ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i))
          (Iso.trans_inv e₁ (Bicategory.whiskerLeftIso a'.map β))
      have he₂inv : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (e₁ ≪≫ Bicategory.whiskerLeftIso a'.map β) W)).inv.app ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i) =
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β W)).inv.app
              ((a'.map.app W).toFunctor.obj ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i)) ≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ W)).inv.app ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i) := by
        have h := he₂invraw
        simp only [← Pseudofunctor.StrongTrans.isoApp_inv, ← Cat.Hom.toNatIso_inv] at h
        exact h
      have hβinv : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β W)).hom.app
            ((a'.map.app W).toFunctor.obj ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i)) ≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β W)).inv.app
            ((a'.map.app W).toFunctor.obj ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i)) = 𝟙 _ := by
        have h := congrArg (fun τ => τ.app ((a'.map.app W).toFunctor.obj ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i)))
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β W)).hom_inv_id
        simpa using h
      dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      change (f.app W).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α W)).hom.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) ≫
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm₂ W)).hom.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) ≫
            (h₂.app W).toFunctor.map ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).iso.hom i) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (e₁ ≪≫ Bicategory.whiskerLeftIso a'.map β) W)).inv.app ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i))) =
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm₁ W)).hom.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) ≫
          (h₁.app W).toFunctor.map ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).iso.hom i) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ W)).inv.app ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).snd i))) ≫
          (a.map.app W).toFunctor.map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, Category.comp_id, he₂inv, ← Category.assoc,
        hcommC, Category.assoc, reassoc_of% hnatβ.symm, reassoc_of% hβinv]
    · simp only [CategoricalPullback.mkIso_inv_fst, αW, Iso.app_inv, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_inv]
      exact HEq.rfl
  have hσP : HEq (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor) (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)).app W).toFunctor.map σ.inv)
      ((α.inv.as.app W).toNatTrans.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt).fst) := hσinv
  have hUnitNat : ∀ {B₀ : Scheme.{u}ᵒᵖ ⥤ Type u} {F₀ : SchPseudofunctor.{u}}
      (e₀ : Bicategory.Equivalence F₀ (Pseudofunctor.ofPresheaf.{u + 1} B₀))
      {a₀ b₀ : F₀.obj W} (μ : a₀ ⟶ b₀),
      μ ≫ (e₀.unit.hom.as.app W).toNatTrans.app b₀ =
        (e₀.unit.hom.as.app W).toNatTrans.app a₀ ≫
          (e₀.inv.app W).toFunctor.map ((e₀.hom.app W).toFunctor.map μ) := by
    intro B₀ F₀ e₀ a₀ b₀ μ
    exact (e₀.unit.hom.as.app W).toNatTrans.naturality μ
  have hπ : πinv₂ = ((relativeCechAlgebraicSpaceModels hS f hf a n).1.2.hom.app W).toFunctor.map (δ₂.hom ≫
      eqToHom (congrArg (fun e => relativeCechSquarePoint.{u + 1, u, u, u + 1} comm₂ e (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt)) he₂') ≫
      σ.inv ≫ δ₁.inv) ≫ πinv₁ := by
    exact Subsingleton.elim _ _
  have hRHS : ((((relativeCechSquareAugmentationIso (p := p) hS hS' f f' hf hf' h₁ h₁' comm₁ a a' b₂ e₁ v₁ n ≪≫
        Bicategory.whiskerLeftIso (relativeCechSourceAugmentation hS' f' hf' a' n) α).symm).hom.as.app W).toNatTrans.app pt) =
      ((α.inv.as.app W).toNatTrans.app
        (((relativeCechSourceAugmentation hS' f' hf' a' n).app W).toFunctor.obj pt)) ≫
        (((relativeCechSquareAugmentationIso (p := p) hS hS' f f' hf hf' h₁ h₁' comm₁ a a' b₂ e₁ v₁ n).symm.hom.as.app W).toNatTrans.app pt) := rfl
  rw [hπ₂, hRHS, hπ₁, hπ]
  simp only [← CategoryTheory.Functor.map_comp]
  rw [CategoryTheory.Functor.map_comp ((relativeCechAlgebraicSpaceModels hS f hf a n).1.2.inv.app W).toFunctor]
  conv_lhs => rw [← Category.assoc]
  erw [← hUnitNat (relativeCechAlgebraicSpaceModels hS f hf a n).1.2 (δ₂.hom ≫
      eqToHom (congrArg (fun e => relativeCechSquarePoint.{u + 1, u, u, u + 1} comm₂ e (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt)) he₂') ≫
      σ.inv ≫ δ₁.inv)]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, hδ₂hom]
  have hinv2 : (((relativeCechSquareLevelMap comm₂ e₂ (Fin (n.unop.len + 1))).2.1).inv.as.app W).toNatTrans.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt) ≫
        (((relativeCechSquareLevelMap comm₂ e₂ (Fin (n.unop.len + 1))).2.1).hom.as.app W).toNatTrans.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt) = 𝟙 _ := by
    have h := congrArg (fun μ => (μ.as.app W).toNatTrans.app (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt)) ((relativeCechSquareLevelMap comm₂ e₂ (Fin (n.unop.len + 1))).2.1).inv_hom_id
    exact h
  erw [← Category.assoc, hinv2, Category.id_comp]
  apply eq_of_heq
  refine HEq.trans ?_ (heq_of_eq (Category.id_comp _))
  refine CategoryTheory.heq_comp ?_ ?_ rfl ?_ ?_
  · exact congrArg (fun y => ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor) (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)).app W).toFunctor.obj y)
      (congrArg (fun e => relativeCechSquarePoint.{u + 1, u, u, u + 1} comm₂ e (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt)) he₂')
  · rw [relativeCechSquarePoint_eq comm₂ (e₁ ≪≫ Bicategory.whiskerLeftIso a'.map β) (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt)]
    rfl
  · refine HEq.trans (heq_of_eq ?_) (CategoryTheory.comp_eqToHom_heq (𝟙 _)
      (congrArg (fun e => ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor) (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)).app W).toFunctor.obj (relativeCechSquarePoint.{u + 1, u, u, u + 1} comm₂ e (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt))) he₂'))
    rw [eqToHom_map, Category.id_comp]
  · refine CategoryTheory.heq_comp ?_ ?_ rfl ?_ ?_
    · rw [relativeCechSquarePoint_eq comm₂ (e₁ ≪≫ Bicategory.whiskerLeftIso a'.map β) (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt)]
      rfl
    · rw [relativeCechSquarePoint_eq comm₁ e₁ (Fin (n.unop.len + 1)) W (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2.inv.app W).toFunctor.obj pt)]
      rfl
    · exact hσP
    · refine CategoryTheory.heq_comp rfl rfl rfl ?_ HEq.rfl
      exact heq_of_eq hδ₁inv

/-- The source clause tests a represented point by transporting it back to the
Čech level and comparing it with the specified operation on lifts. -/
theorem relativeCechSquareSourceHasPointsAtForStacks_iff
    {X S X' S' : StackInGroupoids.{u}}
    {hS : IsAlgebraicStack S} {hS' : IsAlgebraicStack S'}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {hf : IsRepresentableWith (fun _ _ _ => True) f}
    {hf' : IsRepresentableWith (fun _ _ _ => True) f'}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {comm : h' ≫ f ≅ f' ≫ h}
    {a : SmoothAtlas S.toSchPseudofunctor} {a' : SmoothAtlas S'.toSchPseudofunctor}
    {b : a'.U ⟶ a.U}
    {e : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ h}
    {p : (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f' a'.map) (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1) (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)) ⟶ (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map) (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1) (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {n : SemiSimplexCategoryᵒᵖ} {W : Scheme.{u}ᵒᵖ} :
    relativeCechSquareSourceHasPointsAtForStacks
        (hS := hS) (hS' := hS') (f := f) (f' := f') (hf := hf) (hf' := hf')
        (h := h) (h' := h') (comm := comm) (a := a) (a' := a') (b := b) (e := e) p n W ↔
      ∀ x : (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1.obj.obj W,
        Nonempty (((((relativeCechAlgebraicSpaceModels hS f hf a n).1.2).inv.app
          ⟨W⟩).toFunctor.obj ⟨⟨(p.app n).hom.app W x⟩⟩) ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e (Fin (n.unop.len + 1)) ⟨W⟩
            ((((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2).inv.app
              ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The component of `relativeCechSquareSourceAugmentationCell` at a test scheme
and model point is the first projection functor applied to any comparison, in
the unprimed Čech level fibre, from the lift of the image point to the explicit
square point built from the lift of the point. -/
theorem relativeCechSquareSourceAugmentationCell_app
    {X S X' S' : StackInGroupoids.{u}}
    {hS : IsAlgebraicStack S} {hS' : IsAlgebraicStack S'}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {hf : IsRepresentableWith (fun _ _ _ => True) f}
    {hf' : IsRepresentableWith (fun _ _ _ => True) f'}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {comm : h' ≫ f ≅ f' ≫ h}
    {a : SmoothAtlas S.toSchPseudofunctor} {a' : SmoothAtlas S'.toSchPseudofunctor}
    {b : a'.U ⟶ a.U}
    {e : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ h}
    {n : SemiSimplexCategoryᵒᵖ} {W : Scheme.{u}ᵒᵖ}
    (x : (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1.obj.obj W)
    (κ : ((((relativeCechAlgebraicSpaceModels hS f hf a n).1.2).inv.app
          ⟨W⟩).toFunctor.obj ⟨⟨((relativeCechSquareSourceMap hS hS' f f' hf hf'
            h h' comm a a' b e).app n).hom.app W x⟩⟩) ≅
      let z := (((relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2).inv.app
          ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
      let θ (i : Fin (n.unop.len + 1)) :
          (f.app ⟨W⟩).toFunctor.obj ((h'.app ⟨W⟩).toFunctor.obj z.fst) ≅
            (a.map.app ⟨W⟩).toFunctor.obj
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map b)).app ⟨W⟩).toFunctor.obj
                (z.snd i)) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨W⟩)).app z.fst ≪≫
          (h.app ⟨W⟩).toFunctor.mapIso
            ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i,
              congrFun z.iso.inv_hom_id i⟩ ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)).app
            (z.snd i)).symm
      ⟨(h'.app ⟨W⟩).toFunctor.obj z.fst,
        fun i => (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map b)).app
          ⟨W⟩).toFunctor.obj (z.snd i)),
        ⟨fun i => (θ i).hom, fun i => (θ i).inv,
          funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩) :
    ((relativeCechSquareSourceAugmentationCell hS hS' f f' hf hf' h h' comm a a' b e
      n).hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)).app ⟨W⟩).toFunctor.map
        κ.hom) := by
  have hcompapp : ∀ {F G : SchPseudofunctor.{u}} {f g h : F ⟶ G}
      (η : f ⟶ g) (μ : g ⟶ h) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y₀ : F.obj S₀),
      ((η ≫ μ).as.app S₀).toNatTrans.app y₀ =
        ((η.as.app S₀).toNatTrans.app y₀) ≫
          ((μ.as.app S₀).toNatTrans.app y₀) := by
    intro F G f g h η μ S₀ y₀
    rfl
  have hWRm : ∀ {F G Y : SchPseudofunctor.{u}} {f g : F ⟶ G} (η : f ⟶ g) (φ : G ⟶ Y)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      (((η ▷ φ).as.app S₀).toNatTrans.app y₀) =
        ((φ.app S₀).toFunctor.map ((η.as.app S₀).toNatTrans.app y₀)) := by
    intro F G Y f g η φ S₀ y₀
    rfl
  have hWLm : ∀ {F G Y : SchPseudofunctor.{u}} {f g : G ⟶ Y} (φ : F ⟶ G) (η : f ⟶ g)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      (((φ ◁ η).as.app S₀).toNatTrans.app y₀) =
        ((η.as.app S₀).toNatTrans.app ((φ.app S₀).toFunctor.obj y₀)) := by
    intro F G Y f g φ η S₀ y₀
    rfl
  have hAssocComp : ∀ {F G H I : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ I)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      ((((Bicategory.associator f g h).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F G H I f g h S₀ y₀
    rfl
  have hAssocInvComp : ∀ {F G H I : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ I)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      ((((Bicategory.associator f g h).inv).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F G H I f g h S₀ y₀
    rfl
  have hLeftUnitorComp : ∀ {F G : SchPseudofunctor.{u}} (f : F ⟶ G)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      ((((Bicategory.leftUnitor f).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F G f S₀ y₀
    rfl
  have hMapNatComp : ∀ {A₀ B₀ : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
      (φ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A₀) ⟶
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} B₀))
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y₀ : ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A₀).obj S₀)),
      ((((mapNatTransHomOfStrongTransIso φ).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro A₀ B₀ φ S₀ y₀
    rfl
  have hBuilt : ∀ {A₀ B₀ : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
      {F G Y Z : SchPseudofunctor.{u}}
      (e : Bicategory.Equivalence F (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A₀))
      (d : Bicategory.Equivalence G (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} B₀))
      (q : F ⟶ G) (p : G ⟶ Y) (p' : F ⟶ Z) (r : Z ⟶ Y) (proj : q ≫ p ≅ p' ≫ r)
      (S₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (y₀ : A₀.obj S₀.as),
      (((Bicategory.whiskerRightIso
          (mapNatTransHomOfStrongTransIso (e.inv ≫ q ≫ d.hom)) (d.inv ≫ p) ≪≫
        Bicategory.associator e.inv (q ≫ d.hom) (d.inv ≫ p) ≪≫
        Bicategory.whiskerLeftIso e.inv
          (Bicategory.associator q d.hom (d.inv ≫ p) ≪≫
            Bicategory.whiskerLeftIso q
              ((Bicategory.associator d.hom d.inv p).symm ≪≫
                Bicategory.whiskerRightIso d.unit.symm p ≪≫
                Bicategory.leftUnitor p) ≪≫ proj) ≪≫
        (Bicategory.associator e.inv p' r).symm).hom.as.app S₀).toNatTrans.app
        ⟨⟨y₀⟩⟩) =
      ((p.app S₀).toFunctor.map
        ((d.unit.inv.as.app S₀).toNatTrans.app
          ((q.app S₀).toFunctor.obj ((e.inv.app S₀).toFunctor.obj ⟨⟨y₀⟩⟩)))) ≫
        ((proj.hom.as.app S₀).toNatTrans.app
          ((e.inv.app S₀).toFunctor.obj ⟨⟨y₀⟩⟩)) := by
    intro A₀ B₀ F G Y Z e d q p p' r proj S₀ y₀
    simp only [Iso.trans_hom, Iso.symm_hom, hcompapp, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, hWRm, hWLm, hAssocComp, hAssocInvComp,
      hLeftUnitorComp, hMapNatComp, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
    exact Category.id_comp _
  let A := (relativeCechAlgebraicSpaceModels hS f hf a n).1.2
  let A' := (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2
  let I := Fin (n.unop.len + 1)
  let l := relativeCechSquareLevelMap comm e I
  let P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor) (relativeCechPowerHom I a.map)
  let P' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f' ≫ relativeCechPowerDiagonal I S'.toSchPseudofunctor) (relativeCechPowerHom I a'.map)
  let z := (A'.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  let y := (l.1.app ⟨W⟩).toFunctor.obj z
  let px := ((relativeCechSquareSourceMap hS hS' f f' hf hf' h h' comm a a' b e).app n).hom.app W x
  let lₓ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l.2.1 ⟨W⟩)).app z
  let rₓ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l.2.2.1 ⟨W⟩)).app z
  have hδcond : ∀ i, (f.app ⟨W⟩).toFunctor.map (lₓ.hom) ≫
        (relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e I ⟨W⟩ z).iso.hom i =
      y.iso.hom i ≫ (a.map.app ⟨W⟩).toFunctor.map (rₓ.hom i) := by
    intro i
    have eq := congrArg (fun μ => (μ.as.app ⟨W⟩).toNatTrans.app z i) l.2.2.2
    change (f.app ⟨W⟩).toFunctor.map ((l.2.1.hom.as.app ⟨W⟩).toNatTrans.app z) ≫
        ((relativeCechSquareCone comm e I).hom.as.app ⟨W⟩).toNatTrans.app z i =
      𝟙 _ ≫ y.iso.hom i ≫ 𝟙 _ ≫
        (a.map.app ⟨W⟩).toFunctor.map ((l.2.2.1.hom.as.app ⟨W⟩).toNatTrans.app z i) at eq
    change (f.app ⟨W⟩).toFunctor.map (lₓ.hom) ≫
        (relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e I ⟨W⟩ z).iso.hom i =
      y.iso.hom i ≫ (a.map.app ⟨W⟩).toFunctor.map (rₓ.hom i)
    rw [← relativeCechSquareCone_hom_app comm e I ⟨W⟩ z i]
    simpa only [lₓ, rₓ, Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Category.id_comp] using eq
  let δ' : y ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e I ⟨W⟩ z :=
    CategoricalPullback.mkIso lₓ rₓ (funext fun i => hδcond i)
  have hl21 : ((P.app ⟨W⟩).toFunctor.map δ'.hom) =
      ((l.2.1.hom.as.app ⟨W⟩).toNatTrans.app z) := by
    change δ'.hom.fst = _
    simp only [δ', CategoricalPullback.mkIso_hom_fst, lₓ, Iso.app_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hpoint := eq_of_isomorphic_model_points A W _ _
      (κ ≪≫ (eqToIso (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1} comm e I ⟨W⟩ z)).symm ≪≫ δ'.symm ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.unit ⟨W⟩)).app y)
  have hp_ours : ((relativeCechSquareSourceMap hS hS' f f' hf hf' h h' comm a a' b e).app n).hom =
      homOfStrongTrans (A'.inv ≫ l.1 ≫ A.hom) := by
    ext V x₀
    let z₀ := (A'.inv.app ⟨V⟩).toFunctor.obj ⟨⟨x₀⟩⟩
    have δ0 := (relativeCechSquareLevelMap_point comm e I ⟨V⟩ z₀).some
    have κv := ((relativeCechSquareMaps_hasPoints hS hS' f f' hf hf' h h' comm a a' b e
      n V).1 x₀).some
    exact eq_of_isomorphic_model_points A V _ _
      (κv ≪≫ δ0.symm ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.unit ⟨V⟩)).app
          ((l.1.app ⟨V⟩).toFunctor.obj z₀))
  have hcell_eq : relativeCechSquareSourceAugmentationCell hS hS' f f' hf hf' h h' comm a a' b e n =
      (Bicategory.whiskerRightIso
        (eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hp_ours) ≪≫
          mapNatTransHomOfStrongTransIso (A'.inv ≫ l.1 ≫ A.hom)) (A.inv ≫ P) ≪≫
        Bicategory.associator A'.inv (l.1 ≫ A.hom) (A.inv ≫ P) ≪≫
        Bicategory.whiskerLeftIso A'.inv
          (Bicategory.associator l.1 A.hom (A.inv ≫ P) ≪≫
            Bicategory.whiskerLeftIso l.1
              ((Bicategory.associator A.hom A.inv P).symm ≪≫
                Bicategory.whiskerRightIso A.unit.symm P ≪≫ Bicategory.leftUnitor P) ≪≫
            l.2.1) ≪≫
        (Bicategory.associator A'.inv P' h').symm) := rfl
  have hEqToHomMap : ∀ {F G : SchPseudofunctor.{u}} (φ : F ⟶ G)
      {y₁ y₂ : F.obj ⟨W⟩} (h : y₁ = y₂),
      ((φ.app ⟨W⟩).toFunctor.map (eqToHom h)) =
        eqToHom (congrArg ((φ.app ⟨W⟩).toFunctor.obj) h) := by
    intro F G φ y₁ y₂ h
    subst h
    simp [eqToHom_refl]
  have heqcomp : (((eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hp_ours)).hom.as.app
        ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) =
      eqToHom (congrArg
        (fun m => ((HodgeAtoms.Stack.ofPresheafHom m).app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩) hp_ours) := by
    rfl
  have heqCast : (((Bicategory.whiskerRightIso
        (eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hp_ours) ≪≫
          mapNatTransHomOfStrongTransIso (A'.inv ≫ l.1 ≫ A.hom)) (A.inv ≫ P)).hom.as.app
        ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) =
      ((P.app ⟨W⟩).toFunctor.map
        (eqToHom (congrArg (fun t => ((A.inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩)) hpoint))) := by
    simp only [Bicategory.whiskerRightIso_hom, hWRm, Iso.trans_hom, hcompapp, hMapNatComp,
      Category.comp_id, heqcomp, hEqToHomMap]
  rw [hcell_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, hcompapp, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, hWRm, hWLm, hAssocComp, hAssocInvComp, hLeftUnitorComp,
    hMapNatComp, Category.id_comp, Category.comp_id, heqcomp,
    hEqToHomMap]
  have heqCast2 : eqToHom (congrArg ((A.inv ≫ P).app ⟨W⟩).toFunctor.obj
        (congrArg (fun m => ((HodgeAtoms.Stack.ofPresheafHom m).app ⟨W⟩).toFunctor.obj
          ⟨⟨x⟩⟩) hp_ours)) =
      ((P.app ⟨W⟩).toFunctor.map
        (eqToHom (congrArg (fun t => ((A.inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩)) hpoint))) :=
    (hEqToHomMap (A.inv ≫ P)
      (congrArg (fun m => ((HodgeAtoms.Stack.ofPresheafHom m).app ⟨W⟩).toFunctor.obj
        ⟨⟨x⟩⟩) hp_ours)).symm.trans
      (congrArg ((P.app ⟨W⟩).toFunctor.map) (hEqToHomMap A.inv
        (congrArg (fun m => ((HodgeAtoms.Stack.ofPresheafHom m).app ⟨W⟩).toFunctor.obj
          ⟨⟨x⟩⟩) hp_ours)))
  rw [heqCast2, ← hl21]
  haveI := representedFibre_isThin A W
  calc (((P.app ⟨W⟩).toFunctor.map
          (eqToHom (congrArg (fun t => ((A.inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩)) hpoint))) ≫
        ((((P.app ⟨W⟩).toFunctor.map ((A.unit.inv.as.app ⟨W⟩).toNatTrans.app y)) ≫ 𝟙 _) ≫
          ((P.app ⟨W⟩).toFunctor.map δ'.hom)) ≫ 𝟙 _)
      = (((P.app ⟨W⟩).toFunctor.map
            (eqToHom (congrArg (fun t => ((A.inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩)) hpoint))) ≫
          (((P.app ⟨W⟩).toFunctor.map ((A.unit.inv.as.app ⟨W⟩).toNatTrans.app y)) ≫ 𝟙 _) ≫
            ((P.app ⟨W⟩).toFunctor.map δ'.hom)) :=
        congrArg _ (Category.comp_id _)
    _ = (((P.app ⟨W⟩).toFunctor.map
            (eqToHom (congrArg (fun t => ((A.inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩)) hpoint))) ≫
          (((P.app ⟨W⟩).toFunctor.map ((A.unit.inv.as.app ⟨W⟩).toNatTrans.app y)) ≫
            ((P.app ⟨W⟩).toFunctor.map δ'.hom))) :=
        congrArg (fun t => ((P.app ⟨W⟩).toFunctor.map
            (eqToHom (congrArg (fun t => ((A.inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩)) hpoint))) ≫ t)
          (congrArg (fun t => t ≫ ((P.app ⟨W⟩).toFunctor.map δ'.hom))
            (Category.comp_id ((P.app ⟨W⟩).toFunctor.map
              ((A.unit.inv.as.app ⟨W⟩).toNatTrans.app y))))
    _ = ((P.app ⟨W⟩).toFunctor.map
          (eqToHom (congrArg (fun t => ((A.inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩)) hpoint) ≫
            (((A.unit.inv.as.app ⟨W⟩).toNatTrans.app y) ≫ δ'.hom))) :=
        (congrArg _ (CategoryTheory.Functor.map_comp _ _ _).symm).trans
          (CategoryTheory.Functor.map_comp _ _ _).symm
    _ = (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)).app ⟨W⟩).toFunctor.map
          κ.hom) :=
        congrArg _ (Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- For a square of pseudofunctor morphisms with atlas comparison `e`, the
level maps of the square assemble, for arbitrary algebraic-space models of the
two relative Čech diagrams, into a map of strictified represented diagrams
whose point operation is the prescribed relative Čech square point operation. -/
theorem relativeCechSquareStrictifyMap_exists
    {X S X' S' : StackInGroupoids.{u}} {U U' : SchPseudofunctor.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {t : U ⟶ S.toSchPseudofunctor} {t' : U' ⟶ S'.toSchPseudofunctor} {b : U' ⟶ U}
    (comm : h' ≫ f ≅ f' ≫ h) (e : b ≫ t ≅ t' ≫ h)
    {A A' : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    (eA : ∀ n, Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f t).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (Spaces.AlgSpace.toPresheaf.obj (A n))))
    (eA' : ∀ n, Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (Spaces.AlgSpace.toPresheaf.obj (A' n)))) :
    ∃ p : strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t') A' eA' ⟶
      strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f t) A eA,
      ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ)
        (x : (Spaces.AlgSpace.toPresheaf.obj (A' n)).obj W),
        Nonempty (((eA n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨(p.app n).hom.app W x⟩⟩ ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e (Fin (n.unop.len + 1)) ⟨W⟩
            (((eA' n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) := by
  let component (n : SemiSimplexCategoryᵒᵖ) :=
    (relativeCechSquareLevelMap comm e (Fin (n.unop.len + 1))).1
  let square {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) :=
    relativeCechSquareReindex comm e
      (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k)
      (fun W => representedFibre_isThin (eA j) W.as)
  refine ⟨strictifyRepresentedDiagramMap component square eA' eA, fun n W x => ?_⟩
  let x' := ((eA' n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  let y := ((component n).app ⟨W⟩).toFunctor.obj x'
  exact ⟨((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eA n).unit ⟨W⟩)).app y).symm ≪≫
    (relativeCechSquareLevelMap_point comm e (Fin (n.unop.len + 1)) ⟨W⟩ x').some⟩


/-- Unfolding equation for `relativeCechObjectAugmentationIso`. -/
theorem relativeCechObjectAugmentationIso_eq {X S X' S' : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor)
    {p : (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f' a'.map) (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1) (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)) ⟶ (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map) (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1) (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    (θ : ∀ n, HodgeAtoms.Stack.ofPresheafHom (p.app n).hom ≫ relativeCechSourceAugmentation hS f hf a n ≅ relativeCechSourceAugmentation hS' f' hf' a' n ≫ h')
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))) :
    relativeCechObjectAugmentationIso hS hS' f f' hf hf' h' a a' p θ U =
      let n := U.obj.right
      let l := Limits.pullback.fst (p.app U.obj.right).hom U.obj.hom.hom
      let π := Limits.pullback.snd (p.app U.obj.right).hom U.obj.hom.hom
      let c : HodgeAtoms.Stack.ofPresheafHom l ≫ HodgeAtoms.Stack.ofPresheafHom (p.app n).hom ≅
          HodgeAtoms.Stack.ofPresheafHom π ≫ HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp l (p.app n).hom).symm ≪≫
          eqToIso (congrArg (fun k => HodgeAtoms.Stack.ofPresheafHom k) Limits.pullback.condition) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp π U.obj.hom.hom
      Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom l)
          (relativeCechSourceAugmentation hS' f' hf' a' n) h' ≪≫
        Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom l) (θ n).symm ≪≫
        (Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom l)
          (HodgeAtoms.Stack.ofPresheafHom (p.app n).hom)
          (relativeCechSourceAugmentation hS f hf a n)).symm ≪≫
        Bicategory.whiskerRightIso c (relativeCechSourceAugmentation hS f hf a n) ≪≫
        Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom π)
          (HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom)
          (relativeCechSourceAugmentation hS f hf a n) := by
  rfl

end HodgeAtoms.Stack
