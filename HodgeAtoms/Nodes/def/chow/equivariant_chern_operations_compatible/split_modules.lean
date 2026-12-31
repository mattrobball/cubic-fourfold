module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

/-- Sections of a scheme realization, read as sections of the module on the big site. -/
private def realizationToCarrier (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
    (M.pullback y.unop).obj.val.obj (op ⊤) ⟶ M.carrier.val.obj y :=
  ((Scheme.Modules.pullbackId y.unop.base).inv.app (M.pullback y.unop).obj).val.app (op ⊤) ≫
    (M.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))

/-- Sections of the module on the big site, read as sections of the scheme realization. -/
private def carrierToRealization (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
    M.carrier.val.obj y ⟶ (M.pullback y.unop).obj.val.obj (op ⊤) :=
  (M.pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop))) ≫
    ((Scheme.Modules.pullbackId y.unop.base).hom.app (M.pullback y.unop).obj).val.app (op ⊤)

private theorem carrierToRealization_comp (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
    carrierToRealization M y ≫ realizationToCarrier M y = 𝟙 _ := by
  have h1 := congrArg (fun α => (α.app (M.pullback y.unop).obj).val.app (op ⊤))
    (Scheme.Modules.pullbackId y.unop.base).hom_inv_id
  have h2 := congrArg (fun q => q.app (op (Over.mk (𝟙 y.unop))))
    (M.pullbackIso y.unop).hom_inv_id
  unfold carrierToRealization realizationToCarrier
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg _ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h1).trans (Category.id_comp _)))).trans ?_
  exact h2

private theorem realizationToCarrier_comp (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
    realizationToCarrier M y ≫ carrierToRealization M y = 𝟙 _ := by
  have h1 := congrArg (fun α => (α.app (M.pullback y.unop).obj).val.app (op ⊤))
    (Scheme.Modules.pullbackId y.unop.base).inv_hom_id
  have h2 := congrArg (fun q => q.app (op (Over.mk (𝟙 y.unop))))
    (M.pullbackIso y.unop).inv_hom_id
  unfold carrierToRealization realizationToCarrier
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg _ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h2).trans (Category.id_comp _)))).trans ?_
  exact h1

private theorem carrierToRealization_toCarrier (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) (s) :
    (realizationToCarrier M y).hom ((carrierToRealization M y).hom s) = s :=
  congrArg (fun q => q.hom s) (carrierToRealization_comp M y)

private theorem realizationToCarrier_toRealization (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) (s) :
    (carrierToRealization M y).hom ((realizationToCarrier M y).hom s) = s :=
  congrArg (fun q => q.hom s) (realizationToCarrier_comp M y)

/-- A stack module whose realizations all have rank zero has zero identity. -/
@[blueprint "stack_locally_free_id_zero_of_rank_zero"]
theorem stackFiniteLocallyFree_id_eq_zero_of_rank_zero (M : StackFiniteLocallyFreeModule Z)
    (h : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = 0) :
    𝟙 M.carrier = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro y
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  have hz : IsZero (M.pullback y.unop).obj :=
    (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mpr (h y.unop)
  have h0 := (IsZero.iff_id_eq_zero _).mp hz
  have hs : (carrierToRealization M y).hom s = 0 :=
    congrArg (fun φ : (M.pullback y.unop).obj ⟶ (M.pullback y.unop).obj =>
      (φ.val.app (op ⊤)) ((carrierToRealization M y).hom s)) h0
  have := carrierToRealization_toCarrier M y s
  rw [hs, map_zero] at this
  exact this.symm

variable (M N : StackFiniteLocallyFreeModule Z)
  (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ)

private def sectionsInl : (M.pullback y.unop).obj.val.obj (op ⊤) ⟶
    (stackFiniteLocallyFree_biprod M N).carrier.val.obj y :=
  (biprod.inl : M.pullback y.unop ⟶ M.pullback y.unop ⊞ N.pullback y.unop).hom.val.app (op ⊤)

private def sectionsInr : (N.pullback y.unop).obj.val.obj (op ⊤) ⟶
    (stackFiniteLocallyFree_biprod M N).carrier.val.obj y :=
  (biprod.inr : N.pullback y.unop ⟶ M.pullback y.unop ⊞ N.pullback y.unop).hom.val.app (op ⊤)

private def sectionsFst : (stackFiniteLocallyFree_biprod M N).carrier.val.obj y ⟶
    (M.pullback y.unop).obj.val.obj (op ⊤) :=
  (biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶ M.pullback y.unop).hom.val.app (op ⊤)

private def sectionsSnd : (stackFiniteLocallyFree_biprod M N).carrier.val.obj y ⟶
    (N.pullback y.unop).obj.val.obj (op ⊤) :=
  (biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶ N.pullback y.unop).hom.val.app (op ⊤)

private theorem sectionsInl_fst : sectionsInl M N y ≫ sectionsFst M N y = 𝟙 _ :=
  congrArg (fun q => q.hom.val.app (op ⊤))
    (biprod.inl_fst (X := M.pullback y.unop) (Y := N.pullback y.unop))

private theorem sectionsInr_fst : sectionsInr M N y ≫ sectionsFst M N y = 0 :=
  congrArg (fun q => q.hom.val.app (op ⊤))
    (biprod.inr_fst (X := M.pullback y.unop) (Y := N.pullback y.unop))

private theorem sectionsInl_snd : sectionsInl M N y ≫ sectionsSnd M N y = 0 :=
  congrArg (fun q => q.hom.val.app (op ⊤))
    (biprod.inl_snd (X := M.pullback y.unop) (Y := N.pullback y.unop))

private theorem sectionsInr_snd : sectionsInr M N y ≫ sectionsSnd M N y = 𝟙 _ :=
  congrArg (fun q => q.hom.val.app (op ⊤))
    (biprod.inr_snd (X := M.pullback y.unop) (Y := N.pullback y.unop))

private theorem sections_total :
    sectionsFst M N y ≫ sectionsInl M N y + sectionsSnd M N y ≫ sectionsInr M N y = 𝟙 _ :=
  congrArg (fun q => q.hom.val.app (op ⊤))
    (biprod.total (X := M.pullback y.unop) (Y := N.pullback y.unop))

private theorem biprod_fst_val_app :
    (stackFiniteLocallyFree_biprod_fst M N).val.app y =
      sectionsFst M N y ≫ realizationToCarrier M y :=
  stackFiniteLocallyFree_biprod_fst_app M N y

private theorem biprod_snd_val_app :
    (stackFiniteLocallyFree_biprod_snd M N).val.app y =
      sectionsSnd M N y ≫ realizationToCarrier N y :=
  stackFiniteLocallyFree_biprod_snd_app M N y

private theorem biprod_sections_ext
    (s t : (stackFiniteLocallyFree_biprod M N).carrier.val.obj y)
    (h1 : (stackFiniteLocallyFree_biprod_fst M N).val.app y s =
      (stackFiniteLocallyFree_biprod_fst M N).val.app y t)
    (h2 : (stackFiniteLocallyFree_biprod_snd M N).val.app y s =
      (stackFiniteLocallyFree_biprod_snd M N).val.app y t) : s = t := by
  have key (X : StackFiniteLocallyFreeModule Z)
      (u v : (X.pullback y.unop).obj.val.obj (op ⊤))
      (h : (realizationToCarrier X y).hom u = (realizationToCarrier X y).hom v) : u = v := by
    have := congrArg (carrierToRealization X y).hom h
    rwa [realizationToCarrier_toRealization, realizationToCarrier_toRealization] at this
  have e1 : (sectionsFst M N y).hom s = (sectionsFst M N y).hom t := by
    refine key M _ _ ?_
    rw [biprod_fst_val_app] at h1
    exact h1
  have e2 : (sectionsSnd M N y).hom s = (sectionsSnd M N y).hom t := by
    refine key N _ _ ?_
    rw [biprod_snd_val_app] at h2
    exact h2
  have total (w : (stackFiniteLocallyFree_biprod M N).carrier.val.obj y) :
      (sectionsInl M N y).hom ((sectionsFst M N y).hom w) +
        (sectionsInr M N y).hom ((sectionsSnd M N y).hom w) = w :=
    congrArg (fun q => q.hom w) (sections_total M N y)
  rw [← total s, ← total t, e1, e2]

variable {y}

/-- Morphisms into a direct sum of stack modules are determined by the two projections. -/
@[blueprint "stack_locally_free_biprod_hom_ext"]
theorem stackFiniteLocallyFree_biprod_hom_ext
    {P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))}
    (g h : P ⟶ (stackFiniteLocallyFree_biprod M N).carrier)
    (h1 : g ≫ stackFiniteLocallyFree_biprod_fst M N = h ≫ stackFiniteLocallyFree_biprod_fst M N)
    (h2 : g ≫ stackFiniteLocallyFree_biprod_snd M N = h ≫ stackFiniteLocallyFree_biprod_snd M N) :
    g = h := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro y
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact biprod_sections_ext M N y _ _
    (congrArg (fun q => q.val.app y s) h1) (congrArg (fun q => q.val.app y s) h2)

/-- A pair of morphisms into the summands gives a morphism into the direct sum. -/
@[blueprint "stack_locally_free_biprod_lift"]
theorem stackFiniteLocallyFree_biprod_exists_lift
    {P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))}
    (a : P ⟶ M.carrier) (b : P ⟶ N.carrier) :
    ∃ g : P ⟶ (stackFiniteLocallyFree_biprod M N).carrier,
      g ≫ stackFiniteLocallyFree_biprod_fst M N = a ∧
        g ≫ stackFiniteLocallyFree_biprod_snd M N = b := by
  let app (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
      P.val.obj y ⟶ (stackFiniteLocallyFree_biprod M N).carrier.val.obj y :=
    (a.val.app y ≫ carrierToRealization M y ≫ sectionsInl M N y :
        P.val.obj y ⟶ (stackFiniteLocallyFree_biprod M N).carrier.val.obj y) +
      (b.val.app y ≫ carrierToRealization N y ≫ sectionsInr M N y :
        P.val.obj y ⟶ (stackFiniteLocallyFree_biprod M N).carrier.val.obj y)
  have hfst (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) (s : P.val.obj y) :
      (stackFiniteLocallyFree_biprod_fst M N).val.app y ((app y).hom s) = a.val.app y s := by
    have e1 (w : (M.pullback y.unop).obj.val.obj (op ⊤)) :
        (sectionsFst M N y).hom ((sectionsInl M N y).hom w) = w :=
      congrArg (fun q => q.hom w) (sectionsInl_fst M N y)
    have e2 (w : (N.pullback y.unop).obj.val.obj (op ⊤)) :
        (sectionsFst M N y).hom ((sectionsInr M N y).hom w) = 0 :=
      congrArg (fun q => q.hom w) (sectionsInr_fst M N y)
    have e3 : (sectionsFst M N y).hom ((app y).hom s) =
        (carrierToRealization M y).hom (a.val.app y s) := by
      change (sectionsFst M N y).hom ((sectionsInl M N y).hom
          ((carrierToRealization M y).hom (a.val.app y s)) +
        (sectionsInr M N y).hom ((carrierToRealization N y).hom (b.val.app y s))) = _
      rw [map_add, e1, e2, add_zero]
    rw [biprod_fst_val_app]
    change (realizationToCarrier M y).hom ((sectionsFst M N y).hom ((app y).hom s)) = _
    rw [e3]
    exact carrierToRealization_toCarrier M y _
  have hsnd (y : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) (s : P.val.obj y) :
      (stackFiniteLocallyFree_biprod_snd M N).val.app y ((app y).hom s) = b.val.app y s := by
    have e1 (w : (M.pullback y.unop).obj.val.obj (op ⊤)) :
        (sectionsSnd M N y).hom ((sectionsInl M N y).hom w) = 0 :=
      congrArg (fun q => q.hom w) (sectionsInl_snd M N y)
    have e2 (w : (N.pullback y.unop).obj.val.obj (op ⊤)) :
        (sectionsSnd M N y).hom ((sectionsInr M N y).hom w) = w :=
      congrArg (fun q => q.hom w) (sectionsInr_snd M N y)
    have e3 : (sectionsSnd M N y).hom ((app y).hom s) =
        (carrierToRealization N y).hom (b.val.app y s) := by
      change (sectionsSnd M N y).hom ((sectionsInl M N y).hom
          ((carrierToRealization M y).hom (a.val.app y s)) +
        (sectionsInr M N y).hom ((carrierToRealization N y).hom (b.val.app y s))) = _
      rw [map_add, e1, e2, zero_add]
    rw [biprod_snd_val_app]
    change (realizationToCarrier N y).hom ((sectionsSnd M N y).hom ((app y).hom s)) = _
    rw [e3]
    exact carrierToRealization_toCarrier N y _
  refine ⟨{ val := { app := app, naturality := fun {y y'} f => ?_ } }, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    refine biprod_sections_ext M N y' _ _ ?_ ?_
    · refine (hfst y' (P.val.map f s)).trans ?_
      refine (PresheafOfModules.naturality_apply a.val f s).trans ?_
      refine Eq.trans ?_ (PresheafOfModules.naturality_apply
        (stackFiniteLocallyFree_biprod_fst M N).val f (app y s)).symm
      exact congrArg (M.carrier.val.map f) (hfst y s).symm
    · refine (hsnd y' (P.val.map f s)).trans ?_
      refine (PresheafOfModules.naturality_apply b.val f s).trans ?_
      refine Eq.trans ?_ (PresheafOfModules.naturality_apply
        (stackFiniteLocallyFree_biprod_snd M N).val f (app y s)).symm
      exact congrArg (N.carrier.val.map f) (hsnd y s).symm
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro y
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact hfst y s
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro y
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact hsnd y s

/-- A direct sum of stack modules is a split extension of one summand by the other. -/
@[blueprint "stack_locally_free_biprod_splitting"]
theorem stackFiniteLocallyFree_biprod_splitting :
    ∃ (i : N.carrier ⟶ (stackFiniteLocallyFree_biprod M N).carrier)
      (s : M.carrier ⟶ (stackFiniteLocallyFree_biprod M N).carrier),
      i ≫ stackFiniteLocallyFree_biprod_snd M N = 𝟙 N.carrier ∧
      s ≫ stackFiniteLocallyFree_biprod_fst M N = 𝟙 M.carrier ∧
      i ≫ stackFiniteLocallyFree_biprod_fst M N = 0 ∧
      stackFiniteLocallyFree_biprod_snd M N ≫ i +
        stackFiniteLocallyFree_biprod_fst M N ≫ s =
          𝟙 (stackFiniteLocallyFree_biprod M N).carrier := by
  obtain ⟨i, hi1, hi2⟩ := stackFiniteLocallyFree_biprod_exists_lift M N
    (0 : N.carrier ⟶ M.carrier) (𝟙 N.carrier)
  obtain ⟨s, hs1, hs2⟩ := stackFiniteLocallyFree_biprod_exists_lift M N
    (𝟙 M.carrier) (0 : M.carrier ⟶ N.carrier)
  refine ⟨i, s, hi2, hs1, hi1, ?_⟩
  apply stackFiniteLocallyFree_biprod_hom_ext M N
  · rw [Preadditive.add_comp, Category.assoc, Category.assoc, hi1, hs1, comp_zero, zero_add,
      Category.comp_id, Category.id_comp]
  · rw [Preadditive.add_comp, Category.assoc, Category.assoc, hi2, hs2, comp_zero, add_zero,
      Category.comp_id, Category.id_comp]

end HodgeAtoms.Stack
