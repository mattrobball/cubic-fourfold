module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_derived_restriction_two_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.restriction_face
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false


/-- On a face where the label is trivial, the comparison detects the identity. -/
theorem smoothDerivedRestriction_face_identity {W P X Z : StackInGroupoids.{u}}
    (f : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hfq : IsRepresentableWith (HoldsViaSome @Smooth) (f ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hW : IsDeligneMumford W)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules W)]
    (E : (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).FullSubcategory)
    (σ : (f ≫ q) ≅ (f ≫ q))
    (α : (dmStackDerivedPullback f hX hP).obj ((smoothAtlasDerivedRestriction q hq hX).obj E.obj) ≅
      (dmStackDerivedPullback f hX hP).obj ((smoothAtlasDerivedRestriction q hq hX).obj E.obj))
    (hα : α.hom ≫ (smoothDerivedRestrictionComposition f q hq hfq hX hP).app E.obj =
      (smoothDerivedRestrictionComposition f q hq hfq hX hP).app E.obj ≫
        (smoothDerivedRestrictionTwoIso hfq hfq hP σ).hom.app E.obj)
    (g : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Smooth) (g ≫ f))
    (hσ : Bicategory.whiskerLeftIso g σ = Iso.refl _) :
    (dmStackDerivedPullback g hP hW).mapIso α = Iso.refl _ := by
  have hc := compositionRepresentableSmooth (g ≫ f) q hg hq
  have hi := smoothDerivedRestriction_face g f q (g ≫ f) rfl hq hfq hc hX hP hW E σ α hα
  dsimp only at hi
  rw [hσ, Iso.refl_trans, Iso.self_symm_id, smoothDerivedRestrictionTwoIso_refl] at hi
  let A := (smoothAtlasDerivedRestriction q hq hX).obj E.obj
  let := smoothDerivedRestrictionComposition_isIso (g ≫ f) q hq hc hX hW hg E
  apply Iso.ext
  apply (cancel_mono ((dmDerivedPullbackCompIso f g hX hP hW).inv.app A ≫
    (dmStackDerivedPullbackEqualityAppIso _ _ (rfl : g ≫ f = g ≫ f) hX hW A).hom ≫
    (smoothDerivedRestrictionComposition (g ≫ f) q hq hc hX hW).app E.obj)).mp
  simpa only [Functor.mapIso_hom, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    Category.id_comp] using hi

/-- The labelled product relation on three faces implies the derived cocycle. -/
theorem smoothDerivedRestriction_face_cocycle {W P X Z : StackInGroupoids.{u}}
    (f : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hfq : IsRepresentableWith (HoldsViaSome @Smooth) (f ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hW : IsDeligneMumford W)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules W)]
    (E : (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).FullSubcategory)
    (σ : (f ≫ q) ≅ (f ≫ q))
    (α : (dmStackDerivedPullback f hX hP).obj ((smoothAtlasDerivedRestriction q hq hX).obj E.obj) ≅
      (dmStackDerivedPullback f hX hP).obj ((smoothAtlasDerivedRestriction q hq hX).obj E.obj))
    (hα : α.hom ≫ (smoothDerivedRestrictionComposition f q hq hfq hX hP).app E.obj =
      (smoothDerivedRestrictionComposition f q hq hfq hX hP).app E.obj ≫
        (smoothDerivedRestrictionTwoIso hfq hfq hP σ).hom.app E.obj)
    {a : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (ea : a = f)
    {d₀ d₁ d₂ : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor}
    (H₁₀ : d₁ ≫ f = d₀ ≫ f) (H₀₂ : d₀ ≫ a = d₂ ≫ f) (H₂₁ : d₂ ≫ a = d₁ ≫ a)
    (π : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π)
    (e₀ : d₀ ≫ f = π) (e₁ : d₁ ≫ f = π) (e₂ : d₂ ≫ f = π)
    (hσ :
      let b := fun (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (e : d ≫ f = π) =>
        eqToIso (congrArg (· ≫ q) e.symm) ≪≫ Bicategory.associator d f q
      let t := fun d e => b d e ≪≫ Bicategory.whiskerLeftIso d σ ≪≫ (b d e).symm
      t d₁ e₁ = t d₂ e₂ ≪≫ t d₀ e₀) :
    let A := (smoothAtlasDerivedRestriction q hq hX).obj E.obj
    let θ := α ≪≫ (dmStackDerivedPullbackEqualityAppIso a f ea hX hP A).symm
    (dmStackDerivedPullback d₁ hP hW).mapIso θ =
      dmDerivedCocycleIso hX hP hW inferInstance inferInstance inferInstance H₁₀ H₀₂ H₂₁ A θ := by
  subst a
  let A := (smoothAtlasDerivedRestriction q hq hX).obj E.obj
  have hc := compositionRepresentableSmooth π q hπ hq
  let m := (smoothDerivedRestrictionComposition π q hq hc hX hW).app E.obj
  let : IsIso m := smoothDerivedRestrictionComposition_isIso π q hq hc hX hW hπ E
  let k := fun (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (e : d ≫ f = π) =>
    (dmDerivedPullbackCompIso f d hX hP hW).inv.app A ≫
      (dmStackDerivedPullbackEqualityAppIso _ _ e hX hW A).hom ≫ m
  have sq {d d' : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor}
      (e : d ≫ f = π) (e' : d' ≫ f = π) (r : d ≫ f = d' ≫ f) :
      (dmDerivedPullbackSquareIso hX hP hP hW r A).hom ≫ k d' e' = k d e := by
    have he {i j l : StackInGroupoids.Hom W X} (x : i = j) (y : j = l) :
        (dmStackDerivedPullbackEqualityAppIso i j x hX hW A).hom ≫
        (dmStackDerivedPullbackEqualityAppIso j l y hX hW A).hom =
        (dmStackDerivedPullbackEqualityAppIso i l (x.trans y) hX hW A).hom := by
      subst j l
      rw [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom, Category.id_comp]
    apply (cancel_epi ((dmDerivedPullbackCompIso f d hX hP hW).hom.app A)).mp
    rw [← Category.assoc, dmDerivedPullbackSquareIso_hom]
    simp only [k, Category.assoc, Iso.hom_inv_id_app_assoc]
    exact (reassoc_of% he) r e' m
  have h₀ := smoothDerivedRestriction_face d₀ f q π e₀ hq hfq hc hX hP hW E σ α hα
  have h₁ := smoothDerivedRestriction_face d₁ f q π e₁ hq hfq hc hX hP hW E σ α hα
  have h₂ := smoothDerivedRestriction_face d₂ f q π e₂ hq hfq hc hX hP hW E σ α hα
  dsimp only at h₀ h₁ h₂ hσ ⊢
  rw [hσ, smoothDerivedRestrictionTwoIso_trans hc hc hc, Iso.trans_hom, NatTrans.comp_app] at h₁
  rw [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_symm, Iso.trans_refl, dmDerivedCocycleIso_eq]
  apply Iso.ext
  have : IsIso (k d₁ e₁) := by unfold k; infer_instance
  apply (cancel_mono (k d₁ e₁)).mp
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [sq e₂ e₁ H₂₁, h₂, ← Category.assoc _ (k d₂ e₂), sq e₀ e₂ H₀₂,
    ← Category.assoc _ (k d₀ e₀), h₀, Category.assoc, ← Category.assoc _ (k d₀ e₀),
    sq e₁ e₀ H₁₀, h₁]

end HodgeAtoms.Stack
