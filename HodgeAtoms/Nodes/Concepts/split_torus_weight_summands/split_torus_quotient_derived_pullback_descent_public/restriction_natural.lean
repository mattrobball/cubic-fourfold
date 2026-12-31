module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_derived_restriction_two_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Transport of a family intertwining a labelled restriction is natural on
quasi-coherent complexes whenever its comparison maps are invertible. -/
theorem smoothDerivedRestriction_intertwiner_natural {P X Z : StackInGroupoids.{u}}
    (p q' : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (e : q' = p)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    (label : (p ≫ q) ≅ (p ≫ q)) :
    let F := (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).ι ⋙
      smoothAtlasDerivedRestriction q hq hX
    let L := dmStackDerivedPullback p hX hP
    let κ := smoothDerivedRestrictionComposition p q hq hpq hX hP
    let θ := smoothDerivedRestrictionTwoIso hpq hpq hP label
    let B := fun E => dmStackDerivedPullbackEqualityAppIso q' p e hX hP (F.obj E)
    ∀ (α : ∀ E, L.obj (F.obj E) ≅ L.obj (F.obj E)),
      (∀ E : (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).FullSubcategory,
        IsIso (κ.app E.obj)) →
      (∀ E, (α E).hom ≫ κ.app E.obj = κ.app E.obj ≫ θ.hom.app E.obj) →
      ∀ {E₁ E₂ : (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).FullSubcategory} (f : E₁ ⟶ E₂),
        L.map (F.map f) ≫ (α E₂ ≪≫ (B E₂).symm).hom =
          (α E₁ ≪≫ (B E₁).symm).hom ≫ (dmStackDerivedPullback q' hX hP).map (F.map f) := by
  subst q'
  intro F L κ θ B α hκ hα E₁ E₂ f
  have chase {C : Type (u+2)} [Category.{u+1} C] {U V U' V' : C}
      {x : U ⟶ U'} {y : V ⟶ V'} {c : U ⟶ V} {c' : U' ⟶ V'} [IsIso c']
      {t : V ⟶ V} {t' : V' ⟶ V'} {a : U ⟶ U} {a' : U' ⟶ U'}
      (ha : a ≫ c = c ≫ t) (ha' : a' ≫ c' = c' ≫ t')
      (hx : x ≫ c' = c ≫ y) (hy : y ≫ t' = t ≫ y) : x ≫ a' = a ≫ x := by
    apply (cancel_mono c').mp
    rw [Category.assoc, ha', ← Category.assoc, hx, Category.assoc, hy,
      Category.assoc a, hx, ← Category.assoc a, ha, Category.assoc]
  haveI := hκ E₂
  have hn : L.map (F.map f) ≫ κ.app E₂.obj = κ.app E₁.obj ≫
      (smoothAtlasDerivedRestriction (p ≫ q) hpq hP).map f.hom := κ.naturality f.hom
  have h : L.map (F.map f) ≫ (α E₂).hom = (α E₁).hom ≫ L.map (F.map f) :=
    chase (hα E₁) (hα E₂) hn (θ.hom.naturality f.hom)
  have hb (E) : B E = Iso.refl (L.obj (F.obj E)) :=
    dmStackDerivedPullbackEqualityAppIso_rfl p hX hP (F.obj E)
  have he (E) : α E ≪≫ (B E).symm = α E :=
    (congrArg (fun i => α E ≪≫ i.symm) (hb E)).trans (Iso.trans_refl (α E))
  exact (congrArg (fun i => L.map (F.map f) ≫ i.hom) (he E₂)).trans
    (h.trans (congrArg (fun i => i.hom ≫ L.map (F.map f)) (he E₁).symm))

end HodgeAtoms.Stack
