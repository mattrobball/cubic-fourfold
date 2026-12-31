module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence

/-!
# Laws of the derived pullback along morphisms of Deligne-Mumford stacks

The composition isomorphisms and the isomorphisms given by 2-cells, evaluated at an object.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

/-- The formal step: five commuting squares and one identity between the comparison morphisms give
the equality of the two composites. -/
private theorem factorisation_coherence_formal {C : Type*} [Category C]
    {A B B' B'' D E F G H H' A₁ A₂ A₃ A₄ : C}
    {c₁ : A ⟶ B} {x : B ⟶ B'} {y : B' ⟶ B''} (z : D ≅ B'') (th : E ≅ D) {m₁ : E ⟶ F}
    {p : A ⟶ G} {q : G ⟶ H} {v : H ⟶ H'} {w : H' ⟶ F}
    {t₁ : A ⟶ A₁} {c₂ : A₁ ⟶ B'} {t₂ : A₂ ⟶ A₁} {c₃ : A₂ ⟶ D} {t₃ : A₃ ⟶ A₂} {c₄ : A₃ ⟶ E}
    {t₄ : A₃ ⟶ A₄} {c₅ : A₄ ⟶ H'} {t₅ : G ⟶ A₄} {t₂' : A₁ ⟶ A₂} {t₄' : A₄ ⟶ A₃}
    (h₁ : t₁ ≫ c₂ = c₁ ≫ x) (h₂ : t₂ ≫ c₂ ≫ y = c₃ ≫ z.hom) (h₃ : t₃ ≫ c₃ = c₄ ≫ th.hom)
    (h₄ : t₄ ≫ c₅ ≫ w = c₄ ≫ m₁) (h₅ : t₅ ≫ c₅ = q ≫ v)
    (hc : t₁ ≫ t₂' = p ≫ t₅ ≫ t₄' ≫ t₃) (i₂ : t₂' ≫ t₂ = 𝟙 _) (i₄ : t₄' ≫ t₄ = 𝟙 _) :
    c₁ ≫ (x ≫ y) ≫ z.inv ≫ th.inv ≫ m₁ = p ≫ q ≫ v ≫ w := by
  have e₁ : c₁ ≫ x ≫ y = p ≫ t₅ ≫ t₄' ≫ c₄ ≫ th.hom ≫ z.hom := by
    calc c₁ ≫ x ≫ y = t₁ ≫ c₂ ≫ y := by rw [← Category.assoc, ← h₁, Category.assoc]
      _ = t₁ ≫ (t₂' ≫ t₂) ≫ c₂ ≫ y := by rw [i₂, Category.id_comp]
      _ = (t₁ ≫ t₂') ≫ c₃ ≫ z.hom := by rw [← h₂]; simp only [Category.assoc]
      _ = p ≫ t₅ ≫ t₄' ≫ (t₃ ≫ c₃) ≫ z.hom := by rw [hc]; simp only [Category.assoc]
      _ = _ := by rw [h₃]; simp only [Category.assoc]
  calc c₁ ≫ (x ≫ y) ≫ z.inv ≫ th.inv ≫ m₁
      = (c₁ ≫ x ≫ y) ≫ z.inv ≫ th.inv ≫ m₁ := by simp only [Category.assoc]
    _ = p ≫ t₅ ≫ t₄' ≫ c₄ ≫ m₁ := by rw [e₁]; simp
    _ = p ≫ t₅ ≫ (t₄' ≫ t₄) ≫ c₅ ≫ w := by rw [← h₄]; simp only [Category.assoc]
    _ = p ≫ (t₅ ≫ c₅) ≫ w := by rw [i₄, Category.id_comp, Category.assoc]
    _ = _ := by rw [h₅, Category.assoc]

variable {X Y Z W : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
  (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Y)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Z)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves W)]

omit [HasDerivedCategory.{u + 1} (ModuleSheaves Z)] [HasDerivedCategory.{u + 1} (ModuleSheaves W)] in
/-- The isomorphism of pullback functors given by a composite of 2-cells is the composite. -/
theorem dmEtaleDerivedTwoMorphism_trans_app
    {f g k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (a : f ≅ g) (b : g ≅ k)
    (K : DerivedCategory (ModuleSheaves X)) :
    (dmEtaleDerivedTwoMorphism hX hY (a ≪≫ b)).hom.app K =
      (dmEtaleDerivedTwoMorphism hX hY a).hom.app K ≫
        (dmEtaleDerivedTwoMorphism hX hY b).hom.app K := by
  exact congrArg (fun e => e.hom.app K) (dmEtaleDerivedPullbackVerticalComposition hX hY a b)

omit [HasDerivedCategory.{u + 1} (ModuleSheaves Z)] [HasDerivedCategory.{u + 1} (ModuleSheaves W)] in
/-- The identity 2-cell gives the identity of the pullback functor. -/
theorem dmEtaleDerivedTwoMorphism_refl_app
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (K : DerivedCategory (ModuleSheaves X)) :
    (dmEtaleDerivedTwoMorphism hX hY (Iso.refl f)).hom.app K = 𝟙 _ := by
  have h := dmEtaleDerivedTwoMorphism_trans_app hX hY (Iso.refl f) (Iso.refl f) K
  rw [show Iso.refl f ≪≫ Iso.refl f = Iso.refl f from Iso.refl_trans _] at h
  exact (cancel_epi ((dmEtaleDerivedTwoMorphism hX hY (Iso.refl f)).hom.app K)).mp
    (h.symm.trans (Category.comp_id _).symm)

omit [HasDerivedCategory.{u + 1} (ModuleSheaves W)] in
/-- Whiskering a 2-cell on the left corresponds to pulling back the isomorphism it gives. -/
theorem dmDerivedPullbackCompIso_whiskerLeft_app
    {f f' : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (a : f ≅ f')
    (K : DerivedCategory (ModuleSheaves X)) :
    (dmEtaleDerivedTwoMorphism hX hZ (Bicategory.whiskerLeftIso g a)).hom.app K ≫
        (dmDerivedPullbackCompIso f' g hX hY hZ).hom.app K =
      (dmDerivedPullbackCompIso f g hX hY hZ).hom.app K ≫
        (dmStackDerivedPullback g hY hZ).map ((dmEtaleDerivedTwoMorphism hX hY a).hom.app K) := by
  have hw := dmEtaleDerivedPullbackWhiskering hX hY hZ a (Iso.refl g)
  rw [show Bicategory.whiskerLeftIso g a ≪≫ Bicategory.whiskerRightIso (Iso.refl g) f' =
    Bicategory.whiskerLeftIso g a by apply Iso.ext; simp] at hw
  have hK := congrArg (fun e => e.hom.app K) hw
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app] at hK
  rw [dmEtaleDerivedTwoMorphism_refl_app] at hK
  exact hK.trans (congrArg (fun z => (dmDerivedPullbackCompIso f g hX hY hZ).hom.app K ≫ z)
    (Category.comp_id _))

omit [HasDerivedCategory.{u + 1} (ModuleSheaves W)] in
/-- Whiskering a 2-cell on the right corresponds to the isomorphism it gives at the pulled back
object. -/
theorem dmDerivedPullbackCompIso_whiskerRight_app
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {g g' : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (b : g ≅ g')
    (K : DerivedCategory (ModuleSheaves X)) :
    (dmEtaleDerivedTwoMorphism hX hZ (Bicategory.whiskerRightIso b f)).hom.app K ≫
        (dmDerivedPullbackCompIso f g' hX hY hZ).hom.app K =
      (dmDerivedPullbackCompIso f g hX hY hZ).hom.app K ≫
        (dmEtaleDerivedTwoMorphism hY hZ b).hom.app ((dmStackDerivedPullback f hX hY).obj K) := by
  have hw := dmEtaleDerivedPullbackWhiskering hX hY hZ (Iso.refl f) b
  rw [show Bicategory.whiskerLeftIso g (Iso.refl f) ≪≫ Bicategory.whiskerRightIso b f =
    Bicategory.whiskerRightIso b f by apply Iso.ext; simp] at hw
  have hK := congrArg (fun e => e.hom.app K) hw
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app] at hK
  rw [dmEtaleDerivedTwoMorphism_refl_app] at hK
  refine hK.trans (congrArg (fun z => (dmDerivedPullbackCompIso f g hX hY hZ).hom.app K ≫ z) ?_)
  exact (congrArg (fun z => z ≫ (dmEtaleDerivedTwoMorphism hY hZ b).hom.app
    ((dmStackDerivedPullback f hX hY).obj K)) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.id_comp _)

/-- The associativity law of the composition isomorphisms. -/
theorem dmDerivedPullbackCompIso_assoc_app
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (h : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) (K : DerivedCategory (ModuleSheaves X)) :
    (dmEtaleDerivedTwoMorphism hX hW (Bicategory.associator h g f)).hom.app K ≫
        (dmDerivedPullbackCompIso (g ≫ f) h hX hZ hW).hom.app K ≫
        (dmStackDerivedPullback h hZ hW).map ((dmDerivedPullbackCompIso f g hX hY hZ).hom.app K) =
      (dmDerivedPullbackCompIso f (h ≫ g) hX hY hW).hom.app K ≫
        (dmDerivedPullbackCompIso g h hY hZ hW).hom.app
          ((dmStackDerivedPullback f hX hY).obj K) := by
  have hw := dmEtaleDerivedPullbackAssociativity hX hY hZ hW f g h
  have hK := congrArg (fun e => e.hom.app K) hw
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id] at hK
  exact hK

/-- Two factorisations of the pullback along a morphism `W ⟶ X`, through `Z ⟶ Y'` and through `Z'`,
agree when the 2-cells do. -/
theorem dmDerivedPullback_factorisation_coherence
    {X Y Z T U : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Y)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Z)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves T)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves U)]
    (g : T.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (r : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (r' : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (t : T.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (s : U.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (a : U.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (α : t ≫ r ≅ g) (α' : s ≫ r' ≅ a ≫ g) (ε : m ≫ r ≅ r') (θ : s ≫ m ≅ a ≫ t)
    (hθ : θ.hom ▷ r = ((Bicategory.associator s m r) ≪≫ Bicategory.whiskerLeftIso s ε ≪≫ α' ≪≫
      ((Bicategory.associator a t r) ≪≫ Bicategory.whiskerLeftIso a α).symm).hom)
    (K : DerivedCategory (ModuleSheaves X)) :
    (dmDerivedPullbackCompIso g a hX hT hU).hom.app K ≫
        (dmStackDerivedPullback a hT hU).map
          ((dmEtaleDerivedTwoMorphism hX hT α.symm).hom.app K ≫
            (dmDerivedPullbackCompIso r t hX hY hT).hom.app K) ≫
        (dmDerivedPullbackCompIso t a hY hT hU).inv.app ((dmStackDerivedPullback r hX hY).obj K) ≫
        (dmEtaleDerivedTwoMorphism hY hU θ).inv.app ((dmStackDerivedPullback r hX hY).obj K) ≫
        (dmDerivedPullbackCompIso m s hY hZ hU).hom.app ((dmStackDerivedPullback r hX hY).obj K) =
      (dmEtaleDerivedTwoMorphism hX hU α'.symm).hom.app K ≫
        (dmDerivedPullbackCompIso r' s hX hZ hU).hom.app K ≫
        (dmStackDerivedPullback s hZ hU).map
          ((dmEtaleDerivedTwoMorphism hX hZ ε.symm).hom.app K ≫
            (dmDerivedPullbackCompIso r m hX hY hZ).hom.app K) := by
  have hcell : Bicategory.whiskerLeftIso a α.symm ≪≫ (Bicategory.associator a t r).symm =
      α'.symm ≪≫ Bicategory.whiskerLeftIso s ε.symm ≪≫ (Bicategory.associator s m r).symm ≪≫
        Bicategory.whiskerRightIso θ r := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, 
      Bicategory.whiskerRightIso_hom, Iso.trans_inv, Bicategory.whiskerLeftIso_inv,
      Category.assoc] at hθ ⊢
    rw [hθ]
    simp
  have h₁ := dmDerivedPullbackCompIso_whiskerLeft_app hX hT hU a α.symm K
  have h₂ := dmDerivedPullbackCompIso_assoc_app hX hY hT hU r t a K
  have h₃ := dmDerivedPullbackCompIso_whiskerRight_app hX hY hU r θ K
  have h₄ := dmDerivedPullbackCompIso_assoc_app hX hY hZ hU r m s K
  have h₅ := dmDerivedPullbackCompIso_whiskerLeft_app hX hZ hU s ε.symm K
  have hc := congrArg (fun e => (dmEtaleDerivedTwoMorphism hX hU e).hom.app K) hcell
  simp only [dmEtaleDerivedTwoMorphism_trans_app] at hc
  have twoInv : ∀ {f f' : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (e : f ≅ f'),
      (dmEtaleDerivedTwoMorphism hX hU e.symm).hom.app K ≫
        (dmEtaleDerivedTwoMorphism hX hU e).hom.app K = 𝟙 _ := by
    intro f f' e
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id, dmEtaleDerivedTwoMorphism_refl_app]
  have i₂ := twoInv (Bicategory.associator a t r)
  have i₄ := twoInv (Bicategory.associator s m r)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact factorisation_coherence_formal
    ((dmDerivedPullbackCompIso t a hY hT hU).app ((dmStackDerivedPullback r hX hY).obj K))
    ((dmEtaleDerivedTwoMorphism hY hU θ).app ((dmStackDerivedPullback r hX hY).obj K))
    h₁ h₂ h₃ h₄ h₅ hc i₂ i₄

end HodgeAtoms.Stack
