module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v


attribute [local instance] CategoryTheory.uliftCategory

section ComparisonHelpers

open Limits Opposite

private lemma hom₂_subsingleton {B : Type v} [Bicategory B]
    {K F : B ⥤ᵖ Cat.{u, u+1}}
    (hF : ∀ i (x y : F.obj i), Subsingleton (x ⟶ y))
    {η θ : K ⟶ F} (a b : η ⟶ θ) : a = b := by
  ext i x
  exact @Subsingleton.elim _
    (hF i ((η.app i).toFunctor.obj x) ((θ.app i).toFunctor.obj x)) _ _


private def homOfPoints {B : Type v} [Bicategory B] {K F : B ⥤ᵖ Cat.{u, u+1}}
    (hF : ∀ i (x y : F.obj i), Subsingleton (x ⟶ y))
    (point : ∀ (i : B), K.obj i → F.obj i)
    (map_eq : ∀ (i : B) {x y : K.obj i}, (x ⟶ y) → point i x = point i y)
    (pull_eq : ∀ {i j : B} (a : i ⟶ j) (x : K.obj i),
      point j ((K.map a).toFunctor.obj x) = (F.map a).toFunctor.obj (point i x)) :
    K ⟶ F where
  app i := Functor.toCatHom
    { obj := point i
      map := fun k => eqToHom (map_eq i k)
      map_id := fun x => @Subsingleton.elim _ (hF i _ _) _ _
      map_comp := fun k l => @Subsingleton.elim _ (hF i _ _) _ _ }
  naturality a := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => eqToIso (pull_eq a x))
    (fun k => @Subsingleton.elim _ (hF _ _ _) _ _))
  naturality_naturality e := by
    apply Cat.Hom₂.ext
    ext x
    exact @Subsingleton.elim _ (hF _ _ _) _ _
  naturality_id i := by
    apply Cat.Hom₂.ext
    ext x
    exact @Subsingleton.elim _ (hF _ _ _) _ _
  naturality_comp a b := by
    apply Cat.Hom₂.ext
    ext x
    exact @Subsingleton.elim _ (hF _ _ _) _ _



private noncomputable def invPoint {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (T : Scheme.{u})
    (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (schemeStackMap f) (schemeStackMap g)).obj ⟨op T⟩) : T ⟶ C' :=
  sq.lift (pt (yoneda.obj C) x.fst) (pt (yoneda.obj S') x.snd)
    (hom_eq (yoneda.obj S) x.iso.hom)

private noncomputable def invMap {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} (schemeStackMap f) (schemeStackMap g) ⟶
      (schemeStack C').toSchPseudofunctor :=
  homOfPoints (fun i (x y : (schemeStack C').toSchPseudofunctor.obj i) =>
      ⟨fun a b => Discrete.hom_eq⟩)
    (fun i x => (⟨⟨invPoint f g f' g' sq i.as.unop x⟩⟩ :
      (schemeStack C').toSchPseudofunctor.obj i))
    (by
      intro i x y k
      refine ULift.ext (Discrete.ext ?_)
      apply sq.hom_ext
      · refine (sq.lift_fst _ _ _).trans (Eq.trans ?_ (sq.lift_fst _ _ _).symm)
        exact hom_eq (yoneda.obj C) k.fst
      · refine (sq.lift_snd _ _ _).trans (Eq.trans ?_ (sq.lift_snd _ _ _).symm)
        exact hom_eq (yoneda.obj S') k.snd)
    (by
      intro i j a x
      refine ULift.ext (Discrete.ext ?_)
      apply sq.hom_ext
      · refine (sq.lift_fst _ _ _).trans (Eq.trans ?_
          (congrArg (a.as.unop ≫ ·) (sq.lift_fst _ _ _)).symm)
        rfl
      · refine (sq.lift_snd _ _ _).trans (Eq.trans ?_
          (congrArg (a.as.unop ≫ ·) (sq.lift_snd _ _ _)).symm)
        rfl)


private lemma isoOfProjections {C : Type v} [Category C]
    {K F H G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u+1}}
    (hG : ∀ i (x y : G.obj i), Subsingleton (x ⟶ y))
    (f : F ⟶ G)
    (g : H ⟶ G)
    (L L' : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g)
    (μA : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1, u} f g ≅
      L' ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1, u} f g)
    (μB : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f g ≅
      L' ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f g) :
    Nonempty (L ≅ L') := by
  have U := (twoFibreProduct_universal.{u,u+1} f g K).2
  obtain ⟨h, ⟨hA, hB⟩, -⟩ := U L L' μA.hom μB.hom (hom₂_subsingleton hG _ _)
  obtain ⟨k, ⟨kA, kB⟩, -⟩ := U L' L μA.inv μB.inv (hom₂_subsingleton hG _ _)
  obtain ⟨_, _, uL⟩ := U L L (𝟙 _) (𝟙 _) (hom₂_subsingleton hG _ _)
  obtain ⟨_, _, uL'⟩ := U L' L' (𝟙 _) (𝟙 _) (hom₂_subsingleton hG _ _)
  refine ⟨⟨h, k, ?_, ?_⟩⟩
  · exact (uL _ ⟨by rw [Bicategory.comp_whiskerRight, hA, kA, Iso.hom_inv_id],
        by rw [Bicategory.comp_whiskerRight, hB, kB, Iso.hom_inv_id]⟩).trans
      (uL _ ⟨Bicategory.id_whiskerRight _ _, Bicategory.id_whiskerRight _ _⟩).symm
  · exact (uL' _ ⟨by rw [Bicategory.comp_whiskerRight, kA, hA, Iso.inv_hom_id],
        by rw [Bicategory.comp_whiskerRight, kB, hB, Iso.inv_hom_id]⟩).trans
      (uL' _ ⟨Bicategory.id_whiskerRight _ _, Bicategory.id_whiskerRight _ _⟩).symm

end ComparisonHelpers

open Opposite in
/-- The representable stack of a Cartesian base change is equivalent to the chosen
2-fibre product of the representable stacks, compatibly with the induced projection
morphisms and the commutativity cell. -/
@[blueprint "scheme_stack_cartesian_comparison"]
theorem schemeStackCartesianComparison {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) :
    let F := schemeStackMap f
    let G := schemeStackMap g
    let A := schemeStackMap g'
    let B := schemeStackMap f'
    let P := twoFibreProductStack F G
    let p := TauCeti.Stack.twoFiberProduct.fst.{u+1, u} F G
    let q := TauCeti.Stack.twoFiberProduct.snd.{u+1, u} F G
    let σ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C').toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
        (A.vcomp F) (B.vcomp G) :=
      schemeStackSquareCell f g f' g' sq
    ∃ (e : Bicategory.Equivalence (schemeStack C').toSchPseudofunctor P.toSchPseudofunctor)
      (ep : e.hom ≫ p ≅ A) (eq : e.hom ≫ q ≅ B),
      ep.hom ▷ F ≫ σ.hom =
        (α_ e.hom p F).hom ≫ e.hom ◁ (twoFibreProductComm.{u,u+1} F G).hom ≫
          (α_ e.hom q G).inv ≫ eq.hom ▷ G := by
  intro F G A B P p q σ
  obtain ⟨L, eA, eB, -⟩ :=
    (twoFibreProduct_universal.{u,u+1} F G (schemeStack C').toSchPseudofunctor).1 A B σ
  let M := invMap f g f' g' sq
  have hunit : 𝟙 (schemeStack C').toSchPseudofunctor = L ≫ M := by
    apply strongTrans_eq_of_pt
    intro T x
    have h1 : pt (yoneda.obj C) ((L.app ⟨op T⟩).toFunctor.obj x).fst = pt (yoneda.obj C') x ≫ g' :=
      hom_eq (yoneda.obj C) ((eA.hom.as.app ⟨op T⟩).toNatTrans.app x)
    have h2 : pt (yoneda.obj S') ((L.app ⟨op T⟩).toFunctor.obj x).snd = pt (yoneda.obj C') x ≫ f' :=
      hom_eq (yoneda.obj S') ((eB.hom.as.app ⟨op T⟩).toNatTrans.app x)
    change pt (yoneda.obj C') x = invPoint f g f' g' sq T ((L.app ⟨op T⟩).toFunctor.obj x)
    apply sq.hom_ext
    · exact Eq.trans h1.symm (sq.lift_fst _ _ _).symm
    · exact Eq.trans h2.symm (sq.lift_snd _ _ _).symm
  have hMA : M ≫ A = p := by
    apply strongTrans_eq_of_pt
    intro T x
    exact sq.lift_fst _ _ _
  have hMB : M ≫ B = q := by
    apply strongTrans_eq_of_pt
    intro T x
    exact sq.lift_snd _ _ _
  let hG : ∀ i (x y : (schemeStack S).toSchPseudofunctor.obj i), Subsingleton (x ⟶ y) := by
    intro i x y
    exact ⟨fun a b => Discrete.hom_eq⟩
  obtain ⟨counit⟩ := isoOfProjections hG F G (M ≫ L) (𝟙 _)
    (α_ M L p ≪≫ Bicategory.whiskerLeftIso M eA ≪≫ eqToIso hMA ≪≫ (λ_ p).symm)
    (α_ M L q ≪≫ Bicategory.whiskerLeftIso M eB ≪≫ eqToIso hMB ≪≫ (λ_ q).symm)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso hunit) counit, eA, eB,
    hom₂_subsingleton hG _ _⟩

end HodgeAtoms.Stack
