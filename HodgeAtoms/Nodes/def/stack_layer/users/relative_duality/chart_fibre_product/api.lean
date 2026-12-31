module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {U₁ U₂ : AlgebraicSpaceEtaleObject X}

private theorem chartFibre_transport_app
    {U : AlgebraicSpaceEtaleObject X} {W W₀ : AlgSpace.{u}} (s : W ⟶ W₀) (l : W ⟶ U.V) :
    ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) {V' : AlgebraicSpaceEtaleObject X}
    (π : U ⟶ V') (w : W₀ ⟶ V'.V)
    (hw : l.hom ≫ π.φ.hom = s.hom ≫ w.hom)
    (pt : (ofAlgSpace W).toSchPseudofunctor.obj T),
    ((Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom l.hom) π.iso ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (show (HodgeAtoms.Stack.ofPresheafHom l.hom ≫
                HodgeAtoms.Stack.ofPresheafHom π.φ.hom) ≅
              (HodgeAtoms.Stack.ofPresheafHom s.hom ≫ HodgeAtoms.Stack.ofPresheafHom w.hom) from
            CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw)
          (V'.v : (ofAlgSpace V'.V).toSchPseudofunctor ⟶ X)).hom.as.app T).toNatTrans.app pt =
      (π.iso.hom.as.app T).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom l.hom).app T).toFunctor.obj pt) ≫
        (V'.v.app T).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw).hom.as.app
            T).toNatTrans.app pt) := by
  intro T V' π w hw pt
  dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
    Cat.whiskerRight_app, Cat.associator_inv_app]
  simp only [eqToHom_refl]
  erw [Category.id_comp]
  rfl

private theorem chartFibre_discrete_square :
    ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) {a a' : U₁.V.obj.obj T.as}
    {b b' : U₂.V.obj.obj T.as} (_ : a = a') (_ : b = b')
    (i : (U₁.v.app T).toFunctor.obj (ULift.up (Discrete.mk a)) ≅
      (U₂.v.app T).toFunctor.obj (ULift.up (Discrete.mk b)))
    (j : (U₁.v.app T).toFunctor.obj (ULift.up (Discrete.mk a')) ≅
      (U₂.v.app T).toFunctor.obj (ULift.up (Discrete.mk b')))
    (_ : HEq i j)
    (f₁ : (ULift.up (Discrete.mk a) : (ofAlgSpace U₁.V).toSchPseudofunctor.obj T) ⟶
      ULift.up (Discrete.mk a'))
    (f₂ : (ULift.up (Discrete.mk b) : (ofAlgSpace U₂.V).toSchPseudofunctor.obj T) ⟶
      ULift.up (Discrete.mk b')),
    i.hom ≫ (U₂.v.app T).toFunctor.map f₂ = (U₁.v.app T).toFunctor.map f₁ ≫ j.hom := by
  intro T a a' b b' ha hb
  subst ha hb
  intro i j hij f₁ f₂
  obtain rfl := eq_of_heq hij
  rw [Subsingleton.elim f₁ (𝟙 _), Subsingleton.elim f₂ (𝟙 _)]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp]

/-- After precomposition by a map of algebraic spaces, a pointwise lift to the chart
fibre product induces the prescribed comparison between its two projected maps. -/
@[blueprint "chart_fibre_object_lift_cell"]
theorem chartFibreObject_lift_cell (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂))
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf U₁ U₂, hW⟩).toSchPseudofunctor ⟶ X from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
          (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X)))
    {W W₀ : AlgSpace.{u}} (s : W ⟶ W₀) (w₁ : W₀ ⟶ U₁.V) (w₂ : W₀ ⟶ U₂.V)
    (e : HodgeAtoms.Stack.ofPresheafHom w₁.hom ≫ (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X) ≅
      HodgeAtoms.Stack.ofPresheafHom w₂.hom ≫ (U₂.v : (ofAlgSpace U₂.V).toSchPseudofunctor ⟶ X))
    (lift : W₀.obj ⟶ chartFibrePresheaf U₁ U₂)
    (hl₁ : lift ≫ chartFibreFst U₁ U₂ = w₁.hom) (hl₂ : lift ≫ chartFibreSnd U₁ U₂ = w₂.hom)
    (hiso : ∀ (T : Scheme.{u}ᵒᵖ) (x : W₀.obj.obj T), HEq (lift.app T x).iso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨T⟩)).app
        (ULift.up (Discrete.mk x)))) :
    ∃ (l : W ⟶ (chartFibreObject hW hv).V)
      (h₁ : l.hom ≫ (chartFibreProj₁ hW hv).φ.hom = s.hom ≫ w₁.hom)
      (h₂ : l.hom ≫ (chartFibreProj₂ hW hv).φ.hom = s.hom ≫ w₂.hom),
      (Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom l.hom) (chartFibreProj₁ hW hv).iso ≪≫
          (Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso
            (show (HodgeAtoms.Stack.ofPresheafHom l.hom ≫
                  HodgeAtoms.Stack.ofPresheafHom (chartFibreProj₁ hW hv).φ.hom) ≅
                (HodgeAtoms.Stack.ofPresheafHom s.hom ≫ HodgeAtoms.Stack.ofPresheafHom w₁.hom) from
              CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq h₁)
            (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X)).symm ≪≫
        (Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom l.hom) (chartFibreProj₂ hW hv).iso ≪≫
          (Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso
            (show (HodgeAtoms.Stack.ofPresheafHom l.hom ≫
                  HodgeAtoms.Stack.ofPresheafHom (chartFibreProj₂ hW hv).φ.hom) ≅
                (HodgeAtoms.Stack.ofPresheafHom s.hom ≫ HodgeAtoms.Stack.ofPresheafHom w₂.hom) from
              CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq h₂)
            (U₂.v : (ofAlgSpace U₂.V).toSchPseudofunctor ⟶ X)) =
      Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom s.hom) e ≪≫
        (Bicategory.associator _ _ _).symm := by
  let l : W ⟶ (chartFibreObject hW hv).V := ObjectProperty.homMk (s.hom ≫ lift)
  have h₁ : l.hom ≫ (chartFibreProj₁ hW hv).φ.hom = s.hom ≫ w₁.hom :=
    (Category.assoc s.hom lift (chartFibreFst U₁ U₂)).trans (congrArg (s.hom ≫ ·) hl₁)
  have h₂ : l.hom ≫ (chartFibreProj₂ hW hv).φ.hom = s.hom ≫ w₂.hom :=
    (Category.assoc s.hom lift (chartFibreSnd U₁ U₂)).trans (congrArg (s.hom ≫ ·) hl₂)
  refine ⟨l, h₁, h₂, ?_⟩
  -- Component of the whiskered comparison.
  have hM : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (pt : (ofAlgSpace W).toSchPseudofunctor.obj T),
      ((Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom s.hom) e ≪≫
        (Bicategory.associator _ _ _).symm).hom.as.app T).toNatTrans.app pt =
        (e.hom.as.app T).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom s.hom).app T).toFunctor.obj pt) := by
    intro T pt
    dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.associator_hom_app, Cat.whiskerLeft_app,
      Cat.associator_inv_app]
    simp only [eqToHom_refl]
    erw [Category.id_comp, Category.comp_id]
  apply Iso.ext
  rw [Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq]
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  ext y
  cases y with | up y =>
  cases y with | mk y =>
  have hcomp : ∀ {F G H : (ofAlgSpace W).toSchPseudofunctor ⟶ X} (η : F ⟶ G) (θ : G ⟶ H)
      (pt : (ofAlgSpace W).toSchPseudofunctor.obj T),
      ((η ≫ θ).as.app T).toNatTrans.app pt =
        (η.as.app T).toNatTrans.app pt ≫ (θ.as.app T).toNatTrans.app pt := by
    intros
    rfl
  refine (chartFibre_transport_app (U := chartFibreObject hW hv) s l T
    (chartFibreProj₂ hW hv) w₂ h₂ ⟨⟨y⟩⟩).trans (Eq.trans ?_ ((hcomp _ _ ⟨⟨y⟩⟩).trans
    (congrArg₂ (· ≫ ·) (chartFibre_transport_app (U := chartFibreObject hW hv) s l T
      (chartFibreProj₁ hW hv) w₁ h₁ ⟨⟨y⟩⟩) (hM T ⟨⟨y⟩⟩))).symm)
  let z := lift.app T.as (s.hom.app T.as y)
  refine (chartFibre_discrete_square (U₁ := U₁) (U₂ := U₂) T (a := z.fst.as) (a' := w₁.hom.app T.as (s.hom.app T.as y))
    (b := z.snd.as) (b' := w₂.hom.app T.as (s.hom.app T.as y))
    (congrArg (fun φ => φ.app T.as (s.hom.app T.as y)) hl₁)
    (congrArg (fun φ => φ.app T.as (s.hom.app T.as y)) hl₂)
    z.iso _ (hiso T.as (s.hom.app T.as y))
    (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq h₁).hom.as.app T).toNatTrans.app
      ⟨⟨y⟩⟩)
    (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq h₂).hom.as.app T).toNatTrans.app
      ⟨⟨y⟩⟩)).trans ?_
  have hj : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨T.as⟩)).app
      (ULift.up (Discrete.mk (s.hom.app T.as y)))).hom =
      (e.hom.as.app T).toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom s.hom).app T).toFunctor.obj ⟨⟨y⟩⟩) := by
    erw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  refine (congrArg (_ ≫ ·) hj).trans ?_
  have hid := (Category.id_comp ((U₁.v.app T).toFunctor.map
    (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq h₁).hom.as.app T).toNatTrans.app
      ⟨⟨y⟩⟩))).symm
  exact congrArg (· ≫ (e.hom.as.app T).toNatTrans.app
    (((HodgeAtoms.Stack.ofPresheafHom s.hom).app T).toFunctor.obj ⟨⟨y⟩⟩)) hid

end HodgeAtoms.Stack
