module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback.api
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

/-! Isomorphisms of action points lift to the points carrying a scalar. -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans


namespace HodgeAtoms

universe vc uc w

section gen
universe w' v' u'

/-- An isomorphism of the second coordinates and an isomorphism of the first coordinates that
respect the gluing isomorphisms give an isomorphism of points of a 2-fibre product, with the
given second projection. -/
theorem exists_twoFiberProduct_point_iso {C : Type u'} [Category.{v'} C]
    {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w', w' + 1}} (α : F ⟶ H) (β : G ⟶ H)
    {d₂ d₁ : G.CoGrothendieck} (e : d₂ ⟶ d₁) (hu : IsIso e.base) (hf : IsIso e.fiber)
    (f₂ : (F.obj ⟨op d₂.base⟩ : Type _)) (f₁ : (F.obj ⟨op d₁.base⟩ : Type _))
    (i₂ : (α.app ⟨op d₂.base⟩).toFunctor.obj f₂ ≅ (β.app ⟨op d₂.base⟩).toFunctor.obj d₂.fiber)
    (i₁ : (α.app ⟨op d₁.base⟩).toFunctor.obj f₁ ≅ (β.app ⟨op d₁.base⟩).toFunctor.obj d₁.fiber)
    (p : f₂ ≅ (F.map e.base.op.toLoc).toFunctor.obj f₁)
    (hw : (α.app ⟨op d₂.base⟩).toFunctor.map p.hom ≫
        (α.naturality e.base.op.toLoc).hom.toNatTrans.app f₁ ≫
          (H.map e.base.op.toLoc).toFunctor.map i₁.hom ≫
            (β.naturality e.base.op.toLoc).inv.toNatTrans.app d₁.fiber =
      i₂.hom ≫ (β.app ⟨op d₂.base⟩).toFunctor.map e.fiber) :
    ∃ t : (⟨d₂.base, ⟨f₂, d₂.fiber, i₂⟩⟩ :
          (TauCeti.Stack.twoFiberProduct.{w' + 1, w', v', u'} α β).CoGrothendieck) ≅
        ⟨d₁.base, ⟨f₁, d₁.fiber, i₁⟩⟩,
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd.{w' + 1, w', v', u'} α β)).map t.hom = e := by
  let i : (⟨f₂, d₂.fiber, i₂⟩ : Limits.CategoricalPullback _ _) ≅
      ((TauCeti.Stack.twoFiberProduct.{w' + 1, w', v', u'} α β).map e.base.op.toLoc).toFunctor.obj
        ⟨f₁, d₁.fiber, i₁⟩ :=
    Limits.CategoricalPullback.mkIso p (@asIso _ _ _ _ e.fiber hf)
      ((congrArg (_ ≫ ·)
        (HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom α β e.base.op _)).trans hw)
  let f : (⟨d₂.base, ⟨f₂, d₂.fiber, i₂⟩⟩ :
        (TauCeti.Stack.twoFiberProduct.{w' + 1, w', v', u'} α β).CoGrothendieck) ⟶
      ⟨d₁.base, ⟨f₁, d₁.fiber, i₁⟩⟩ := ⟨e.base, i.hom⟩
  have h₁ : IsIso f.base := hu
  have h₂ : IsIso f.fiber := i.isIso_hom
  have h₃ : IsIso f := coGrothendieck_hom_isIso_of_components f
  refine ⟨asIso f, ?_⟩
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  case hfg₁ => rfl
  case hfg₂ => rfl

/-- An isomorphism of points of the glued coordinate lifts to points carrying a scalar, when
the scalar of the source is the pullback of the scalar of the target. -/
theorem exists_scalarPoint_iso {C : Type u'} [Category.{v'} C] {R : Cᵒᵖ ⥤ CommRingCat.{w'}}
    {X G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w', w' + 1}} (β : G ⟶ X)
    {b₂ b₁ : C}
    (y₂ : ((TauCeti.Stack.twoFiberProduct.{w' + 1, w', v', u'} (scalarProdSnd R X) β).obj
      ⟨op b₂⟩ : Type _))
    (y₁ : ((TauCeti.Stack.twoFiberProduct.{w' + 1, w', v', u'} (scalarProdSnd R X) β).obj
      ⟨op b₁⟩ : Type _))
    (e : (⟨b₂, y₂.snd⟩ : G.CoGrothendieck) ⟶ ⟨b₁, y₁.snd⟩) (hu : IsIso e.base)
    (hf : IsIso e.fiber) (r : R.obj (op b₁)) (h₁ : y₁.fst.1.as = r)
    (h₂ : y₂.fst.1.as = R.map e.base.op r) :
    ∃ t : (⟨b₂, y₂⟩ : (TauCeti.Stack.twoFiberProduct.{w' + 1, w', v', u'}
            (scalarProdSnd R X) β).CoGrothendieck) ≅ ⟨b₁, y₁⟩,
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd.{w' + 1, w', v', u'} (scalarProdSnd R X) β)).map
          t.hom = e := by
  have key : ∀ {D D' : Type (w' + 1)} [Category.{w'} D] [Category.{w'} D'] (F : D' ⥤ D)
      {y z : D'} (j : y ≅ z) {a b c : D} (k : a ⟶ b) (g : b ⟶ c) (N : c ≅ F.obj z),
      (k ≫ g ≫ N.hom ≫ F.map j.inv) ≫ 𝟙 _ ≫ F.map j.hom ≫ N.inv = k ≫ g := by
    intros; simp [← Functor.map_comp_assoc]
  let N := (Cat.Hom.toNatIso (β.naturality e.base.op.toLoc)).app y₁.snd
  have : IsIso ((β.app ⟨op b₂⟩).toFunctor.map e.fiber) :=
    Functor.map_isIso _ _
  let q : y₂.fst.2 ≅ (X.map e.base.op.toLoc).toFunctor.obj y₁.fst.2 :=
    y₂.iso ≪≫ asIso ((β.app ⟨op b₂⟩).toFunctor.map e.fiber) ≪≫ N ≪≫
      (X.map e.base.op.toLoc).toFunctor.mapIso y₁.iso.symm
  have hr : y₂.fst.1 = Discrete.mk (R.map e.base.op y₁.fst.1.as) :=
    Discrete.ext (h₂.trans (congrArg _ h₁.symm))
  refine exists_twoFiberProduct_point_iso (scalarProdSnd R X) β e hu hf
    y₂.fst y₁.fst y₂.iso y₁.iso (Iso.prod (eqToIso hr) q) ?_
  change (y₂.iso.hom ≫ (β.app ⟨op b₂⟩).toFunctor.map e.fiber ≫ N.hom ≫
      (X.map e.base.op.toLoc).toFunctor.map y₁.iso.inv) ≫ 𝟙 _ ≫
      (X.map e.base.op.toLoc).toFunctor.map y₁.iso.hom ≫ N.inv =
    y₂.iso.hom ≫ (β.app ⟨op b₂⟩).toFunctor.map e.fiber
  exact key (X.map e.base.op.toLoc).toFunctor y₁.iso y₂.iso.hom _ N

end gen

variable {C : Type uc} [Category.{vc} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}

set_option hygiene false in
set_option quotPrecheck false in
local notation "NativeDomain" => 
  TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
set_option quotPrecheck false in
local notation "triple(" d ", " r ")" => 
  (⟨(d).base, ⟨(Discrete.mk r, ((d).fiber.snd).base), (d).fiber, Iso.refl _⟩⟩ :
    (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X)
      (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
        (totalStackProj P) ≫ totalStackProj P)).CoGrothendieck)

set_option hygiene false in
set_option quotPrecheck false in
local notation "SNDSND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
    (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
      (totalStackProj P) ≫ totalStackProj P))

/-- An isomorphism of inner action points lifts to the points carrying an outer scalar,
compatibly with the inner point. -/
theorem exists_scalarTriple_iso_snd
    (d₁ d₂ : (NativeDomain).CoGrothendieck) (e : d₂ ≅ d₁)
    (r : R.obj (op d₁.base)) :
    ∃ t : triple(d₂, R.map e.hom.base.op r) ≅ triple(d₁, r), (SNDSND).map t.hom = e.hom := by
  have : IsIso e.hom.base :=
    inferInstanceAs (IsIso ((Pseudofunctor.CoGrothendieck.forget _).map e.hom))
  have hfib : IsIso e.hom.fiber :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso e.hom
  exact exists_scalarPoint_iso
    (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
      (totalStackProj P) ≫ totalStackProj P)
    ⟨(Discrete.mk (R.map e.hom.base.op r), d₂.fiber.snd.base), d₂.fiber, Iso.refl _⟩
    ⟨(Discrete.mk r, d₁.fiber.snd.base), d₁.fiber, Iso.refl _⟩
    e.hom inferInstance hfib r rfl rfl

end HodgeAtoms
