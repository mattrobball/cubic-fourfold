module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.sliceExtensionUnitSection
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r













attribute [local irreducible] TauCeti.Stack.twoFiberProduct.map TauCeti.Stack.twoFiberProduct.mapIdIso TauCeti.Stack.twoFiberProduct.mapCompIso in
/-- Composing the unit section with `sliceExtensionActionMorphism` is the identity morphism on
`StackOver.ofSlice F`. -/
theorem sliceExtensionActionMorphism_one_act {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F) :
    Pseudofunctor.StrongTrans.vcomp
        (sliceExtensionUnitSection T (StackOver.ofSlice F hG hS))
        (sliceExtensionActionMorphism hG hS act) =
      Pseudofunctor.StrongTrans.id (StackOver.ofSlice F hG hS).X.toSchPseudofunctor := by
  let unitApp := sliceExtensionUnitApp T (StackOver.ofSlice F hG hS)
  have hg1 : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (a : (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj V),
      sliceExtensionActionGroupPoint hG hS V.as.unop
        ((unitApp V).obj a) = 1 := by
    intro V a
    change sliceExtensionActionGroupPoint hG hS V.as.unop
        (stackActionPair T (StackOver.ofSlice F hG hS) V a 1) = 1
    have hpair := sliceExtensionActionGroupPoint_pair T hG hS V a
      (1 : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g a))))
    exact hpair.trans (by exact map_one _)
  apply cat_strongTrans_ext
  · intro V
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun a => act.fiberObj_one a _ (hg1 V a))
      (fun a b φ => ?_)
    have hmap : HEq ((sliceExtensionActionApp hG hS act V).map
        ((unitApp V).map φ)) φ := by
      have hval : HEq (((sliceExtensionActionApp hG hS act V).map
          ((unitApp V).map φ)).1) φ.1 :=
        act.totalMap_one φ.1 _ _ (hg1 V a) (hg1 V b)
          (sliceExtensionActionGroupPoint_comp hG hS V.as.unop
            ((unitApp V).map φ))
      have hsub : ∀ {x y x' y' : (totalProj F).Fiber V.as.unop}
          (hx : x = x') (hy : y = y') (α : x ⟶ y) (β : x' ⟶ y'),
          HEq α.1 β.1 → HEq α β := by
        intro x y x' y' hx hy α β h
        subst hx; subst hy
        exact heq_of_eq (SliceExtension.hom_ext (eq_of_heq h))
      exact hsub (act.fiberObj_one a _ (hg1 V a)) (act.fiberObj_one b _ (hg1 V b)) _ _ hval
    have hEqToHom : ∀ {x y x' y' : (totalProj F).Fiber V.as.unop}
        (hx : x = x') (hy : y = y') (α : x ⟶ y) (β : x' ⟶ y'),
        HEq α β → α = eqToHom hx ≫ β ≫ eqToHom hy.symm := by
      intro _ _ _ _ hx hy α β h
      subst hx; subst hy; cases h; simp
    exact hEqToHom (act.fiberObj_one a _ (hg1 V a)) (act.fiberObj_one b _ (hg1 V b))
      ((sliceExtensionActionApp hG hS act V).map ((unitApp V).map φ)) φ hmap
  · intro V V' u a
    have ha' : (sliceExtensionActionApp hG hS act V').obj
        ((unitApp V').obj ((SliceExtension.pull u.as.unop).obj a)) =
        (SliceExtension.pull u.as.unop).obj a :=
      act.fiberObj_one _ _ (hg1 V' _)
    have ha : (sliceExtensionActionApp hG hS act V).obj ((unitApp V).obj a) =
        a :=
      act.fiberObj_one _ _ (hg1 V a)
    have heq_snd :
        (((groupSchemeActionProduct T.X
          (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map u).toFunctor.obj
            ((unitApp V).obj a)).snd =
          (SliceExtension.pull u.as.unop).obj a :=
      twoFibreProduct_map_obj_snd (schemeOverStack T.X).toBase
        (StackOver.ofSlice F hG hS).toBase u.as ((unitApp V).obj a)
    have hpull_one : sliceExtensionActionGroupPoint hG hS V'.as.unop
        (((groupSchemeActionProduct T.X
          (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map u).toFunctor.obj
            ((unitApp V).obj a)) = 1 := by
      have hp := sliceExtensionActionGroupPoint_pull_heq hG hS u
        ((unitApp V).obj a)
      have hp1 : (yonedaGrp.obj T).map
          (Over.homMk (u.as.unop ≫ eqToHom a.2.symm) (by
            rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
            change U = V.as.unop at hleft; subst U
            change (u.as.unop ≫ eqToHom (rfl : V.as.unop = V.as.unop)) ≫ fU = u.as.unop ≫ fU
            rw [eqToHom_refl, Category.comp_id]) :
          ((SliceExtension.pull u.as.unop).obj a).1.base ⟶ a.1.base).op
          (sliceExtensionActionGroupPoint hG hS V.as.unop
            ((unitApp V).obj a)) = 1 := by
        rw [hg1 V a]
        exact map_one _
      have h1_congr : ∀ {x y : (totalProj F).Fiber V'.as.unop}, x = y →
          HEq (1 : (yonedaGrp.obj T).obj (op x.1.base))
            (1 : (yonedaGrp.obj T).obj (op y.1.base)) := fun h => by subst h; rfl
      exact eq_of_heq (hp.symm.trans ((heq_of_eq hp1).trans (h1_congr heq_snd.symm)))
    have htgt : (sliceExtensionActionApp hG hS act V').obj
        (((groupSchemeActionProduct T.X
          (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.map u).toFunctor.obj
            ((unitApp V).obj a)) =
        (SliceExtension.pull u.as.unop).obj a :=
      (act.fiberObj_one _ _ hpull_one).trans heq_snd
    have h1 : (sliceExtensionActionApp hG hS act V').map
        ((sliceExtensionUnitNatIso T (StackOver.ofSlice F hG hS) u).hom.app a) =
        eqToHom (ha'.trans htgt.symm) := by
      apply SliceExtension.hom_ext
      have hval_heq : HEq (((sliceExtensionActionApp hG hS act V').map
          ((sliceExtensionUnitNatIso T (StackOver.ofSlice F hG hS) u).hom.app a)).1)
          (((sliceExtensionUnitNatIso T (StackOver.ofSlice F hG hS) u).hom.app a).snd.1) :=
        act.totalMap_one ((sliceExtensionUnitNatIso T (StackOver.ofSlice F hG hS) u).hom.app a).snd.1 _ _
          (hg1 V' _) hpull_one
          (sliceExtensionActionGroupPoint_comp hG hS V'.as.unop
            ((sliceExtensionUnitNatIso T (StackOver.ofSlice F hG hS) u).hom.app a))
      have hnat_snd : HEq (((sliceExtensionUnitNatIso T (StackOver.ofSlice F hG hS) u).hom.app a).snd.1)
          (𝟙 ((SliceExtension.pull u.as.unop).obj a).1) := by
        have hstep : ∀ {z : (totalProj F).Fiber V'.as.unop} (hz : z = (SliceExtension.pull u.as.unop).obj a)
            (k : (SliceExtension.pull u.as.unop).obj a ⟶ z),
            HEq k (𝟙 ((SliceExtension.pull u.as.unop).obj a)) →
            HEq k.1 (𝟙 ((SliceExtension.pull u.as.unop).obj a).1) := by
          intro z hz k hk; subst hz; cases eq_of_heq hk; exact HEq.rfl
        exact hstep heq_snd ((sliceExtensionUnitNatIso T (StackOver.ofSlice F hG hS) u).hom.app a).snd
          (sliceExtensionUnitNatIso_snd_heq T hG hS u a)
      have heq_id : ∀ {x y z : (totalProj F).Fiber V'.as.unop}
          (hx : x = z) (hy : y = z) (α : x ⟶ y),
          HEq α.1 (𝟙 z.1) → α.1 = (eqToHom (hx.trans hy.symm)).1 := by
        intro x y z hx hy α h
        subst hx; subst hy
        rw [SliceExtension.eqToHom_val, eqToHom_refl]
        exact eq_of_heq h
      exact heq_id ha' htgt _ (hval_heq.trans hnat_snd)
    have heq_chain : ∀ {w₁ w₂ w₃ w : (totalProj F).Fiber V'.as.unop}
        (e₁ : w₁ = w₂) (e₂ : w₂ = w₃) (hw₁ : w₁ = w) (hw₃ : w₃ = w),
        HEq (eqToHom e₁ ≫ eqToHom e₂) (𝟙 w) := by
      intro _ _ _ _ e₁ e₂ hw₁ hw₃
      subst hw₁; subst hw₃; subst e₁; simp
    let α : Pseudofunctor.StrongTrans
        (StackOver.ofSlice F hG hS).X.toSchPseudofunctor
        (groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor :=
      sliceExtensionUnitSection T (StackOver.ofSlice F hG hS)
    let β : Pseudofunctor.StrongTrans
        (groupSchemeActionProduct T.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor
        (StackOver.ofSlice F hG hS).X.toSchPseudofunctor :=
      sliceExtensionActionMorphism hG hS act
    have hL := CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app α β u a
    change ((Pseudofunctor.StrongTrans.vcomp α β).naturality u).hom.toNatTrans.app a = _ at hL
    have hR := cat_strongTrans_id_nat_app u a
    rw [hL, hR]
    change HEq ((sliceExtensionActionApp hG hS act V').map
        ((sliceExtensionUnitNatIso T (StackOver.ofSlice F hG hS) u).hom.app a) ≫
        (sliceExtensionActionNatIso hG hS act u).hom.app
          ((unitApp V).obj a)) _
    rw [h1]
    exact heq_chain (ha'.trans htgt.symm)
      (htgt.trans (congrArg (SliceExtension.pull u.as.unop).obj ha).symm)
      ha' (congrArg (SliceExtension.pull u.as.unop).obj ha)




end HodgeAtoms
