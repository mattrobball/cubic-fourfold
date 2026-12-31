module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.curve_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Values of the absolute target map

The target map of the universal stable map of degree `β` is known on the points of the tautological
curve. Its value at a point given by a stable map, a point of the universal curve and an
identification of their curves is the value of the stable map at the section defined by the point. -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "res₀[" G "]" => Pseudofunctor.comp
  (Functor.toPseudofunctor (Functor.op (Over.forget (Spec (CommRingCat.of ℂ))))) G
local notation "res₁[" f "]" => Pseudofunctor.whiskerLeft
  (Functor.toPseudofunctor (Functor.op (Over.forget (Spec (CommRingCat.of ℂ))))) f

/-- Let `F` be a map from the 2-fibre product of `p` and `q` to `Y` whose value at the point `u x`
attached to a point `x` of the tautological curve over `T` is the value of the universal map at `x`.
Then the value of `F` at a point made of a stable map `ξ`, a point `c` of the universal curve and an
identification `α` of their curves is the section `c`, carried to the curve of `ξ`, followed by
`ξ`. -/
theorem absoluteTarget_slice_value (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      degreeForgetfulMorphism Y n β)
    {M B C : SchPseudofunctor.{0}} (hB : IsGroupoidValued B) (p : M ⟶ B) (q : C ⟶ B)
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶ res₀[M])
    (iB : prestableCurveStack n (Spec (.of ℂ)) ⟶ res₀[B])
    (iC : (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶ res₀[C])
    (ip : iM ≫ res₁[p] ≅ p₀ ≫ iB)
    (iq : iC ≫ res₁[q] ≅
      (universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)) ≫ iB)
    (F : TauCeti.Stack.twoFiberProduct.{1, 0} p q ⟶ (schemeStack Y.scheme).toSchPseudofunctor)
    {T : Scheme.{0}} (k : T ⟶ Spec (.of ℂ))
    (u : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk k)⟩ →
      (TauCeti.Stack.twoFiberProduct.{1, 0} p q).obj ⟨op T⟩)
    (hu : ∀ x, (fib[F,⟨op T⟩].obj (u x)).down.as = universalTargetCodomainPoint Y
      (fib[universalTargetMorphism Y n β,⟨op (Over.mk k)⟩].obj x))
    (cell : ∀ x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk k)⟩,
      ∃ (m : fib[p₀,⟨op (Over.mk k)⟩].obj x.fst ≅
          fib[(universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)),⟨op (Over.mk k)⟩].obj
            x.snd)
        (a : (u x).fst ≅ fib[iM,⟨op (Over.mk k)⟩].obj x.fst)
        (c : (u x).snd ≅ fib[iC,⟨op (Over.mk k)⟩].obj x.snd),
        fib[markedCurveStackLiftToFamilies n (Spec (.of ℂ)),⟨op (Over.mk k)⟩].map
            (ULiftHom.up.map m.hom) =
          (mp.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app x.fst ≫ x.iso.hom ∧
        (u x).iso.hom ≫ fib[q,⟨op T⟩].map c.hom ≫
            (iq.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app x.snd =
          fib[p,⟨op T⟩].map a.hom ≫ (ip.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app x.fst ≫
            fib[iB,⟨op (Over.mk k)⟩].map m.hom)
    (ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (A : M.obj ⟨op T⟩) (a : A ≅ fib[iM,⟨op (Over.mk k)⟩].obj ξ)
    (c : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨op (Over.mk k)⟩)
    (α : fib[p₀,⟨op (Over.mk k)⟩].obj ξ ≅
      fib[(universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)),⟨op (Over.mk k)⟩].obj c)
    (j : fib[p,⟨op T⟩].obj A ≅ fib[q,⟨op T⟩].obj (fib[iC,⟨op (Over.mk k)⟩].obj c))
    (hj : j.hom ≫ (iq.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c =
      fib[p,⟨op T⟩].map a.hom ≫ (ip.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app ξ ≫
        fib[iB,⟨op (Over.mk k)⟩].map α.hom) :
    (fib[F,⟨op T⟩].obj ⟨A, fib[iC,⟨op (Over.mk k)⟩].obj c, j⟩).down.as =
      yoneda.preimage (c.val.section_.hom ≫ (MarkedCurveSections.familyHom α.inv).left.hom ≫
        ((mp.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom) ≫
        ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap k := by
  let t : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ := ⟨op (Over.mk k)⟩
  let L := fib[markedCurveStackLiftToFamilies n (Spec (.of ℂ)),t]
  -- The point of the tautological curve attached to `ξ`, `c` and `α`.
  let e₁ : (fib[liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n (Spec (.of ℂ)),t].obj ξ) ≅
      fib[degreeForgetfulMorphism Y n β,t].obj ξ :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp mp t)).app ξ
  let e₂ := L.mapIso (ULiftHom.up.mapIso α)
  let x : (tautologicalCurve Y n β).1.obj t := ⟨ξ, c, e₁.symm ≪≫ e₂⟩
  have hα : L.map (ULiftHom.up.map α.hom) = (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom := by
    have h1 : e₁.hom = (mp.hom.as.app t).toNatTrans.app ξ :=
      congrArg (fun r => r.toNatTrans.app ξ) (Pseudofunctor.StrongTrans.isoApp_hom mp t)
    exact (e₁.hom_inv_id_assoc e₂.hom).symm.trans (congrArg (· ≫ e₁.inv ≫ e₂.hom) h1)
  obtain ⟨m, a', c', hm, hc⟩ := cell x
  -- The identification of the curves is the given one.
  have hmα : m.hom = α.hom := familyHom_injective _ _
    (congrArg (fun φ => φ.hom.iso.hom.1.left.hom) (hm.trans hα.symm))
  have hiq : IsIso ((iq.hom.as.app t).toNatTrans.app c) := (hB T).all_isIso _
  have hw : fib[p,⟨op T⟩].map (a' ≪≫ a.symm).hom ≫ j.hom =
      (u x).iso.hom ≫ fib[q,⟨op T⟩].map c'.hom := by
    refine (cancel_mono ((iq.hom.as.app t).toNatTrans.app c)).mp ?_
    have h1 : fib[p,⟨op T⟩].map a.inv ≫ fib[p,⟨op T⟩].map a.hom = 𝟙 _ :=
      (fib[p,⟨op T⟩].map_comp _ _).symm.trans
        ((congrArg fib[p,⟨op T⟩].map a.inv_hom_id).trans (CategoryTheory.Functor.map_id _ _))
    have h2 : fib[p,⟨op T⟩].map (a' ≪≫ a.symm).hom =
        fib[p,⟨op T⟩].map a'.hom ≫ fib[p,⟨op T⟩].map a.inv := fib[p,⟨op T⟩].map_comp _ _
    rw [hmα] at hc
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hj).trans ?_)
    refine Eq.trans ?_ (hc.symm.trans (Category.assoc _ _ _).symm)
    rw [h2]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans (Category.id_comp _))
  let i : u x ≅ (⟨A, fib[iC,t].obj c, j⟩ : (TauCeti.Stack.twoFiberProduct.{1, 0} p q).obj ⟨op T⟩) :=
    CategoricalPullback.mkIso (a' ≪≫ a.symm) c' hw
  refine (Discrete.eq_of_hom (fib[F,⟨op T⟩].map i.inv)).trans ((hu x).trans ?_)
  refine (universalTarget_point_eq_smallCurveMap_of_hCell Y n β p₀ mp k x α hα).trans ?_
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda.map_preimage, smallCurveMap_def]
  apply yonedaEquiv.injective
  simp only [yonedaEquiv_apply, NatTrans.comp_app, ConcreteCategory.comp_apply, yoneda_map_app]
  exact Category.id_comp (X := T) (Y := Y.scheme) _

end HodgeAtoms.Stack
