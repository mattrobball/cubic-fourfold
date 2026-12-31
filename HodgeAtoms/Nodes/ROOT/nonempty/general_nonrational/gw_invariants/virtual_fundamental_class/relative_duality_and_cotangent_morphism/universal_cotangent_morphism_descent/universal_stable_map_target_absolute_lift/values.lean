module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_target_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.slice_value
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid

/-! # Values of the absolute target map at all points

The target map of the universal stable map of degree `β` is known on the points of the tautological
curve. We compute it at all points of the 2-fibre product of the stable maps and the universal
curve, in the stack of marked curves over all schemes. -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "res₀[" G "]" => Pseudofunctor.comp
  (Functor.toPseudofunctor (Functor.op (Over.forget (Spec (CommRingCat.of ℂ))))) G
local notation "res₁[" f "]" => Pseudofunctor.whiskerLeft
  (Functor.toPseudofunctor (Functor.op (Over.forget (Spec (CommRingCat.of ℂ))))) f

/-- A function of an object and an isomorphism to its image takes the same value after a change of
the object along an equality. -/
private theorem apply_eq_of_eq {X Z V : Type*} [Category* X] [Category* Z] (q : X ⥤ Z) {a : Z}
    (v : ∀ c : X, (a ≅ q.obj c) → V) {c c' : X} (h : c = c') (i : a ≅ q.obj c) :
    v c i = v c' (i ≪≫ q.mapIso (eqToIso h)) := by
  subst h
  refine congrArg (v c) (Iso.ext ?_)
  exact ((congrArg (i.hom ≫ ·) (CategoryTheory.Functor.map_id q c)).trans
    (Category.comp_id _)).symm

/-- The comparison of two descriptions of an isomorphism between images of objects of a slice. -/
private theorem slice_iso_comp {B M X Z : Type*} [Category* B] [Category* M]
    [Category* X] [Category* Z] (I : B ⥤ Z) (J : B ⥤ Z) (hIJ : J = I)
    (p : M ⥤ Z) (q : X ⥤ Z) {A m m' : M} {x x' : X} {b₁ b₂ : B} (hm : m' = m) (hx : x' = x)
    (a : A ⟶ m) (ip : p.obj m' ⟶ J.obj b₁) (iq : q.obj x' ⟶ J.obj b₂) (α : b₁ ⟶ b₂)
    (εp : p.obj m ≅ I.obj b₁) (εq : q.obj x ≅ I.obj b₂)
    (hεp : εp.hom = p.map (eqToHom hm.symm) ≫ ip ≫ eqToHom (congrArg (·.obj b₁) hIJ))
    (hεq : εq.hom = q.map (eqToHom hx.symm) ≫ iq ≫ eqToHom (congrArg (·.obj b₂) hIJ)) :
    ((p.map a ≫ εp.hom ≫ I.map α ≫ εq.inv) ≫ q.map (eqToHom hx.symm)) ≫ iq =
      p.map (a ≫ eqToHom hm.symm) ≫ ip ≫ J.map α := by
  subst hIJ hm hx
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    at hεp hεq ⊢
  rw [← hεp, ← hεq]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option cleanup.letToHave false in
/-- Let `p`, `q` be maps to the extension of `G` to all schemes which restrict to `p₀` and `q₀` over
`S`. An isomorphism between values of `p` and `q`, given by `α` and by the values of `p` and `q` on
the slice, agrees with the comparisons `ip` and `iq` of the restrictions. -/
private theorem slice_value_comp {S : Scheme.{0}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {M C : SchPseudofunctor.{0}}
    (p : M ⟶ sliceExtension G) (q : C ⟶ sliceExtension G)
    (iM : F ⟶ Pseudofunctor.comp (Functor.toPseudofunctor (Functor.op (Over.forget S))) M)
    {iB : G ⟶ Pseudofunctor.comp (Functor.toPseudofunctor (Functor.op (Over.forget S)))
      (sliceExtension G)} (hiB : IsSliceInclusion.{1, 0, 0, 1} G iB)
    (iC : H ⟶ Pseudofunctor.comp (Functor.toPseudofunctor (Functor.op (Over.forget S))) C)
    (p₀ : F ⟶ G) (q₀ : H ⟶ G)
    (ip : iM ≫ Pseudofunctor.whiskerLeft
      (Functor.toPseudofunctor (Functor.op (Over.forget S))) p ≅ p₀ ≫ iB)
    (iq : iC ≫ Pseudofunctor.whiskerLeft
      (Functor.toPseudofunctor (Functor.op (Over.forget S))) q ≅ q₀ ≫ iB)
    {T : Scheme.{0}} (k : T ⟶ S) (ξ : F.obj ⟨op (Over.mk k)⟩) (c : H.obj ⟨op (Over.mk k)⟩)
    {A m : M.obj ⟨op T⟩} {x : C.obj ⟨op T⟩} (hm : fib[iM,⟨op (Over.mk k)⟩].obj ξ = m)
    (hx : fib[iC,⟨op (Over.mk k)⟩].obj c = x) (a : A ≅ m)
    (α : fib[p₀,⟨op (Over.mk k)⟩].obj ξ ≅ fib[q₀,⟨op (Over.mk k)⟩].obj c)
    (hB : ∀ b, fib[iB,⟨op (Over.mk k)⟩].obj b = (inclFibre T k).obj b)
    (εp : fib[p,⟨op T⟩].obj m ≅ (inclFibre T k).obj (fib[p₀,⟨op (Over.mk k)⟩].obj ξ))
    (εq : fib[q,⟨op T⟩].obj x ≅ (inclFibre T k).obj (fib[q₀,⟨op (Over.mk k)⟩].obj c))
    (hεp : εp.hom = fib[p,⟨op T⟩].map (eqToHom hm.symm) ≫
      (ip.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app ξ ≫ eqToHom (hB _))
    (hεq : εq.hom = fib[q,⟨op T⟩].map (eqToHom hx.symm) ≫
      (iq.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c ≫ eqToHom (hB _)) :
    ((fib[p,⟨op T⟩].mapIso a ≪≫ εp ≪≫ (inclFibre T k).mapIso α ≪≫ εq.symm) ≪≫
        fib[q,⟨op T⟩].mapIso (eqToIso hx.symm)).hom ≫
          (iq.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c =
      fib[p,⟨op T⟩].map (a ≪≫ eqToIso hm.symm).hom ≫
        (ip.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app ξ ≫
          fib[iB,⟨op (Over.mk k)⟩].map α.hom :=
  slice_iso_comp (inclFibre T k) fib[iB,⟨op (Over.mk k)⟩] (hiB.choose (Over.mk k))
    fib[p,⟨op T⟩] fib[q,⟨op T⟩] hm hx a.hom ((ip.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app ξ)
    ((iq.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c) α.hom εp εq hεp hεq

set_option cleanup.letToHave false in
/-- Let `F` be a map from the 2-fibre product of the stable maps of degree `β` and the universal
curve to `Y`, whose values at the points attached to the tautological curve are those of the
universal map. There are a map `c₁` of universal curves, a comparison `e` and an identification `τ`
of the curves of the stable maps, such that the value of `F` at every point is the section defined
by the point, carried to the curve of the stable map by `e` and `τ`, followed by the stable map. -/
theorem exists_absoluteTarget_values (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶ prestableCurveStack n (Spec (.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      degreeForgetfulMorphism Y n β)
    (hBG : ∀ V : (Over S₀)ᵒᵖ, IsGroupoid ((prestableCurveStack n S₀).obj ⟨V⟩))
    {iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      res₀[sliceExtension (degreeStableMapProperty Y n β).fullsubcategory]}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} (degreeStableMapProperty Y n β).fullsubcategory iM)
    {iB : prestableCurveStack n (Spec (.of ℂ)) ⟶
      res₀[sliceExtension (prestableCurveStack n (Spec (.of ℂ)))]}
    (hiB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n (Spec (.of ℂ))) iB)
    {iC : (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶
      res₀[sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))]}
    (hiC : IsSliceInclusion.{1, 0, 0, 1} ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) iC)
    (p : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (b : sliceExtension (prestableCurveStack n (Spec (.of ℂ))) ⟶ markedCurveStack n)
    (ib : iB ≫ res₁[b] ≅ 𝟙 (prestableCurveStack n (Spec (.of ℂ))))
    (ip : iM ≫ res₁[p] ≅ p₀ ≫ iB)
    (iq : iC ≫ res₁[q] ≅ (universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)) ≫ iB)
    (F : TauCeti.Stack.twoFiberProduct.{1, 0} p q ⟶ (schemeStack Y.scheme).toSchPseudofunctor)
    (u : ∀ {T : Scheme.{0}} (k : T ⟶ Spec (.of ℂ)), (tautologicalCurve Y n β).1.obj ⟨op (Over.mk k)⟩ →
      (TauCeti.Stack.twoFiberProduct.{1, 0} p q).obj ⟨op T⟩)
    (hu : ∀ {T : Scheme.{0}} (k : T ⟶ Spec (.of ℂ)) x,
      (fib[F,⟨op T⟩].obj (u k x)).down.as = universalTargetCodomainPoint Y
        (fib[universalTargetMorphism Y n β,⟨op (Over.mk k)⟩].obj x))
    (cell : ∀ {T : Scheme.{0}} (k : T ⟶ Spec (.of ℂ))
      (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk k)⟩),
      ∃ (m : fib[p₀,⟨op (Over.mk k)⟩].obj x.fst ≅
          fib[(universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)),⟨op (Over.mk k)⟩].obj
            x.snd)
        (a : (u k x).fst ≅ fib[iM,⟨op (Over.mk k)⟩].obj x.fst)
        (c : (u k x).snd ≅ fib[iC,⟨op (Over.mk k)⟩].obj x.snd),
        fib[markedCurveStackLiftToFamilies n (Spec (.of ℂ)),⟨op (Over.mk k)⟩].map
            (ULiftHom.up.map m.hom) =
          (mp.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app x.fst ≫ x.iso.hom ∧
        (u k x).iso.hom ≫ fib[q,⟨op T⟩].map c.hom ≫
            (iq.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app x.snd =
          fib[p,⟨op T⟩].map a.hom ≫ (ip.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app x.fst ≫
            fib[iB,⟨op (Over.mk k)⟩].map m.hom) :
    ∃ (c₁ : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
        (universalPrestableCurve.{0} n).data.curve)
      (e : q ≫ b ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
      (τ : ∀ x : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck,
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[p ≫ b,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
          yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod'
        fib[sliceToBase (prestableCurveStack n (Spec (.of ℂ))),T]).IsEquivalence) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₁,T].prod' fib[sliceToBase
        ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))),T]).IsEquivalence) ∧
      (∀ (x y : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck) (f : x ⟶ y),
        markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map (p ≫ b)).map f) ≫ (τ y).hom =
          (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap (degreeStableMapProperty Y n β)
            ((sliceExtensionTotalComparison (degreeStableMapProperty Y n β).fullsubcategory).map f))) ∧
      (∀ x : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck,
        (τ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
          (MarkedCurveSections.familyOf (T := x.base)
            (fib[p ≫ b,⟨op x.base⟩].obj x.fiber)).space.hom.hom) ∧
      (∀ (x : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck) (i : Fin n),
        yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
            (fib[p ≫ b,⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ x).hom =
          yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) ∧
      ∀ (T : Scheme.{0}) (A : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op T⟩)
        (c : (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))).obj ⟨op T⟩)
        (j : fib[p,⟨op T⟩].obj A ≅ fib[q,⟨op T⟩].obj c),
        (fib[F,⟨op T⟩].obj ⟨A, c, j⟩).down.as =
          yoneda.preimage ((fib[c₁,⟨op T⟩].obj c).val.section_.hom ≫
            (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
              fib[b,⟨op T⟩].map j.inv)).left.hom ≫ (τ ⟨T, A⟩).hom) ≫
            A.1.fiber.obj.of.obj.map ≫ pullback.fst Y.structureMap A.1.base.hom := by
  obtain ⟨hM₀, hB₀, hC₀, εp, εq, c₁, e, τ, hεp, hεq, hb, hc, h1, h2, h3, hv⟩ :=
    exists_family_target_values (degreeStableMapProperty Y n β) p₀ mp hBG hiM hiB hiC p q ip iq b ib
  refine ⟨c₁, e, τ, hb, hc, h1, h2, h3, fun T A c j => ?_⟩
  refine hv T A (fun c j => (fib[F,⟨op T⟩].obj ⟨A, c, j⟩).down.as) (fun k ξ a c α => ?_) c j
  -- Move the point of the universal curve to the image of the slice inclusion.
  refine (apply_eq_of_eq fib[q,⟨op T⟩] (fun c j => (fib[F,⟨op T⟩].obj ⟨A, c, j⟩).down.as)
    (hC₀ T k c).symm _).trans ?_
  refine absoluteTarget_slice_value Y n β p₀ mp (sliceExtension_isGroupoid hBG) p q iM iB iC ip iq
    F k (u k) (hu k) (cell k) ξ A (a ≪≫ eqToIso (hM₀ T k ξ).symm) c α _ ?_
  exact slice_value_comp p q iM hiB iC p₀
    ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ip iq k ξ c (hM₀ T k ξ)
    (hC₀ T k c) a α (hB₀ T k) (εp T k ξ) (εq T k c) (hεp T k ξ) (hεq T k c)

end HodgeAtoms.Stack
