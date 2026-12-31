module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.lift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.ladder

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
  (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
  {Mabs Babs : SchPseudofunctor.{0}}
  (iM : P.fullsubcategory ⟶ (Over.forget S).op.toPseudofunctor.comp Mabs)
  (iB : prestableCurveStack n S ⟶ (Over.forget S).op.toPseudofunctor.comp Babs)
  (p : Mabs ⟶ Babs) (bCurve : Babs ⟶ markedCurveStack n)
  (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅ 𝟙 (prestableCurveStack n S))
  (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
  {T : Scheme.{0}} (t : (schemeStack T).toSchPseudofunctor ⟶ Babs)
  (x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩)

/-- Let `z` be an object over `a : W ⟶ T` of the 2-fibre product of `p` and `t`, and let `u` be a
marked map over `W` whose image is identified by `e` with the first component of `z`. The map
carried by `u`, read on the pullback along `a` of the total space of the family of `t`. -/
def liftCurveMap {W : Scheme.{0}} (a : W ⟶ T)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (k : W ⟶ S) (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst) :
    pullback (yoneda.map a) (MarkedCurveSections.familyOf
      (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀)).space.hom.hom ⟶ yoneda.obj Y :=
  testCurveMap P p₀ mp (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀)
    (s := ⟨op (Over.mk k)⟩) a u
    (fibreCurveComparison p bCurve t a x₀ z h ≫
      (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map e.inv) ≫
        liftCurveComparison p₀ iM iB p bCurve ib ip (s := ⟨op (Over.mk k)⟩) u)

theorem liftCurveMap_def {W : Scheme.{0}} (a : W ⟶ T)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (k : W ⟶ S) (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst) :
    liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a z h k u e =
      testCurveMap P p₀ mp (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀)
        (s := ⟨op (Over.mk k)⟩) a u
        (fibreCurveComparison p bCurve t a x₀ z h ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map e.inv) ≫
            liftCurveComparison p₀ iM iB p bCurve ib ip (s := ⟨op (Over.mk k)⟩) u) := by
  unfold liftCurveMap
  rfl

/-- The map of a lift lies over the base. -/
theorem liftCurveMap_comp_structure {W : Scheme.{0}} (a : W ⟶ T)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (k : W ⟶ S) (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst) :
    liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a z h k u e ≫ yoneda.map sY =
      pullback.fst (yoneda.map a) (MarkedCurveSections.familyOf
        (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀)).space.hom.hom ≫ yoneda.map k := by
  rw [liftCurveMap_def]
  exact testCurveMap_comp_structure P p₀ mp _ (s := ⟨op (Over.mk k)⟩) a u _

/-- The map of a lift does not depend on the lift over the same map to `S`. -/
theorem liftCurveMap_eq_of_lift {W : Scheme.{0}} (a : W ⟶ T)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (k : W ⟶ S) [(iM.app ⟨op (Over.mk k)⟩).toFunctor.Full]
    (u u' : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst)
    (e' : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u' ≅ z.fst) :
    liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a z h k u' e' =
      liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a z h k u e := by
  let α : u ⟶ u' := (iM.app ⟨op (Over.mk k)⟩).toFunctor.preimage (e.hom ≫ e'.inv)
  have hα : (iM.app ⟨op (Over.mk k)⟩).toFunctor.map α = e.hom ≫ e'.inv :=
    Functor.map_preimage _ _
  have h1 : e'.inv = e.inv ≫ (iM.app ⟨op (Over.mk k)⟩).toFunctor.map α := by
    rw [hα, e.inv_hom_id_assoc]
  have h2 := liftCurveComparison_naturality p₀ iM iB p bCurve ib ip (s := ⟨op (Over.mk k)⟩) α
  have h3 : (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map e'.inv) ≫
      liftCurveComparison p₀ iM iB p bCurve ib ip (s := ⟨op (Over.mk k)⟩) u' =
      ((bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map e.inv) ≫
        liftCurveComparison p₀ iM iB p bCurve ib ip (s := ⟨op (Over.mk k)⟩) u) ≫
        (p₀.app ⟨op (Over.mk k)⟩).toFunctor.map α := by
    have h4 : (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map e'.inv) =
        (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map e.inv) ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map
            ((iM.app ⟨op (Over.mk k)⟩).toFunctor.map α)) :=
      (congrArg (fun m => (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map m))
        h1).trans ((congrArg (bCurve.app ⟨op W⟩).toFunctor.map
          ((p.app ⟨op W⟩).toFunctor.map_comp _ _)).trans
            ((bCurve.app ⟨op W⟩).toFunctor.map_comp _ _))
    exact (congrArg (· ≫ _) h4).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm))
  rw [liftCurveMap_def, liftCurveMap_def]
  refine Eq.trans ?_ (testCurveMap_comp_map P p₀ mp _ (s := ⟨op (Over.mk k)⟩) a α _)
  exact congrArg (testCurveMap P p₀ mp _ (s := ⟨op (Over.mk k)⟩) a u')
    ((congrArg (_ ≫ ·) h3).trans (Category.assoc _ _ _).symm)

/-- The map of a lift is compatible with restriction along `ψ : W' ⟶ W`, for all lifts. -/
theorem liftCurveMap_restrict {W W' : Scheme.{0}} (ψ : W' ⟶ W) (a : W ⟶ T) (a' : W' ⟶ T)
    (ha : ψ ≫ a = a')
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (z' : CategoricalPullback (p.app ⟨op W'⟩).toFunctor (t.app ⟨op W'⟩).toFunctor)
    (h' : ((schemeStack T).toSchPseudofunctor.map a'.op.toLoc).toFunctor.obj x₀ = z'.snd)
    (l : z' ≅ (TauCeti.Stack.twoFiberProduct.map p t ψ.op).obj z)
    (k : W ⟶ S) (k' : W' ⟶ S) (hk : ψ ≫ k = k')
    (hfull : (iM.app ⟨op (Over.mk k')⟩).toFunctor.Full)
    (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst)
    (u' : P.fullsubcategory.obj ⟨op (Over.mk k')⟩)
    (e' : (iM.app ⟨op (Over.mk k')⟩).toFunctor.obj u' ≅ z'.fst)
    (D : pullback (yoneda.map a') (MarkedCurveSections.familyOf
        (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀)).space.hom.hom ⟶
      pullback (yoneda.map a) (MarkedCurveSections.familyOf
        (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀)).space.hom.hom)
    (hD₁ : D ≫ pullback.fst _ _ = pullback.fst _ _ ≫ yoneda.map ψ)
    (hD₂ : D ≫ pullback.snd _ _ = pullback.snd _ _) :
    liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a' z' h' k' u' e' =
      D ≫ liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a z h k u e := by
  subst hk
  let f : (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶ ⟨op (Over.mk (ψ ≫ k))⟩ :=
    (Over.homMk ψ rfl : Over.mk (ψ ≫ k) ⟶ Over.mk k).op.toLoc
  let iMn := (Cat.Hom.toNatIso (iM.naturality f)).app u
  let μ : z'.fst ≅ (Mabs.map ψ.op.toLoc).toFunctor.obj z.fst :=
    (CategoricalPullback.π₁ _ _).mapIso l
  let e₁ : (iM.app ⟨op (Over.mk (ψ ≫ k))⟩).toFunctor.obj
      ((P.fullsubcategory.map f).toFunctor.obj u) ≅ z'.fst :=
    iMn ≪≫ (Mabs.map ψ.op.toLoc).toFunctor.mapIso e ≪≫ μ.symm
  have he₁ : e₁.hom ≫ μ.hom = iMn.hom ≫ (Mabs.map ψ.op.toLoc).toFunctor.map e.hom :=
    (Category.assoc _ _ _).trans (congrArg (iMn.hom ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) μ.inv_hom_id).trans (Category.comp_id _))))
  have he : a.op.toLoc ≫ ψ.op.toLoc = a'.op.toLoc := congrArg (fun m => m.op.toLoc) ha
  rw [liftCurveMap_eq_of_lift P p₀ mp iM iB p bCurve ib ip t x₀ a' z' h' (ψ ≫ k)
    ((P.fullsubcategory.map f).toFunctor.obj u) u' e₁ e', liftCurveMap_def, liftCurveMap_def]
  refine testCurveMap_restrict P p₀ mp _ f a a' ha he u _ _ ?_ D hD₁ hD₂
  exact liftFibreComparison_restrict p₀ iM iB p bCurve ib ip t f a a' he x₀ z h z' h' l u e e₁ he₁

end HodgeAtoms.Stack
