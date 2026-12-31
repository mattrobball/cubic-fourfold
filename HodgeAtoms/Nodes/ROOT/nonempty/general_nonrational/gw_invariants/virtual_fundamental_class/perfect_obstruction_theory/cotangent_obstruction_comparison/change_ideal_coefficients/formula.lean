module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.square

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory MonoidalClosed Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor

/-- When the map of conormal modules acts by the native pullback on each
chart, the coefficient square induces postcomposition by that pullback
on the value of an internal Hom section. -/
theorem chartCoefficientMap_of_section_formula
    {T : Scheme.{u}} (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    {N N' : T.Modules} (v : N ⟶ N') (h : N.IsQuasicoherent) (h' : N'.IsQuasicoherent) :
    let R : Sheaf (Et X) CommRingCat.{u+1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u+1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let K : SheafOfModules.{u+1} (ringCatSheaf R) := quasiCoherentPullback X T π N h
    let K' : SheafOfModules.{u+1} (ringCatSheaf R) := quasiCoherentPullback X T π N' h'
    let Charts := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
    ∀ {A B J J' L L' : SheafOfModules.{u+1} (ringCatSheaf R)}
      (e : A ≅ B) (j : J ≅ K) (j' : J' ≅ K') (a : J ⟶ J')
      (f : A ⊗ L ⟶ J) (f' : A ⊗ L' ⟶ J') (u : L ⟶ L')
      (c : L ⟶ (ihom B).obj K) (c' : L' ⟶ (ihom B).obj K'),
      (e.hom ⊗ₘ c) ≫ (ihom.ev B).app K = f ≫ j.hom →
      (e.hom ⊗ₘ c') ≫ (ihom.ev B).app K' = f' ≫ j'.hom →
      (𝟙 A ⊗ₘ u) ≫ f' = f ≫ a →
      (∀ (V : Charts) (s : J.val.obj (op V)),
        (j'.hom.val.app (op V) (a.val.app (op V) s)).down =
          ((Scheme.Modules.pullback (schemeChartToBase V (algebraicSpaceStackMap π))).map v).app
            ⊤ (j.hom.val.app (op V) s).down) →
      ∃ φ : (ihom B).obj K ⟶ (ihom B).obj K',
        u ≫ c' = c ≫ φ ∧
        ∀ (V : Charts) (D : ((ihom B).obj K).val.obj (op V)) (x : B.val.obj (op V)),
          let eval := (SheafOfModules.ihomObjEquiv (R := R) B K V D).val.app (op (Over.mk (𝟙 V)))
          let eval' := (SheafOfModules.ihomObjEquiv (R := R) B K' V (φ.val.app (op V) D)).val.app
            (op (Over.mk (𝟙 V)))
          eval' x = ULift.up (((Scheme.Modules.pullback
            (schemeChartToBase V (algebraicSpaceStackMap π))).map v).app ⊤ (eval x).down) := by
  intro R K K' Charts A B J J' L L' e j j' a f f' u c c' hc hc' hu hw
  let w := j.inv ≫ a ≫ j'.hom
  have hj : a ≫ j'.hom = j.hom ≫ w := (j.hom_inv_id_assoc _).symm
  refine ⟨(ihom B).map w, coefficientSquare_of_evaluation e j.hom j'.hom a w f f' u
    c c' hc hc' hu hj, ?_⟩
  intro V D x eval eval'
  let t := eval x
  have ht : j.hom.val.app (op V) (j.inv.val.app (op V) t) = t :=
    congrArg (fun k => k.val.app (op V) t) j.inv_hom_id
  have hval := hw V (j.inv.val.app (op V) t)
  rw [ht] at hval
  have he := congrArg (fun k => k.val.app (op (Over.mk (𝟙 V))) x)
    (SheafOfModules.ihomObjEquiv_ihom_map_app (R := R) B K w V D)
  exact he.trans (congrArg ULift.up hval)

end HodgeAtoms.Stack
