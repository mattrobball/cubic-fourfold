module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.chart_line
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.family_arrows
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.chain

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.MarkedCurveSections HodgeAtoms.Nodes.Concepts
open Scheme.Modules

namespace HodgeAtoms.Stack

universe u

variable {n : ℕ} {i : Fin n}

/-- Comparisons of the descended lines on marked-curve test families are
compatible with identity and composition of test arrows, by checking on charts. -/
@[blueprint "HodgeAtoms.Stack.markedCotangentStackTransitions"]
theorem markedCotangentStackTransitions
    (L : ∀ x : (markedCurveStack.{u} n).CoGrothendieck,
      MarkedCotangentChartLine (familyOf x.fiber) i) :
    let c := fun {x y : (markedCurveStack.{u} n).CoGrothendieck} (t : x ⟶ y) =>
      (familyHom t.fiber).left.hom ≫
        Limits.pullback.fst (familyOf y.fiber).space.hom.hom (yoneda.map t.base)
    ∃ τ : ∀ {x y : (markedCurveStack.{u} n).CoGrothendieck} (t : x ⟶ y),
        (Scheme.Modules.pullback t.base).obj (L y).M.obj ≅ (L x).M.obj,
      (∀ {x y : (markedCurveStack.{u} n).CoGrothendieck} (t : x ⟶ y)
        (A : MarkedCotangentChart (familyOf x.fiber)) (q : A.U ⟶ y.base) (hq : A.f ≫ t.base = q)
        (d : yoneda.obj A.P.total ⟶ (familyOf y.fiber).space.left.obj) (_ : A.c ≫ c t = d)
        (h : IsPullback d (yoneda.map A.P.toBase) (familyOf y.fiber).space.hom.hom (yoneda.map q))
        (k : ∀ j, yoneda.map (A.P.marking j) ≫ d = yoneda.map q ≫ ((familyOf y.fiber).marking j).hom),
        (Scheme.Modules.pullback A.f).map (τ t).hom ≫ ((L x).α A).hom =
          (pullbackComp A.f t.base ≪≫ pullbackCongr hq).hom.app (L y).M.obj ≫
            ((L y).α ⟨A.U, q, A.P, d, h, k⟩).hom) ∧
      (∀ x, (τ (𝟙 x)).hom = (pullbackId x.base).hom.app (L x).M.obj) ∧
      ∀ {x y z : (markedCurveStack.{u} n).CoGrothendieck} (s : x ⟶ y) (t : y ⟶ z),
        (τ (s ≫ t)).hom =
          (pullbackComp s.base t.base).inv.app (L z).M.obj ≫
          (Scheme.Modules.pullback s.base).map (τ t).hom ≫ (τ s).hom := by
  intro c
  choose τ hτ using fun (x y : (markedCurveStack.{u} n).CoGrothendieck) (t : x ⟶ y) =>
    markedCotangentChartArrow (L x) (L y) t.base (c t)
      (markedFamilyBaseMap_cartesian t).1 (markedFamilyBaseMap_cartesian t).2
  refine ⟨fun {_ _} t => τ _ _ t, fun {_ _} t => hτ _ _ t, ?_, ?_⟩
  · intro x
    have := (L x).M.property
    apply Scheme.Modules.Hom.ext_of_fpqc _ _ _ (markedCotangentChartCover (familyOf x.fiber))
    intro A
    apply (cancel_mono ((L x).α A).hom).mp
    have h := hτ x x (𝟙 x) A A.f (Category.comp_id _) A.c
      (by rw [show c (𝟙 x) = 𝟙 _ from markedFamilyBaseMap_id x, Category.comp_id]) A.cart A.marks
    refine h.trans ?_
    change ((pullbackComp A.f (𝟙 _)).hom.app (L x).M.obj ≫
      (pullbackCongr (Category.comp_id A.f)).hom.app (L x).M.obj) ≫ ((L x).α A).hom = _
    rw [pullbackComp_id_hom]
  · intro x y z s t
    have := (L x).M.property
    apply Scheme.Modules.Hom.ext_of_fpqc _ _ _ (markedCotangentChartCover (familyOf x.fiber))
    intro A
    let B : MarkedCotangentChart (familyOf y.fiber) :=
      ⟨A.U, A.f ≫ s.base, A.P, A.c ≫ c s, by
        rw [Functor.map_comp]; exact A.cart.paste_horiz (markedFamilyBaseMap_cartesian s).1,
        fun j => by
          erw [← Category.assoc, A.marks, Category.assoc,
            show _ ≫ c s = _ from (markedFamilyBaseMap_cartesian s).2 j,
            Functor.map_comp, Category.assoc]⟩
    have hd : A.c ≫ c (s ≫ t) = B.c ≫ c t := by
      rw [show c (s ≫ t) = c s ≫ c t from markedFamilyBaseMap_comp s t, ← Category.assoc]
    have hq : A.f ≫ (s ≫ t).base = B.f ≫ t.base := (Category.assoc _ _ _).symm
    have hC : IsPullback (B.c ≫ c t) (yoneda.map A.P.toBase)
        (familyOf z.fiber).space.hom.hom (yoneda.map (B.f ≫ t.base)) := by
      rw [Functor.map_comp]; exact B.cart.paste_horiz (markedFamilyBaseMap_cartesian t).1
    have kC (j : Fin n) : yoneda.map (A.P.marking j) ≫ B.c ≫ c t =
        yoneda.map (B.f ≫ t.base) ≫ ((familyOf z.fiber).marking j).hom := by
      erw [← Category.assoc, B.marks, Category.assoc,
        show _ ≫ c t = _ from (markedFamilyBaseMap_cartesian t).2 j,
        Functor.map_comp, Category.assoc]
    have hs := hτ x y s A B.f rfl B.c rfl B.cart B.marks
    have ht := hτ y z t B _ rfl _ rfl hC kC
    have hst := hτ x z (s ≫ t) A _ hq _ hd hC kC
    have I := HodgeAtoms.pullbackComp_congr_assoc A.f s.base t.base rfl rfl hq rfl (L z).M.obj
    simp only [pullbackCongr, eqToIso_refl, Iso.trans_refl] at hs ht I hst
    apply (cancel_mono ((L x).α A).hom).mp
    rw [hst, Functor.map_comp, Functor.map_comp]
    have aux {D : Type (u+1)} [Category.{u} D] {A B C E F G H I : D}
        (d : A ≅ B) (a : A ⟶ C) (b : C ⟶ E) (x : E ⟶ I)
        (p : C ⟶ F) (y : F ⟶ I) (q : A ⟶ G) (v : G ⟶ F)
        (r : G ⟶ H) (z : H ⟶ I) (w : B ⟶ H)
        (hb : b ≫ x = p ≫ y) (ha : a ≫ p = q ≫ v) (hv : v ≫ y = r ≫ z)
        (hw : d.hom ≫ w = q ≫ r) :
        w ≫ z = (d.inv ≫ a ≫ b) ≫ x := by
      apply (cancel_epi d.hom).mp
      rw [← Category.assoc, hw, ← Category.assoc d.hom, Iso.hom_inv_id_assoc,
        Category.assoc a, hb, ← Category.assoc a, ha, Category.assoc q v, hv, Category.assoc]
    exact aux ((Scheme.Modules.pullback A.f).mapIso ((pullbackComp s.base t.base).app (L z).M.obj))
      ((Scheme.Modules.pullback A.f).map ((Scheme.Modules.pullback s.base).map (τ y z t).hom))
      ((Scheme.Modules.pullback A.f).map (τ x y s).hom) ((L x).α A).hom
      ((pullbackComp A.f s.base).hom.app (L y).M.obj) ((L y).α B).hom
      ((pullbackComp A.f s.base).hom.app ((Scheme.Modules.pullback t.base).obj (L z).M.obj))
      ((Scheme.Modules.pullback B.f).map (τ y z t).hom)
      ((pullbackComp B.f t.base).hom.app (L z).M.obj)
      ((L z).α ⟨A.U, B.f ≫ t.base, A.P, B.c ≫ c t, hC, kC⟩).hom
      ((pullbackComp A.f (s ≫ t).base ≪≫ pullbackCongr hq).hom.app (L z).M.obj)
      hs ((pullbackComp A.f s.base).hom.naturality (τ y z t).hom) ht I

end HodgeAtoms.Stack
