module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_conormal_pullback_aux
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Lift a test ideal section through flat base change, retaining both its function
and its conormal class on the test square. -/
public theorem conormal_test_section_flat
    {T W U' U P' P : Scheme.{u}} {j' : U' ⟶ P'} {j : U ⟶ P}
    [AlgebraicGeometry.IsClosedImmersion j'] [AlgebraicGeometry.IsClosedImmersion j]
    {g : U' ⟶ U} {r : P' ⟶ P} [Flat r] (sq : IsPullback j' g r j)
    (t : T ⟶ W) (p' : W ⟶ P') (p : W ⟶ P) (hp : p = p' ≫ r)
    (q' : T ⟶ U') (q : T ⟶ U) (hq : q' ≫ g = q)
    (w' : t ≫ p' = q' ≫ j') (w : t ≫ p = q ≫ j)
    (s' : Γ((pullback p').obj j'.ker.sheaf, ⊤)) :
    ∃ s : Γ((pullback p).obj j.ker.sheaf, ⊤),
      ((pullback p).map j.ker.sheafι ≫ (pullbackObjUnitIso p).hom).app ⊤ s =
        ((pullback p').map j'.ker.sheafι ≫ (pullbackObjUnitIso p').hom).app ⊤ s' ∧
      ((pullback q').map (conormalCartesianMap sq)).app ⊤
        (((pullbackComp q' g).inv.app j.conormal.obj).app ⊤
          (((pullbackCongr hq.symm).hom.app j.conormal.obj).app ⊤
            (((pullback q).map j.conormalObjIsoPullbackKer.inv).app ⊤
              (((pullbackCompIsoOfCommSq ⟨w⟩).hom.app j.ker.sheaf).app ⊤
                (t.pullbackSections _ ⊤ s))))) =
        ((pullback q').map j'.conormalObjIsoPullbackKer.inv).app ⊤
          (((pullbackCompIsoOfCommSq ⟨w'⟩).hom.app j'.ker.sheaf).app ⊤
            (t.pullbackSections _ ⊤ s')) := by
  subst p q
  obtain ⟨Φ, hΦ, hdef⟩ := conormalSquareMap_spec sq.w
  have hk := Scheme.IdealSheafData.ker_eq_comap_of_isPullback j sq
  let _ : IsIso Φ := by
    have hι : eqToHom (congrArg Scheme.IdealSheafData.sheaf hk.symm) ≫ j'.ker.sheafι =
        (j.ker.comap r).sheafι := by
      have tr : ∀ (A B : P'.IdealSheafData) (h : A = B),
          eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫ B.sheafι = A.sheafι := by
        rintro A _ rfl
        exact Category.id_comp _
      exact tr _ _ hk.symm
    have heq : Φ = j.ker.pullbackSheafHom r ≫
        eqToHom (congrArg Scheme.IdealSheafData.sheaf hk.symm) := by
      apply (cancel_mono j'.ker.sheafι).mp
      rw [hΦ, Category.assoc, hι, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
    rw [heq]
    infer_instance
  let ψ := (pullbackComp p' r).inv.app j.ker.sheaf ≫ (pullback p').map Φ
  let s := (inv ψ).app ⊤ s'
  have hs : ψ.app ⊤ s = s' :=
    congrArg (fun f : (pullback p').obj j'.ker.sheaf ⟶ (pullback p').obj j'.ker.sheaf =>
      f.app ⊤ s') (IsIso.inv_hom_id ψ)
  refine ⟨s, ?_, ?_⟩
  · have hfun : ψ ≫ (pullback p').map j'.ker.sheafι ≫ (pullbackObjUnitIso p').hom =
        (pullback (p' ≫ r)).map j.ker.sheafι ≫ (pullbackObjUnitIso (p' ≫ r)).hom := by
      have hnat : (pullback (p' ≫ r)).map j.ker.sheafι ≫
          (pullbackComp p' r).inv.app (𝟙_ P.Modules) =
          (pullbackComp p' r).inv.app j.ker.sheaf ≫ (pullback p').map ((pullback r).map j.ker.sheafι) :=
        (pullbackComp p' r).inv.naturality j.ker.sheafι
      unfold ψ
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, hΦ, CategoryTheory.Functor.map_comp_assoc,
        ← Category.assoc, ← hnat,
        Category.assoc, pullbackObjUnitIso_comp]
    rw [← hfun]
    exact congrArg (((pullback p').map j'.ker.sheafι ≫ (pullbackObjUnitIso p').hom).app ⊤) hs
  · have hmor :
        (pullbackCompIsoOfCommSq ⟨w⟩).hom.app j.ker.sheaf ≫
          (pullback (q' ≫ g)).map j.conormalObjIsoPullbackKer.inv ≫
          (pullbackComp q' g).inv.app j.conormal.obj ≫
          (pullback q').map (conormalCartesianMap sq) =
        (pullback t).map ψ ≫ (pullbackCompIsoOfCommSq ⟨w'⟩).hom.app j'.ker.sheaf ≫
          (pullback q').map j'.conormalObjIsoPullbackKer.inv := by
      have paste := pullbackCompIsoOfCommSq_paste_flat t p' r _ rfl q' g _ rfl j' j sq.w
        w' w j.ker.sheaf
      have hnat : (pullback (q' ≫ g)).map j.conormalObjIsoPullbackKer.inv ≫
          (pullbackComp q' g).inv.app j.conormal.obj =
          (pullbackComp q' g).inv.app ((pullback j).obj j.ker.sheaf) ≫
          (pullback q').map ((pullback g).map j.conormalObjIsoPullbackKer.inv) :=
        (pullbackComp q' g).inv.naturality _
      have hnat' : (pullback t).map ((pullback p').map Φ) ≫
          (pullbackCompIsoOfCommSq ⟨w'⟩).hom.app j'.ker.sheaf =
          (pullbackCompIsoOfCommSq ⟨w'⟩).hom.app ((pullback r).obj j.ker.sheaf) ≫
          (pullback q').map ((pullback j').map Φ) :=
        (pullbackCompIsoOfCommSq ⟨w'⟩).hom.naturality Φ
      rw [conormalCartesianMap_eq_conormalSquareMap, hdef, reassoc_of% hnat]
      unfold ψ
      rw [CategoryTheory.Functor.map_comp (pullback t), Category.assoc, reassoc_of% hnat']
      have hpaste := congrArg (fun k => k ≫ (pullback q').map ((pullback j').map Φ) ≫
        (pullback q').map j'.conormalObjIsoPullbackKer.inv) paste
      simp only [CategoryTheory.Functor.map_comp]
      rw [← CategoryTheory.Functor.map_comp_assoc (pullback q') ((pullback g).map j.conormalObjIsoPullbackKer.inv)
          ((pullback g).map j.conormalObjIsoPullbackKer.hom),
        ← CategoryTheory.Functor.map_comp (pullback g) j.conormalObjIsoPullbackKer.inv
          j.conormalObjIsoPullbackKer.hom, Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
      simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
        eqToIso.hom, eqToHom_app, Category.id_comp, CategoryTheory.Functor.map_comp,
        Category.assoc] at hpaste
      erw [← Category.assoc (𝟙 _) ((pullbackComp q' g).inv.app ((pullback j).obj j.ker.sheaf)),
        Category.id_comp] at hpaste
      simp only [pullbackCongr, eqToIso.hom, eqToHom_app]
      exact hpaste
    have happ := congrArg (fun f : (pullback t).obj ((pullback (p' ≫ r)).obj j.ker.sheaf) ⟶
        (pullback q').obj j'.conormal.obj => f.app ⊤ (t.pullbackSections _ ⊤ s)) hmor
    refine happ.trans ?_
    change ((pullback q').map j'.conormalObjIsoPullbackKer.inv).app ⊤
      (((pullbackCompIsoOfCommSq ⟨w'⟩).hom.app j'.ker.sheaf).app ⊤
        (((pullback t).map ψ).app ⊤ (t.pullbackSections _ ⊤ s))) = _
    exact congrArg (fun z => ((pullback q').map j'.conormalObjIsoPullbackKer.inv).app ⊤
      (((pullbackCompIsoOfCommSq ⟨w'⟩).hom.app j'.ker.sheaf).app ⊤ z))
      ((Scheme.Hom.pullbackSections_naturality t _ ⊤ ψ s).trans
        (congrArg (t.pullbackSections _ ⊤) hs))

end HodgeAtoms.Stack
