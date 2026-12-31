module

public import Mathlib.CategoryTheory.GuitartExact.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreePullbackFunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.pullbackFunctorCompIso.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.pullbackFunctor.api
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Order.WellFounded

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- A degree square of levelwise base change is exact. The structured arrows
in the chosen degree form a full subcategory refining every structured arrow. -/
theorem degreeExchangeExact {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (e : degreeInclusion Y n ⋙ pullbackFunctor a ≅
      degreePullbackFunctor a n ⋙ degreeInclusion X n) :
    TwoSquare.GuitartExact (T := degreePullbackFunctor a n) (L := degreeInclusion Y n)
      (R := degreeInclusion X n) (B := pullbackFunctor a) e.inv := by
  have endEq (i k : n ⟶ n) : i = k := by
    have hid (r : n ⟶ n) : r.unop = 𝟙 n.unop := by
      apply SemiSimplexCategory.homEquiv.injective
      rw [SemiSimplexCategory.homEquiv_id]
      ext x
      have h := (SemiSimplexCategory.homEquiv r.unop).strictMono
      exact le_antisymm (h.le_id x) (h.id_le x)
    exact Quiver.Hom.unop_inj ( (hid i).trans (hid k).symm )
  have ff (Z : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) :
      (degreeInclusion Z n).Full ∧ (degreeInclusion Z n).Faithful := by
    let I := degreeInclusion Z n
    let C := AlgebraicSpaceEtaleObject (ofAlgSpace (Z.obj n)).toSchPseudofunctor
    let p (V : C) : V.V ⟶ Z.obj n := (I.obj V).obj.hom
    have hv (V : C) : V.v = ofPresheafHom (p V).hom := by
      apply strongTrans_ofPresheaf_ext
      rintro ⟨T⟩ ⟨⟨x⟩⟩
      exact (homOfStrongTrans_app V.v T x).symm.trans
        (congrArg (fun k => k.app T x) (degreeInclusion_obj_structure n V).symm)
    have hm {V W : C} (r : V ⟶ W) : (I.map r).hom.left = r.φ := by
      apply ObjectProperty.hom_ext
      exact eq_of_heq (degreeInclusion_map_presheaf n r)
    constructor
    · constructor
      intro V W r
      have h : r.hom.left ≫ p W = p V := by
        have hw : r.hom.left ≫ p W = p V ≫ Z.map r.hom.right := r.hom.w
        exact hw.trans ((congrArg (fun k => p V ≫ Z.map k) (endEq r.hom.right (𝟙 n))).trans
          ((congrArg (p V ≫ ·) (Z.map_id n)).trans (Category.comp_id _)))
      obtain ⟨s, hs, _⟩ := ((algebraicSpace_etaleSite_comparison (Z.obj n)).2
        V W (p V) (p W) (hv V) (hv W)).2 r.hom.left h
      refine ⟨s, ?_⟩
      apply ObjectProperty.hom_ext
      apply CommaMorphism.ext
      · exact (hm s).trans hs
      · exact endEq _ _
    · constructor
      intro V W f g h
      obtain ⟨hw, hu⟩ := (algebraicSpace_etaleSite_comparison (Z.obj n)).2
        V W (p V) (p W) (hv V) (hv W)
      exact (hu f.φ (hw f)).unique rfl
        ((hm g).symm.trans ((congrArg (fun r => r.hom.left) h.symm).trans (hm f)))
  let L := degreeInclusion Y n
  let R := degreeInclusion X n
  let T := degreePullbackFunctor a n
  let B := pullbackFunctor a
  let w : TwoSquare T L R B := e.inv
  let : L.Full := (ff Y).1
  let : L.Faithful := (ff Y).2
  let : R.Full := (ff X).1
  let : R.Faithful := (ff X).2
  let : RepresentablyFlat B := pullbackFunctor_representablyFlat a
  apply (TwoSquare.guitartExact_iff_initial w).2
  intro U₀
  let U := R.obj U₀
  let F := w.structuredArrowDownwards U₀
  let : F.Faithful := by
    constructor
    intro V W f g h
    apply StructuredArrow.hom_ext
    apply L.map_injective
    exact congrArg (fun r => r.right) h
  let : F.Full := by
    constructor
    intro V W f
    let s : V.right ⟶ W.right := L.preimage f.right
    have hs : L.map s = f.right := L.map_preimage _
    have h : V.hom ≫ T.map s = W.hom := by
      apply R.map_injective
      apply (cancel_mono (e.inv.app W.right)).1
      have he : R.map (T.map s) ≫ e.inv.app W.right =
          e.inv.app V.right ≫ B.map (L.map s) := e.inv.naturality s
      rw [R.map_comp, Category.assoc, he, hs, ← Category.assoc]
      exact StructuredArrow.w f
    exact ⟨StructuredArrow.homMk s h, StructuredArrow.hom_ext _ _ hs⟩
  apply Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
  intro A
  let δ : n ⟶ A.right.obj.right := A.hom.hom.right
  let W : AlgSpace.{u} := ⟨pullback (Y.map δ).hom A.right.obj.hom.hom,
    isAlgebraicSpace_pullback _ _ (Y.obj n).property A.right.obj.left.property
      (Y.obj A.right.obj.right).property⟩
  let pW : W ⟶ Y.obj n := ObjectProperty.homMk (pullback.fst (Y.map δ).hom A.right.obj.hom.hom)
  have hpW : IsEtaleSpaceHom pW :=
    isEtaleSpaceHom_of_isPullback_fst pW
      (ObjectProperty.homMk (pullback.snd (Y.map δ).hom A.right.obj.hom.hom) :
        W ⟶ A.right.obj.left)
      (Y.map δ) A.right.obj.hom (IsPullback.of_hasPullback _ _) A.right.property
  have hcomp : (U.obj.hom.hom ≫ (a.app n).hom) ≫ (Y.map δ).hom =
      (A.hom.hom.left.hom ≫ pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom) ≫
        A.right.obj.hom.hom := by
    have hnat : (X.map δ).hom ≫ (a.app A.right.obj.right).hom =
        (a.app n).hom ≫ (Y.map δ).hom :=
      congrArg InducedCategory.Hom.hom (a.naturality δ)
    have hw : A.hom.hom.left.hom ≫ pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom =
        U.obj.hom.hom ≫ (X.map δ).hom :=
      congrArg InducedCategory.Hom.hom A.hom.hom.w
    have h1 : U.obj.hom.hom ≫ (a.app n).hom ≫ (Y.map δ).hom =
        U.obj.hom.hom ≫ (X.map δ).hom ≫ (a.app A.right.obj.right).hom :=
      congrArg (U.obj.hom.hom ≫ ·) hnat.symm
    have h2 : (U.obj.hom.hom ≫ (X.map δ).hom) ≫ (a.app A.right.obj.right).hom =
        (A.hom.hom.left.hom ≫ pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom) ≫
          (a.app A.right.obj.right).hom :=
      congrArg (· ≫ (a.app A.right.obj.right).hom) hw.symm
    have h3 : A.hom.hom.left.hom ≫
        pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom ≫
          (a.app A.right.obj.right).hom =
        A.hom.hom.left.hom ≫
        pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom ≫ A.right.obj.hom.hom :=
      congrArg (A.hom.hom.left.hom ≫ ·) pullback.condition
    exact (Category.assoc _ _ _).trans (h1.trans ((Category.assoc _ _ _).symm.trans
      (h2.trans ((Category.assoc _ _ _).trans (h3.trans (Category.assoc _ _ _).symm)))))
  let gW : U.obj.left.obj ⟶ W.obj :=
    pullback.lift (U.obj.hom.hom ≫ (a.app n).hom)
      (A.hom.hom.left.hom ≫ pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom) hcomp
  have hgW : gW ≫ pW.hom = U.obj.hom.hom ≫ (a.app n).hom := pullback.lift_fst _ _ _
  let π : (⟨⟨W, n, pW⟩, hpW⟩ : SimplicialSpaceEtaleSite Y) ⟶ A.right := ObjectProperty.homMk {
    left := ObjectProperty.homMk (pullback.snd (Y.map δ).hom A.right.obj.hom.hom)
    right := δ
    w := by
      apply ObjectProperty.hom_ext
      exact pullback.condition.symm
  }
  let V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor :=
    ⟨W, ofPresheafHom pW.hom, (isEtaleSpaceHom_iff pW).1 hpW⟩
  let V' : SimplicialSpaceEtaleSite Y := ⟨⟨W, n, pW⟩, hpW⟩
  have hv : L.obj V = V' := by
    apply ObjectProperty.FullSubcategory.ext
    have hh : (L.obj V).obj.hom = pW := by
      apply ObjectProperty.hom_ext
      rw [degreeInclusion_obj_structure]
      ext T x
      exact homOfStrongTrans_app V.v T x
    exact congrArg (fun q : W ⟶ Y.obj n => (⟨W, n, q⟩ : Comma (𝟭 AlgSpace.{u}) Y)) hh
  have factor : ∃ (k : U ⟶ B.obj (L.obj V)) (m : L.obj V ⟶ A.right),
      k ≫ B.map m = A.hom := by
    rw [hv]
    refine ⟨ObjectProperty.homMk {
      left := ObjectProperty.homMk (pullback.lift U.obj.hom.hom gW hgW.symm)
      right := 𝟙 n
      w := by
        apply ObjectProperty.hom_ext
        change pullback.lift U.obj.hom.hom gW hgW.symm ≫ ((pullbackFunctor a).obj V').obj.hom.hom =
          U.obj.hom.hom ≫ (X.map (𝟙 n)).hom
        rw [pullbackFunctor_obj_hom, X.map_id]
        exact (pullback.lift_fst _ _ _).trans (Category.comp_id _).symm
    }, π, ?_⟩
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · apply ObjectProperty.hom_ext
      apply pullback.hom_ext
      · have hw : A.hom.hom.left.hom ≫
            pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom =
            U.obj.hom.hom ≫ (X.map δ).hom :=
          congrArg InducedCategory.Hom.hom A.hom.hom.w
        have hm : ((pullbackFunctor a).map π).hom.left.hom ≫
            pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom =
            pullback.fst (a.app n).hom pW.hom ≫ (X.map δ).hom :=
          pullbackFunctor_map_left_fst a π
        change pullback.lift U.obj.hom.hom gW hgW.symm ≫
            ((pullbackFunctor a).map π).hom.left.hom ≫
              pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom =
          A.hom.hom.left.hom ≫ pullback.fst (a.app A.right.obj.right).hom A.right.obj.hom.hom
        exact (congrArg (pullback.lift U.obj.hom.hom gW hgW.symm ≫ ·) hm).trans
          ((pullback.lift_fst_assoc U.obj.hom.hom gW hgW.symm _).trans hw.symm)
      · have hm : ((pullbackFunctor a).map π).hom.left.hom ≫
            pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom =
            pullback.snd (a.app n).hom pW.hom ≫ pullback.snd (Y.map δ).hom A.right.obj.hom.hom :=
          pullbackFunctor_map_left_snd a π
        change pullback.lift U.obj.hom.hom gW hgW.symm ≫
            ((pullbackFunctor a).map π).hom.left.hom ≫
              pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom =
          A.hom.hom.left.hom ≫ pullback.snd (a.app A.right.obj.right).hom A.right.obj.hom.hom
        exact (congrArg (pullback.lift U.obj.hom.hom gW hgW.symm ≫ ·) hm).trans
          ((pullback.lift_snd_assoc U.obj.hom.hom gW hgW.symm _).trans (pullback.lift_snd _ _ _))
    · exact Category.id_comp δ
  obtain ⟨k, m, hm⟩ := factor
  let r : U₀ ⟶ T.obj V := R.preimage (k ≫ e.hom.app V)
  have hr : R.map r = k ≫ e.hom.app V := R.map_preimage _
  refine ⟨StructuredArrow.mk r, ⟨StructuredArrow.homMk m ?_⟩⟩
  change (R.map r ≫ e.inv.app V) ≫ B.map m = A.hom
  rw [hr, Category.assoc k, Iso.hom_inv_id_app]
  exact (congrArg (· ≫ B.map m) (Category.comp_id k)).trans hm

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
