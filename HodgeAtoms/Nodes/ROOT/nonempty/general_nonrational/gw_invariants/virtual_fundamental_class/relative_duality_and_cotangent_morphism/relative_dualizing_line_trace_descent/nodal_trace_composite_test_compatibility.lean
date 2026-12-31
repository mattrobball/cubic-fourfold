module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare

import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusColimitTwoGeneratorColimVect
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack Limits Stacks.CategoryTheory.Limits.CategoricalPullback
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The projection between the two base changes realizes the original composite cell. -/
@[blueprint "nodal_composite_cartesian_cell"]
private theorem nodalCompositeCartesianCell
    {U M B : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (p : StackInGroupoids.Hom M B) (T : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack T) B) :
    let MT := twoFibreProductStack p a
    let toB : StackInGroupoids.Hom U B := Pseudofunctor.StrongTrans.vcomp
      (F := U.toSchPseudofunctor) (G := M.toSchPseudofunctor) (H := B.toSchPseudofunctor) π p
    let UT := twoFibreProductStack toB a
    let m : StackInGroupoids.Hom MT M := TauCeti.Stack.twoFiberProduct.fst.{u+1, u} p a
    let k : StackInGroupoids.Hom UT U := TauCeti.Stack.twoFiberProduct.fst.{u+1, u} toB a
    let mT : StackInGroupoids.Hom MT (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd.{u+1, u} p a
    let kT : StackInGroupoids.Hom UT (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd.{u+1, u} toB a
    ∃ (πT : StackInGroupoids.Hom UT MT)
      (sq : TwoCartesianSquare π m)
      (hSq : sq.apex = UT.toSchPseudofunctor ∧ HEq sq.fst k ∧ HEq sq.snd πT)
      (overT : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := UT.toSchPseudofunctor) (G := (schemeStack T).toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (F := UT.toSchPseudofunctor)
          (G := MT.toSchPseudofunctor) (H := (schemeStack T).toSchPseudofunctor) πT mT) kT),
      let sqAt := TwoCartesianSquareAt.mk sq hSq.1 hSq.2.1 hSq.2.2
      let cell := cartesianSquareCell (f := π) (a := m) (k := k) (p := πT) sqAt
      (twoFibreProductComm.{u,u+1} toB a).inv = (overT.inv ▷ a) ≫
        Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
          (twoFibreProductComm.{u,u+1} p a).inv cell.inv := by
  intro MT toB UT m k mT kT
  let outer := twoFibreProductComm.{u,u+1} toB a
  let θ := (α_ (show UT.toSchPseudofunctor ⟶ U.toSchPseudofunctor from k)
    (show U.toSchPseudofunctor ⟶ M.toSchPseudofunctor from π)
    (show M.toSchPseudofunctor ⟶ B.toSchPseudofunctor from p)) ≪≫ outer
  obtain ⟨πT, e₁, e₂, h⟩ :=
    (twoFibreProduct_universal.{u, u+1, u, u+1} p a UT.toSchPseudofunctor).1 _ kT θ
  let inner := twoFibreProductComm.{u,u+1} p a
  have he : (e₂.hom ▷ a) ≫ outer.inv = Bicategory.rightAdjointSquare.hcomp
      (B := SchPseudofunctor.{u}) inner.inv e₁.hom := by
    apply (cancel_mono outer.hom).mp
    simp only [Bicategory.rightAdjointSquare.hcomp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    dsimp only [θ, Iso.trans_hom] at h
    rw [h]
    simp [inner]
  have hp : outer.inv = (e₂.inv ▷ a) ≫ Bicategory.rightAdjointSquare.hcomp
      (B := SchPseudofunctor.{u}) inner.inv e₁.hom := by
    rw [← he]
    simp
  have hcart : ∀ b : Scheme.{u}ᵒᵖ,
      (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
        (k.app ⟨b⟩).toFunctor (πT.app ⟨b⟩).toFunctor (π.app ⟨b⟩).toFunctor
        (m.app ⟨b⟩).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁.symm ⟨b⟩))).IsEquivalence := by
    intro b
    let t : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨b⟩
    have swap {A C D E : Type (u+1)} [Category.{u} A] [Category.{u} C]
        [Category.{u} D] [Category.{u} E] (l : A ⥤ C) (r : A ⥤ D)
        (f : C ⥤ E) (g : D ⥤ E) (η : l ⋙ f ≅ r ⋙ g)
        (hη : (squareComparison l r f g η).IsEquivalence) :
        (squareComparison r l g f η.symm).IsEquivalence := by
      have := CategoricalPullback.isEquivalence_swap f g
      have eq : squareComparison l r f g η ⋙ CategoricalPullback.swap f g =
          squareComparison r l g f η.symm :=
        Functor.hext
          (fun x => CategoricalPullback.swap_obj f g ((squareComparison l r f g η).obj x))
          (fun _ _ z => by
            rw [Functor.comp_map]
            exact CategoricalPullback.swap_map_heq f g ((squareComparison l r f g η).map z))
      rw [← eq]
      infer_instance
    let i := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp inner t)
    let o := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp outer t)
    let c := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ t)
    let d := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ t)
    have hi := swap (m.app t).toFunctor (mT.app t).toFunctor (p.app t).toFunctor
      (a.app t).toFunctor i ((stackTwoFibreProductCartesianSquare p a).isEquivalence b)
    have ho := swap (k.app t).toFunctor (kT.app t).toFunctor (toB.app t).toFunctor
      (a.app t).toFunctor o ((stackTwoFibreProductCartesianSquare toB a).isEquivalence b)
    have hc : Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁.symm t) = c.symm := by
      ext x
      simp only [c, Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom, Iso.symm_hom,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
    rw [hc]
    apply swap
    apply (isEquivalence_squareComparison_paste_iff (πT.app t).toFunctor (k.app t).toFunctor
      (m.app t).toFunctor (π.app t).toFunctor c (mT.app t).toFunctor
      (a.app t).toFunctor (p.app t).toFunctor i.symm).mp
    have heq : pasteFiller (πT.app t).toFunctor (k.app t).toFunctor
          (m.app t).toFunctor (π.app t).toFunctor c (mT.app t).toFunctor
          (a.app t).toFunctor (p.app t).toFunctor i.symm =
        topIsoFiller (kT.app t).toFunctor (k.app t).toFunctor (a.app t).toFunctor
          ((π.app t).toFunctor ⋙ (p.app t).toFunctor) o.symm
          ((πT.app t).toFunctor ⋙ (mT.app t).toFunctor) d.symm := by
      ext x
      simp only [pasteFiller_hom_app, topIsoFiller_hom_app, i, o, c, d, Iso.symm_hom,
        Iso.symm_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
      have h₀ := congrArg (fun z => (z.as.app t).toNatTrans.app x) he
      change (e₂.hom.as.app t ▷ a.app t ≫ outer.inv.as.app t).toNatTrans.app x =
        ((α_ (πT.app t) (mT.app t) (a.app t)).hom ≫
          πT.app t ◁ inner.inv.as.app t ≫
          (α_ (πT.app t) (m.app t) (p.app t)).inv ≫
          e₁.hom.as.app t ▷ p.app t ≫ (α_ (k.app t) (π.app t) (p.app t)).hom).toNatTrans.app x at h₀
      repeat' erw [Cat.Hom₂.comp_app] at h₀
      erw [Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app, Cat.associator_hom_app,
        Category.id_comp, Category.id_comp, Category.comp_id] at h₀
      exact h₀.symm
    rw [heq]
    exact (isEquivalence_squareComparison_congr_top _ _ _ _ _ _ _).mp ho
  let sq : TwoCartesianSquare π m :=
    ⟨U.isGroupoid, M.isGroupoid, MT.isGroupoid, UT.toSchPseudofunctor, k, πT, e₁.symm, hcart⟩
  refine ⟨πT, sq, ⟨rfl, HEq.rfl, HEq.rfl⟩, e₂, ?_⟩
  dsimp only
  rw [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]
  exact hp

set_option backward.isDefEq.respectTransparency false in
/-- Transport affine nodal charts from the canonical pullback to a specified square. -/
@[blueprint "nodal_charts_pullback_square"]
private theorem nodalChartsPullbackSquare
    {X S Y T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (a : StackInGroupoids.Hom T S) (k : StackInGroupoids.Hom Y X)
    (q : StackInGroupoids.Hom Y T)
    (sq : @TwoCartesianSquareAt _ _ _ _ _ Y.toSchPseudofunctor f a k q)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack f a) (S := T)
      (TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f a)) : hasAffineNodalSchemeCharts q := by
  classical
  let P := twoFibreProductStack f a
  let q₀ : P.toSchPseudofunctor ⟶ T.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f a
  let e : Y.toSchPseudofunctor ⟶ P.toSchPseudofunctor :=
    twoFibreProductLift.{u,u+1,u,u+1} f a k q sq.comm
  let β := twoFibreProductLift_sndIso.{u,u+1,u,u+1} f a k q sq.comm
  have he (t : LocallyDiscrete Scheme.{u}ᵒᵖ) : (e.app t).toFunctor.IsEquivalence := by
    have h := twoCartesianSquareAt_lift_app_isEquivalence sq.square k q
      sq.apex_eq sq.fst_heq sq.snd_heq t
    rw [TwoCartesianSquareAt.mk_eq] at h
    exact h
  apply (hasAffineNodalSchemeCharts_iff q).mpr
  intro V v x
  obtain ⟨U, r, ha, hr, hy, hu⟩ :=
    (hasAffineNodalSchemeCharts_iff (X := P) (S := T) q₀).mp hc V v x
  have lift (C : Scheme.{u}) (g₀ : (schemeStack C).toSchPseudofunctor ⟶ P.toSchPseudofunctor) :
      ∃ g : (schemeStack C).toSchPseudofunctor ⟶ Y.toSchPseudofunctor,
        Nonempty (g ≫ e ≅ g₀) := by
    revert g₀
    rw [schemeStack_toSchPseudofunctor]
    intro g₀
    let t : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨Opposite.op C⟩
    let E := (e.app t).toFunctor
    have : E.IsEquivalence := he t
    let A := Pseudofunctor.yonedaEquiv.{u+1} Y.toSchPseudofunctor C
    let B := Pseudofunctor.yonedaEquiv.{u+1} P.toSchPseudofunctor C
    let z := B.functor.obj g₀
    let y := E.objPreimage z
    let g := A.inverse.obj y
    refine ⟨g, ⟨B.functor.preimageIso ?_⟩⟩
    exact E.mapIso (A.counitIso.app y) ≪≫ E.objObjPreimageIso z
  obtain ⟨g, ⟨γ⟩⟩ := lift U.curve U.toCurve
  let cell := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g β.symm ≪≫
    (α_ g e q₀).symm ≪≫ Bicategory.whiskerRightIso γ q₀ ≪≫ U.cartesian.comm
  have cart : ∀ b : Scheme.{u}ᵒᵖ,
      (squareComparison (g.app ⟨b⟩).toFunctor ((schemeStackMap U.family).app ⟨b⟩).toFunctor
        (q.app ⟨b⟩).toFunctor (U.toBase.app ⟨b⟩).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩))).IsEquivalence := by
    intro b
    let t : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨b⟩
    have := he t
    have h₀ := twoCartesianSquareAt_lift_app_isEquivalence U.cartesian.square U.toCurve
      (schemeStackMap U.family) U.cartesian.apex_eq U.cartesian.fst_heq U.cartesian.snd_heq t
    rw [TwoCartesianSquareAt.mk_eq, twoFibreProductLift_app_eq_squareComparison] at h₀
    let A : CategoricalPullback.CatCommSqOver (q.app t).toFunctor (U.toBase.app t).toFunctor
        ((schemeStack U.curve).toSchPseudofunctor.obj t) :=
      ⟨(g.app t).toFunctor, ((schemeStackMap U.family).app t).toFunctor,
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)⟩
    let B : CategoricalPullback.CatCommSqOver (q₀.app t).toFunctor (U.toBase.app t).toFunctor
        ((schemeStack U.curve).toSchPseudofunctor.obj t) :=
      ⟨(U.toCurve.app t).toFunctor, ((schemeStackMap U.family).app t).toFunctor,
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.cartesian.comm t)⟩
    refine CatCommSqOver.isEquivalence_of_cube_of_isEquivalence A B (𝟭 _) (e.app t).toFunctor
      (𝟭 _) (𝟭 _) (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ t))
      (Iso.refl _) (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β.symm t))
      (Iso.refl _) ?_ h₀
    intro z
    simp only [A, B, Iso.refl_hom, NatTrans.id_app, Functor.id_map,
      Functor.id_obj, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Iso.symm_hom]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
    change (g.app t ◁ β.inv.as.app t ≫ (α_ (g.app t) (e.app t) (q₀.app t)).inv ≫
      γ.hom.as.app t ▷ q₀.app t ≫ U.cartesian.comm.hom.as.app t).toNatTrans.app z = _
    repeat' erw [Cat.Hom₂.comp_app]
    erw [Cat.whiskerLeft_app, Cat.associator_inv_app, Cat.whiskerRight_app, Category.id_comp]
  let Q : TwoCartesianSquare q U.toBase :=
    ⟨Y.isGroupoid, T.isGroupoid, (schemeStack U.base).isGroupoid,
      (schemeStack U.curve).toSchPseudofunctor, g, schemeStackMap U.family, cell, cart⟩
  let W : NodalSchemeChart q :=
    ⟨U.base, U.baseCompact, U.baseQuasiSeparated, U.curve, U.toBase, g, U.family, U.prestable,
      TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl⟩
  exact ⟨W, r, ha, hr, hy, hu⟩

/-- A nodal trace descent system is compatible with every scheme test of the composite of
the nodal morphism with an algebraic base map. -/
@[blueprint "nodal_trace_composite_test_compatibility"]
theorem nodalTraceCompositeTestCompatibility
    {U M B : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (p : StackInGroupoids.Hom M B)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B)
    (hc : hasAffineNodalSchemeCharts π) {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescentSystem tr) :
    nodalTraceOnCompositeSchemeTests π p hU hM hc D := by
  have dm {X Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X B)
      (g : StackInGroupoids.Hom Z B) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z) :
      IsDeligneMumford (twoFibreProductStack f g) := by
    refine ⟨twoFibreProduct_isAlgebraicStack f g hX.isAlgebraicStack hB
      hZ.isAlgebraicStack, ?_⟩
    obtain ⟨U, u, huE, huS⟩ := hX.exists_etale_atlas
    obtain ⟨V, v, hvE, hvS⟩ := hZ.exists_etale_atlas
    -- `S` represents `h_U ×_Y h_V`, because maps from schemes to `Y` are representable.
    obtain ⟨R, -⟩ := (hB.diagonal U (u.vcomp f)).2.2 V (v.vcomp g)
    -- An étale atlas `h_W ⟶ S` of that algebraic space.
    obtain ⟨W, w, hwE, hwS⟩ := algebraicSpace_hasEtaleAtlas ⟨R.space, R.isAlgebraicSpace⟩
    -- The map `S ⟶ X ×_Y Z` is étale and surjective; compose it with the atlas of `S`.
    obtain ⟨c, -, -, hcE, hcS⟩ := twoFibreProduct_atlasComparison f g u v huE huS hvE hvS R
    exact ⟨W, w.vcomp c, compositionRepresentableEtale w c hwE hcE,
      compositionRepresentableSurjective w c hwE hwS hcS⟩
  apply (nodalTraceOnCompositeSchemeTests_iff π p hU hM hc D).mpr
  intro respectsPasting T a MT toB UT m k mT kT
  have hMT : IsDeligneMumford MT := dm p a hM (schemeStack_isDeligneMumford T)
  have hUT : IsDeligneMumford UT := dm toB a hU (schemeStack_isDeligneMumford T)
  obtain ⟨πT, sq, hSq, overT, hpaste⟩ := nodalCompositeCartesianCell π p T a
  let sqAt := TwoCartesianSquareAt.mk sq hSq.1 hSq.2.1 hSq.2.2
  have hcT := nodalChartsPullbackSquare π m k πT sqAt (D.closed π m hU hM hMT hc).2
  exact ⟨hMT, hUT, πT, sq, hSq, overT, hcT, hpaste,
    D.traceBaseChange (X := U) (S := M) (Y := UT) (T := MT)
      (f := π) (a := m) (k := k) (p := πT) sqAt hU hM hUT hMT hc hcT⟩

end HodgeAtoms
