module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_comparison
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The two descriptions of the universal curve over a test family agree: flattening
`M ×_D (D ×_B C)` at the chart level agrees with the pullback of `q : C ⟶ B` along
`b ≫ d ≫ r`, compatibly with the base and on every test point. -/
theorem forgettingChartFlatten
    {M D C B : SchPseudofunctor.{0}} {d : M ⟶ D} {r : D ⟶ B} {q : C ⟶ B}
    {T : Scheme.{0}} {b : (schemeStack T).toSchPseudofunctor ⟶ M}
    (R : SpaceRep (TauCeti.Stack.twoFiberProduct.fst d
      (TauCeti.Stack.twoFiberProduct.fst r q)) b)
    (L : SpaceRep q ((b ≫ d) ≫ r)) :
    ∃ θ : R.space ≅ L.space,
      θ.hom ≫ L.toBase = R.toBase ∧
      ∀ (W : Scheme.{0})
        (z : (TauCeti.Stack.twoFiberProduct
          (TauCeti.Stack.twoFiberProduct.fst d
            (TauCeti.Stack.twoFiberProduct.fst r q)) b).obj ⟨op W⟩),
        θ.hom.app (op W) (R.pointOf z) =
          L.pointOf ⟨z.fst.snd.snd, z.snd,
            z.fst.snd.iso.symm ≪≫
              (r.app ⟨op W⟩).toFunctor.mapIso
                (z.fst.iso.symm ≪≫ (d.app ⟨op W⟩).toFunctor.mapIso z.iso)⟩ := by
  classical
  let t := TauCeti.Stack.twoFiberProduct.fst d
    (TauCeti.Stack.twoFiberProduct.fst r q)
  let s1 := TauCeti.Stack.twoFiberProduct.swap t b
  let p1 := TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst d
    (TauCeti.Stack.twoFiberProduct.fst r q) b
  let p2 := TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst r q (b ≫ d)
  let s2 := TauCeti.Stack.twoFiberProduct.swap ((b ≫ d) ≫ r) q
  let Φ : TauCeti.Stack.twoFiberProduct t b ⟶
      TauCeti.Stack.twoFiberProduct q ((b ≫ d) ≫ r) :=
    s1 ≫ p1 ≫ p2 ≫ s2
  have hΦapp : ∀ X : LocallyDiscrete Scheme.{0}ᵒᵖ,
      Φ.app X = s1.app X ≫ p1.app X ≫ p2.app X ≫ s2.app X := by
    intro X
    simp only [Φ, CategoryTheory.Pseudofunctor.StrongTrans.comp_app]
  have hΦ_obj : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (w : (TauCeti.Stack.twoFiberProduct t b).obj X),
      (Φ.app X).toFunctor.obj w =
        (s2.app X).toFunctor.obj ((p2.app X).toFunctor.obj
          ((p1.app X).toFunctor.obj ((s1.app X).toFunctor.obj w))) := by
    intro X w
    rw [hΦapp X]
    simp only [CategoryTheory.Cat.Hom.comp_obj]
  have hs1_obj : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (w : (TauCeti.Stack.twoFiberProduct t b).obj X),
      (s1.app X).toFunctor.obj w =
        (⟨w.snd, w.fst, w.iso.symm⟩ :
          (TauCeti.Stack.twoFiberProduct b t).obj X) := by
    intro X w
    dsimp only [s1]
    rw [TauCeti.Stack.twoFiberProduct.swap_app_toFunctor]
    exact CategoryTheory.Limits.CategoricalPullback.swap_obj
      (F := (t.app X).toFunctor) (G := (b.app X).toFunctor) w
  have hp1_fst : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct b t).obj X),
      ((p1.app X).toFunctor.obj x).fst = x.fst := by
    intro X x
    dsimp only [p1]
    rw [TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst,
      TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
      TauCeti.Stack.twoFiberProduct.liftApp_obj_fst,
      TauCeti.Stack.twoFiberProduct.fst_app_toFunctor]
    rfl
  have hp1_snd : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct b t).obj X),
      ((p1.app X).toFunctor.obj x).snd = x.snd.snd := by
    intro X x
    dsimp only [p1]
    rw [TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst,
      TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
      TauCeti.Stack.twoFiberProduct.liftApp_obj_snd,
      CategoryTheory.Pseudofunctor.StrongTrans.comp_app,
      CategoryTheory.Cat.Hom.comp_obj,
      TauCeti.Stack.twoFiberProduct.snd_app_toFunctor,
      TauCeti.Stack.twoFiberProduct.snd_app_toFunctor]
    rfl
  have hp1_iso : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct b t).obj X),
      ((p1.app X).toFunctor.obj x).iso =
        (d.app X).toFunctor.mapIso x.iso ≪≫ x.snd.iso := by
    intro X x
    change (((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst d
      (TauCeti.Stack.twoFiberProduct.fst r q) b).app X).toFunctor.obj x).iso =
        (d.app X).toFunctor.mapIso x.iso ≪≫ x.snd.iso
    apply CategoryTheory.Iso.ext
    rw [CategoryTheory.Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
    dsimp only [TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst,
      TauCeti.Stack.twoFiberProduct.lift, CategoryTheory.Functor.toCatHom]
    rw [TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
      TauCeti.Stack.twoFiberProduct.liftIso_hom,
      TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso_hom_as_app_toNatTrans_app]
  have hp2_fst : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct (b ≫ d)
        (TauCeti.Stack.twoFiberProduct.fst r q)).obj X),
      ((p2.app X).toFunctor.obj x).fst = x.fst := by
    intro X x
    dsimp only [p2]
    rw [TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst,
      TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
      TauCeti.Stack.twoFiberProduct.liftApp_obj_fst,
      TauCeti.Stack.twoFiberProduct.fst_app_toFunctor]
    rfl
  have hp2_snd : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct (b ≫ d)
        (TauCeti.Stack.twoFiberProduct.fst r q)).obj X),
      ((p2.app X).toFunctor.obj x).snd = x.snd.snd := by
    intro X x
    dsimp only [p2]
    rw [TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst,
      TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
      TauCeti.Stack.twoFiberProduct.liftApp_obj_snd,
      CategoryTheory.Pseudofunctor.StrongTrans.comp_app,
      CategoryTheory.Cat.Hom.comp_obj,
      TauCeti.Stack.twoFiberProduct.snd_app_toFunctor,
      TauCeti.Stack.twoFiberProduct.snd_app_toFunctor]
    rfl
  have hp2_iso : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct (b ≫ d)
        (TauCeti.Stack.twoFiberProduct.fst r q)).obj X),
      ((p2.app X).toFunctor.obj x).iso =
        (r.app X).toFunctor.mapIso x.iso ≪≫ x.snd.iso := by
    intro X x
    change (((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst r q
      (b ≫ d)).app X).toFunctor.obj x).iso =
        (r.app X).toFunctor.mapIso x.iso ≪≫ x.snd.iso
    apply CategoryTheory.Iso.ext
    rw [CategoryTheory.Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
    dsimp only [TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst,
      TauCeti.Stack.twoFiberProduct.lift, CategoryTheory.Functor.toCatHom]
    rw [TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
      TauCeti.Stack.twoFiberProduct.liftIso_hom,
      TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso_hom_as_app_toNatTrans_app]
  have hs2_obj : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct ((b ≫ d) ≫ r) q).obj X),
      (s2.app X).toFunctor.obj x =
        (⟨x.snd, x.fst, x.iso.symm⟩ :
          (TauCeti.Stack.twoFiberProduct q ((b ≫ d) ≫ r)).obj X) := by
    intro X x
    dsimp only [s2]
    rw [TauCeti.Stack.twoFiberProduct.swap_app_toFunctor]
    exact CategoryTheory.Limits.CategoricalPullback.swap_obj
      (F := (((b ≫ d) ≫ r).app X).toFunctor) (G := (q.app X).toFunctor) x
  have hΦ_fst : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (w : (TauCeti.Stack.twoFiberProduct t b).obj X),
      ((Φ.app X).toFunctor.obj w).fst = w.fst.snd.snd := by
    intro X w
    rw [hΦ_obj X w]
    let w1 : (TauCeti.Stack.twoFiberProduct b t).obj X :=
      (s1.app X).toFunctor.obj w
    let w2 : (TauCeti.Stack.twoFiberProduct (b ≫ d)
        (TauCeti.Stack.twoFiberProduct.fst r q)).obj X :=
      (p1.app X).toFunctor.obj w1
    let w3 : (TauCeti.Stack.twoFiberProduct ((b ≫ d) ≫ r) q).obj X :=
      (p2.app X).toFunctor.obj w2
    change ((s2.app X).toFunctor.obj w3).fst = w.fst.snd.snd
    rw [hs2_obj X w3]
    change w3.snd = w.fst.snd.snd
    rw [hp2_snd X w2]
    rw [hp1_snd X w1]
    dsimp only [w1]
    rw [hs1_obj X w]
  have hΦ_snd : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (w : (TauCeti.Stack.twoFiberProduct t b).obj X),
      ((Φ.app X).toFunctor.obj w).snd = w.snd := by
    intro X w
    rw [hΦ_obj X w]
    let w1 : (TauCeti.Stack.twoFiberProduct b t).obj X :=
      (s1.app X).toFunctor.obj w
    let w2 : (TauCeti.Stack.twoFiberProduct (b ≫ d)
        (TauCeti.Stack.twoFiberProduct.fst r q)).obj X :=
      (p1.app X).toFunctor.obj w1
    let w3 : (TauCeti.Stack.twoFiberProduct ((b ≫ d) ≫ r) q).obj X :=
      (p2.app X).toFunctor.obj w2
    change ((s2.app X).toFunctor.obj w3).snd = w.snd
    rw [hs2_obj X w3]
    change w3.fst = w.snd
    rw [hp2_fst X w2]
    rw [hp1_fst X w1]
    dsimp only [w1]
    rw [hs1_obj X w]
  have hΦ_iso : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (w : (TauCeti.Stack.twoFiberProduct t b).obj X),
      ((Φ.app X).toFunctor.obj w).iso =
        w.fst.snd.iso.symm ≪≫
          (r.app X).toFunctor.mapIso
            (w.fst.iso.symm ≪≫ (d.app X).toFunctor.mapIso w.iso) := by
    intro X w
    let w1 : (TauCeti.Stack.twoFiberProduct b t).obj X :=
      (s1.app X).toFunctor.obj w
    let w2 : (TauCeti.Stack.twoFiberProduct (b ≫ d)
        (TauCeti.Stack.twoFiberProduct.fst r q)).obj X :=
      (p1.app X).toFunctor.obj w1
    let w3 : (TauCeti.Stack.twoFiberProduct ((b ≫ d) ≫ r) q).obj X :=
      (p2.app X).toFunctor.obj w2
    let w4 : (TauCeti.Stack.twoFiberProduct q ((b ≫ d) ≫ r)).obj X :=
      (s2.app X).toFunctor.obj w3
    change w4.iso = _
    change w3.iso.symm = _
    have hw2iso : w2.iso =
        (d.app X).toFunctor.mapIso w.iso.symm ≪≫ w.fst.iso :=
      hp1_iso X w1
    have hw3iso : w3.iso =
        (r.app X).toFunctor.mapIso w2.iso ≪≫ w.fst.snd.iso :=
      hp2_iso X w2
    rw [hw3iso, CategoryTheory.Iso.trans_symm]
    rw [← CategoryTheory.Functor.mapIso_symm]
    rw [hw2iso, CategoryTheory.Iso.trans_symm]
    rw [← CategoryTheory.Functor.mapIso_symm]
    rw [CategoryTheory.Iso.symm_symm_eq]
  have hΦ : ∀ X, (Φ.app X).toFunctor.IsEquivalence := by
    intro X
    simp only [Φ, CategoryTheory.Pseudofunctor.StrongTrans.comp_app,
      CategoryTheory.Cat.Hom.comp_toFunctor]
    exact inferInstance
  obtain ⟨θ, hθiso, hθ⟩ := exists_spaceRep_iso_of_fibre_equiv Φ hΦ R L
  let eθ : R.space ≅ L.space := @asIso _ _ _ _ θ hθiso
  refine ⟨eθ, ?_, ?_⟩
  · ext β x
    change L.toBase.app β (θ.app β x) = R.toBase.app β x
    rw [hθ β x]
    let c : CategoryTheory.Limits.CategoricalPullback (q.app ⟨β⟩).toFunctor
        (((b ≫ d) ≫ r).app ⟨β⟩).toFunctor :=
      (Φ.app ⟨β⟩).toFunctor.obj (R.objOf x)
    change L.toBase.app β (L.pointOf c) = R.toBase.app β x
    rw [L.toBase_pointOf, R.toBase_app]
    exact congrArg
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) β)
      (hΦ_snd ⟨β⟩ (R.objOf x))
  · intro W z
    let X : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op W⟩
    change θ.app (op W) (R.pointOf z) = _
    rw [hθ (op W) (R.pointOf z)]
    let target : CategoryTheory.Limits.CategoricalPullback (q.app X).toFunctor
        (((b ≫ d) ≫ r).app X).toFunctor :=
      ⟨z.fst.snd.snd, z.snd,
        z.fst.snd.iso.symm ≪≫
          (r.app X).toFunctor.mapIso
            (z.fst.iso.symm ≪≫ (d.app X).toFunctor.mapIso z.iso)⟩
    apply (L.pointOf_eq_iff).2
    obtain ⟨e0⟩ := R.objOf_pointOf_iso z
    have hIso := hΦ_iso X z
    let e2 : (Φ.app X).toFunctor.obj z ≅ target :=
      CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        dsimp only [Iso.refl_hom]
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        simp only [Category.id_comp, Category.comp_id]
        exact congrArg CategoryTheory.Iso.hom hIso.symm)
    exact ⟨(Φ.app X).toFunctor.mapIso e0 ≪≫ e2⟩

end HodgeAtoms.Stack
