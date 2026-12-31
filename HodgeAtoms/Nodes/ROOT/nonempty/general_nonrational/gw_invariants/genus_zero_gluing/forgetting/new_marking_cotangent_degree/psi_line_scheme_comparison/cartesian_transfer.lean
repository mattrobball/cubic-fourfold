module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.lifted_cartesian
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.lifted_cell
import StacksFrontier.CategoryTheory.TwoFibreProduct.InducedFunctor
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- If a square of stacks in groupoids compares, after lifting morphisms to `Cat.{1, 1}`, via
fiberwise equivalences to a 2-fiber product `twoFiberProduct c p`, then the square is
2-Cartesian. -/
theorem isTwoCartesian_of_lifted_twoFiberProduct_equiv
    {A B C D : StackInGroupoids.{0}}
    (top : StackInGroupoids.Hom A B) (left : StackInGroupoids.Hom A C)
    (right : StackInGroupoids.Hom B D) (bottom : StackInGroupoids.Hom C D)
    {U M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (c : C.toSchPseudofunctor.comp catULift.{1} ⟶ M)
    (p : U ⟶ M)
    (eU : U ⟶ B.toSchPseudofunctor.comp catULift.{1})
    (heU : ∀ T : Scheme.{0}, (eU.app ⟨op T⟩).toFunctor.IsEquivalence)
    (cM : M ⟶ D.toSchPseudofunctor.comp catULift.{1})
    (hcM : ∀ T : Scheme.{0}, (cM.app ⟨op T⟩).toFunctor.IsEquivalence)
    (equiv : TauCeti.Stack.twoFiberProduct.{0, 1} c p ⟶
      A.toSchPseudofunctor.comp catULift.{1})
    (hequiv : ∀ T : Scheme.{0}, (equiv.app ⟨op T⟩).toFunctor.IsEquivalence)
    (e_fst : equiv ≫ liftStrongTrans.{1} left ≅ TauCeti.Stack.twoFiberProduct.fst c p)
    (e_snd : equiv ≫ liftStrongTrans.{1} top ≅ TauCeti.Stack.twoFiberProduct.snd c p ≫ eU)
    (e_right : p ≫ cM ≅ eU ≫ liftStrongTrans.{1} right)
    (e_bottom : c ≫ cM ≅ liftStrongTrans.{1} bottom) :
    IsTwoCartesian top left right bottom := by
  let Q := TauCeti.Stack.twoFiberProduct.{0, 1} c p
  have : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ, (equiv.app a).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => hequiv T
  let E := equiv.equivalenceOfIsEquivalence
  let θ : equiv ≫ (liftStrongTrans.{1} top ≫ liftStrongTrans.{1} right) ≅
      equiv ≫ (liftStrongTrans.{1} left ≫ liftStrongTrans.{1} bottom) :=
    (α_ equiv (liftStrongTrans.{1} top) (liftStrongTrans.{1} right)).symm ≪≫
      Bicategory.whiskerRightIso e_snd (liftStrongTrans.{1} right) ≪≫
      α_ (TauCeti.Stack.twoFiberProduct.snd c p) eU (liftStrongTrans.{1} right) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd c p) e_right.symm ≪≫
      (α_ (TauCeti.Stack.twoFiberProduct.snd c p) p cM).symm ≪≫
      Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso c p).symm cM ≪≫
      α_ (TauCeti.Stack.twoFiberProduct.fst c p) c cM ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst c p) e_bottom ≪≫
      Bicategory.whiskerRightIso e_fst.symm (liftStrongTrans.{1} bottom) ≪≫
      α_ equiv (liftStrongTrans.{1} left) (liftStrongTrans.{1} bottom)
  obtain ⟨comm_lift, hcomm⟩ := whiskerLeftIso_preimage E
    (liftStrongTrans.{1} top ≫ liftStrongTrans.{1} right)
    (liftStrongTrans.{1} left ≫ liftStrongTrans.{1} bottom) θ
  refine isTwoCartesian_of_lifted_cell top left right bottom comm_lift ?_
  intro b
  let Φ_lift : (A.toSchPseudofunctor.comp catULift.{1}).obj ⟨b⟩ ⥤
      CategoricalPullback ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor
        ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor
      ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor
      ((A.toSchPseudofunctor.comp catULift.{1}).obj ⟨b⟩)).obj
      { fst := ((liftStrongTrans.{1} top).app ⟨b⟩).toFunctor
        snd := ((liftStrongTrans.{1} left).app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm_lift ⟨b⟩) }
  have : (eU.app ⟨b⟩).toFunctor.IsEquivalence := heU b.unop
  have : (cM.app ⟨b⟩).toFunctor.IsEquivalence := hcM b.unop
  have : (equiv.app ⟨b⟩).toFunctor.IsEquivalence := hequiv b.unop
  let mapPB : CategoricalPullback (p.app ⟨b⟩).toFunctor (c.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor
        ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.map
      (p.app ⟨b⟩).toFunctor (c.app ⟨b⟩).toFunctor
      (eU.app ⟨b⟩).toFunctor (𝟭 _) (cM.app ⟨b⟩).toFunctor
      ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor
      ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_bottom ⟨b⟩)).symm
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_right ⟨b⟩))
  have : mapPB.IsEquivalence :=
    Stacks.CategoryTheory.induced_isEquivalence_of_isEquivalence
      (F := ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor)
      (G := ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor)
      (H := (p.app ⟨b⟩).toFunctor) (I := (c.app ⟨b⟩).toFunctor)
      (eU.app ⟨b⟩).toFunctor (𝟭 _) (cM.app ⟨b⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_bottom ⟨b⟩)).symm
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_right ⟨b⟩))
  let sw : Q.obj ⟨b⟩ ⥤ CategoricalPullback (p.app ⟨b⟩).toFunctor (c.app ⟨b⟩).toFunctor :=
    { obj := fun x => ⟨x.snd, x.fst, x.iso.symm⟩
      map := fun f => ⟨f.snd, f.fst, f.w'⟩ }
  have hsw : sw.IsEquivalence := by
    have hs : CategoricalPullback.swap (c.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor = sw :=
      Functor.hext (fun x => CategoricalPullback.swap_obj _ _ x)
        (fun _ _ f => CategoricalPullback.swap_map_heq _ _ f)
    rw [← hs]
    exact CategoricalPullback.isEquivalence_swap _ _
  let natIso : (equiv.app ⟨b⟩).toFunctor ⋙ Φ_lift ≅ sw ⋙ mapPB :=
    NatIso.ofComponents (fun x =>
      CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_snd ⟨b⟩)).app x)
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_fst ⟨b⟩)).app x) (by
          have hθx : (comm_lift.hom.as.app ⟨b⟩).toNatTrans.app ((equiv.app ⟨b⟩).toFunctor.obj x) =
              (θ.hom.as.app ⟨b⟩).toNatTrans.app x :=
            congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) hcomm
          change ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor.map
              ((Pseudofunctor.StrongTrans.isoApp e_snd ⟨b⟩).hom.toNatTrans.app x) ≫
              ((Pseudofunctor.StrongTrans.isoApp e_right ⟨b⟩).inv.toNatTrans.app x.snd ≫
                (cM.app ⟨b⟩).toFunctor.map x.iso.inv ≫
                (Pseudofunctor.StrongTrans.isoApp e_bottom ⟨b⟩).hom.toNatTrans.app x.fst) =
            (Pseudofunctor.StrongTrans.isoApp comm_lift ⟨b⟩).hom.toNatTrans.app
              ((equiv.app ⟨b⟩).toFunctor.obj x) ≫
              ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor.map
                ((Pseudofunctor.StrongTrans.isoApp e_fst ⟨b⟩).hom.toNatTrans.app x)
          simp only [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv, hθx]
          have hinv : (e_fst.inv.as.app ⟨b⟩).toNatTrans.app x ≫
              (e_fst.hom.as.app ⟨b⟩).toNatTrans.app x = 𝟙 _ :=
            congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) e_fst.inv_hom_id
          simp [θ, Category.assoc]
          erw [← CategoryTheory.Functor.map_comp, hinv, CategoryTheory.Functor.map_id,
            Category.comp_id]
          rfl))
      (fun {x y} f => by
        apply CategoricalPullback.Hom.ext
        · exact (Pseudofunctor.StrongTrans.isoApp e_snd ⟨b⟩).hom.toNatTrans.naturality f
        · exact (Pseudofunctor.StrongTrans.isoApp e_fst ⟨b⟩).hom.toNatTrans.naturality f)
  have : ((equiv.app ⟨b⟩).toFunctor ⋙ Φ_lift).IsEquivalence :=
    Functor.isEquivalence_of_iso natIso.symm
  exact Functor.isEquivalence_of_comp_left (equiv.app ⟨b⟩).toFunctor Φ_lift

end HodgeAtoms.Stack
