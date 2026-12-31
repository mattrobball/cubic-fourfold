module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps

public noncomputable section

open CategoryTheory Bicategory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
open TauCeti.Stack.twoFiberProduct in
/-- The curve of a composite presentation is the pullback of the original
curve. The comparison uses the indicated pasting cell on both projections. -/
theorem forgettingCurvePullback
    {T D M B C : SchPseudofunctor.{0}} (d : T ⟶ D) (r : D ⟶ B)
    (g : T ⟶ M) (p : M ⟶ B) (q : C ⟶ B) (e : g ≫ p ≅ d ≫ r)
    (hU : IsGroupoidValued (TauCeti.Stack.twoFiberProduct p q))
    (hM : IsGroupoidValued M) (hT : IsGroupoidValued T) :
    let π := fst p q
    let u := snd p q
    let z := fst r q
    let a := snd r q
    let t := fst d z
    let l := snd d z
    let φ := (α_ t g p) ≪≫ whiskerLeftIso t e ≪≫ pullbackRightPullbackFstSquareIso r q d
    let k := lift p q (t ≫ g) (l ≫ a) φ
    let w := liftCompSnd p q (t ≫ g) (l ≫ a) φ
    ∃ sq : TwoCartesianSquareAt π g k t,
      cartesianSquareCell sq = liftCompFst p q (t ≫ g) (l ≫ a) φ ∧
      whiskerRightIso (cartesianSquareCell sq) p ≪≫
        ((α_ t g p) ≪≫ whiskerLeftIso t e ≪≫ (α_ t d r).symm ≪≫
          whiskerRightIso (iso d z) r ≪≫ (α_ l z r)) =
      ((α_ k π p) ≪≫ whiskerLeftIso k (iso p q) ≪≫ (α_ k u q).symm ≪≫
        whiskerRightIso w q ≪≫ (α_ l a q)) ≪≫ whiskerLeftIso l (iso r q).symm := by
  intro π u z a t l φ k w
  let α := liftCompFst p q (t ≫ g) (l ≫ a) φ
  let Q : TwoCartesianSquare π g :=
    ⟨hU, hM, hT, TauCeti.Stack.twoFiberProduct d z, k, t, α, by
      intro b
      let X : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨b⟩
      let L := lift π g k t α
      let J := lift (g ≫ p) q (fst (d ≫ r) q) (snd (d ≫ r) q)
        (whiskerLeftIso (fst (d ≫ r) q) e ≪≫ iso (d ≫ r) q ≪≫
          whiskerLeftIso (snd (d ≫ r) q) (Iso.refl q).symm)
      let H := (pullbackRightPullbackFst r q d).app X |>.toFunctor
      let G := (TauCeti.Stack.twoFiberProduct.swap π g).app X |>.toFunctor
      let P := (pullbackRightPullbackFst p q g).app X |>.toFunctor
      let F := (L.app X).toFunctor
      have hJ : (J.app X).toFunctor.IsEquivalence :=
        twoFiberProduct_lift_app_isEquivalence_of_iso e (Iso.refl q) X
      have he : H ⋙ (J.app X).toFunctor ≅ F ⋙ G ⋙ P := by
        refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
        · let x' := x.fst
          let m := (e.hom.as.app X).toNatTrans.app x'
          let n := ((pullbackRightPullbackFstSquareIso r q d).hom.as.app X).toNatTrans.app x
          change (p.app X).toFunctor.map ((g.app X).toFunctor.map (𝟙 x')) ≫
            (𝟙 _ ≫ (p.app X).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ (𝟙 _ ≫ m ≫ n) ≫ 𝟙 _) =
            (m ≫ n ≫ 𝟙 _) ≫ (q.app X).toFunctor.map (𝟙 _)
          simp only [Category.id_comp, Category.comp_id, Category.assoc]
          have h₁ := (g.app X).toFunctor.map_id x'
          have h₂ := (p.app X).toFunctor.map_id ((g.app X).toFunctor.obj x')
          have h₃ := (q.app X).toFunctor.map_id x.snd.snd
          exact (congrArg (fun a => (p.app X).toFunctor.map a ≫ (p.app X).toFunctor.map (𝟙 _) ≫ m ≫ n) h₁).trans
            ((congrArg (fun a => a ≫ a ≫ m ≫ n) h₂).trans
              ((by simp only [Category.id_comp, Category.comp_id] : 𝟙 _ ≫ 𝟙 _ ≫ m ≫ n = m ≫ n ≫ 𝟙 _).trans
                (congrArg (fun a => m ≫ n ≫ a) h₃.symm)))
        · intro x y f
          exact CategoricalPullback.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm)
      have : (F ⋙ G ⋙ P).IsEquivalence := Functor.isEquivalence_of_iso he
      have hf := Functor.isEquivalence_of_comp_right F (G ⋙ P)
      have hc : Pseudofunctor.StrongTrans.isoApp α ⟨b⟩ =
          ⟨α.hom.as.app ⟨b⟩, α.inv.as.app ⟨b⟩,
            congrArg (fun m => m.as.app ⟨b⟩) α.hom_inv_id,
            congrArg (fun m => m.as.app ⟨b⟩) α.inv_hom_id⟩ :=
        Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom α ⟨b⟩)
      rw [hc]
      exact hf⟩
  let sq := TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl
  have ha : cartesianSquareCell sq = α :=
    (cartesianSquareCell_eq_comm sq).trans (TwoCartesianSquareAt.comm_mk_self Q rfl HEq.rfl HEq.rfl)
  refine ⟨sq, ha, ?_⟩
  rw [ha]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, k, whiskerLeftIso_hom,
    whiskerLeft_lift_iso_hom, Category.assoc]
  simp [φ, pullbackRightPullbackFstSquareIso, α, w]
  rfl

end HodgeAtoms.Stack
