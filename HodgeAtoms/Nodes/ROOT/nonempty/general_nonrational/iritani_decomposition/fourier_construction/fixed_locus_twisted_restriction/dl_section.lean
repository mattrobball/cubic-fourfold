module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_point_cell
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St" => StackInGroupoids.toSchPseudofunctor
set_option quotPrecheck false in
local notation "Base" S:arg => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)

/-- The point section of a group action lifts the absolute structure
map to a square over the group product of the base. -/
theorem bigJFixed_dl_section {S : Scheme.{0}} {G : Over S} [GrpObj G]
    (M : StackOver S) {act : DmStackGroupAction (G := G) M.X M.toBase}
    {actS : DmStackGroupAction (G := G) (Base S).X (Base S).toBase}
    (m : EquivariantDmStackMorphism M.X (Base S).X M.toBase (Base S).toBase M.toBase act actS)
    (t : Over.mk (𝟙 S) ⟶ G)
    (σ : St M.X ⟶ St (groupSchemeActionProduct G M).X)
    (ep : σ ≫ groupSchemeActionProjectionPseudofunctor G M ≅ 𝟙 _)
    (ht : σ.vcomp (actFst (G := G) M.toBase) = M.toBase.vcomp (schemeStackMap t.left)) :
    ∃ (i : St (schemeStack S) ⟶ St (groupSchemeActionProduct G (Base S)).X),
      Nonempty (i ≫ groupSchemeActionProjectionPseudofunctor G (Base S) ≅ 𝟙 (St (schemeStack S))) ∧
      Nonempty (σ ≫ m.onProduct ≅ M.toBase ≫ i) := by
  let P := groupSchemeActionProjectionPseudofunctor G M
  let R := groupSchemeActionProjectionPseudofunctor G (Base S)
  have hf : (σ.vcomp m.onProduct).vcomp (actFst (G := G) (Base S).toBase) =
      M.toBase.vcomp ((Base S).toBase.vcomp (schemeStackMap t.left)) := by
    refine (Category.assoc (obj := StackInGroupoids.{0}) σ m.onProduct
      (actFst (G := G) (Base S).toBase)).trans ?_
    refine (congrArg (fun k => σ.vcomp k) m.onProduct_fst).trans (ht.trans ?_)
    exact congrArg (fun k => M.toBase.vcomp k)
      (Category.id_comp (obj := StackInGroupoids.{0}) (schemeStackMap t.left)).symm
  have e := bigJFixed_point_section (Base S) G t
  let i := e.choose
  have hi := e.choose_spec.1
  have hi' := e.choose_spec.2
  let β : (i ≫ R : St (schemeStack S) ⟶ St (schemeStack S)) ≅ 𝟙 _ :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St (schemeStack S))
      (G := St (schemeStack S))) _ _ hi
  let cp : (P ≫ M.toBase : St (groupSchemeActionProduct G M).X ⟶ St (schemeStack S)) ≅
      m.onProduct ≫ R :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St (groupSchemeActionProduct G M).X)
      (G := St (schemeStack S))) _ _ m.onProduct_snd.symm
  have hg := hf.trans ((congrArg (fun k => M.toBase.vcomp k) hi'.symm).trans
    (Category.assoc (obj := StackInGroupoids.{0}) M.toBase i (actFst (G := G) (Base S).toBase)).symm)
  let v := Pseudofunctor.StrongTrans.associator σ m.onProduct R ≪≫
    whiskerLeftIso (B := SchPseudofunctor.{0}) σ cp.symm ≪≫
    (Pseudofunctor.StrongTrans.associator σ P M.toBase).symm ≪≫
    whiskerRightIso (B := SchPseudofunctor.{0}) ep M.toBase ≪≫
    leftUnitor (B := SchPseudofunctor.{0}) M.toBase ≪≫
    (rightUnitor (B := SchPseudofunctor.{0}) M.toBase).symm ≪≫
    whiskerLeftIso (B := SchPseudofunctor.{0}) M.toBase β.symm ≪≫
    (Pseudofunctor.StrongTrans.associator M.toBase i R).symm
  exact ⟨i, ⟨β⟩, ⟨(exists_actionProductCell G (Base S) (σ.vcomp m.onProduct)
    (M.toBase.vcomp i) hg v).choose⟩⟩
end HodgeAtoms.Stack
