module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.vertical_gluing
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components

public section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Choose a representative in a prescribed fibre of a total equivalence.
Transport the first representative along the inverse base of the required
comparison, so the residual gluing arrow is vertical. -/
theorem chartLiftOverPoint {C A B : Type*} [Category* C] [Category* A] [Category* B]
    {Q H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} [∀ U, IsGroupoid (H.obj U)] (q : Q ⟶ H)
    (a : Q.CoGrothendieck ⥤ A) [a.IsEquivalence] (P : A ⥤ B)
    (j : H.CoGrothendieck ⥤ B) [j.Full] [j.Faithful]
    (u : Pseudofunctor.CoGrothendieck.map q ⋙ j ≅ a ⋙ P)
    (X : A) (c : C) (y : H.obj ⟨op c⟩) (e : P.obj X ≅ j.obj ⟨c, y⟩) :
    ∃ (r : Q.obj ⟨op c⟩) (s : X ≅ a.obj ⟨c, r⟩) (ξ : (q.app ⟨op c⟩).toFunctor.obj r ≅ y),
      P.map s.hom ≫ u.inv.app ⟨c, r⟩ ≫
        j.map ((Pseudofunctor.CoGrothendieck.ι H c).map ξ.hom) = e.hom := by
  let M := Pseudofunctor.CoGrothendieck.map q
  let T := a.objPreimage X
  let f : X ≅ a.obj T := (a.objObjPreimageIso X).symm
  let g : M.obj T ≅ ⟨c, y⟩ :=
    j.preimageIso (u.app T ≪≫ P.mapIso f.symm ≪≫ e)
  let r := (Q.map g.inv.base.op.toLoc).toFunctor.obj T.fiber
  let k : (⟨c, r⟩ : Q.CoGrothendieck) ⟶ T := ⟨g.inv.base, 𝟙 _⟩
  have hk : IsIso k.base :=
    inferInstanceAs (IsIso ((Pseudofunctor.CoGrothendieck.forget H).map g.inv))
  have hk' : IsIso k.fiber := inferInstanceAs (IsIso (𝟙 r))
  have hk'' : IsIso k := coGrothendieck_hom_isIso_of_components k
  let s := f ≪≫ a.mapIso (asIso k).symm
  let l : P.obj X ≅ j.obj (M.obj ⟨c, r⟩) := P.mapIso s ≪≫ (u.app ⟨c, r⟩).symm
  have hm : j.preimage (l.inv ≫ e.hom ≫ 𝟙 _) = M.map k ≫ g.hom := by
    apply j.map_injective
    rw [j.map_preimage, Category.comp_id, j.map_comp]
    have hg : j.map g.hom = u.hom.app T ≫ P.map f.inv ≫ e.hom := j.map_preimage _
    have hu : j.map (M.map k) ≫ u.hom.app T =
        u.hom.app ⟨c, r⟩ ≫ P.map (a.map k) := u.hom.naturality k
    change (u.hom.app ⟨c, r⟩ ≫ P.map (a.map k ≫ f.inv)) ≫ e.hom = _
    rw [hg, ← Category.assoc (j.map (M.map k)), hu, P.map_comp]
    simp only [Category.assoc]
  have hv : (j.preimage (l.inv ≫ e.hom ≫ 𝟙 _)).base = 𝟙 c := by
    rw [hm]
    exact congrArg Pseudofunctor.CoGrothendieck.Hom.base g.inv_hom_id
  obtain ⟨ξ, hξ⟩ := chartVerticalGluing H j c ((q.app ⟨op c⟩).toFunctor.obj r)
    y l (Iso.refl _) e hv
  refine ⟨r, s, ξ, ?_⟩
  change (P.map s.hom ≫ u.inv.app ⟨c, r⟩) ≫ _ ≫ 𝟙 _ = _ at hξ
  rw [Category.comp_id, Category.assoc] at hξ
  exact hξ

end HodgeAtoms.Stack
