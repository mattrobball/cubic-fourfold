module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
public section

set_option autoImplicit false

open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- A map on the underlying additive sheaves that transposes the evaluation
pairings on all smaller tests is automatically linear on the slice. -/
theorem overMapDualLinear
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {U V : C} (j : V ⟶ U) (T : Sheaf J CommRingCat.{w})
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over V) AddCommGrpCat.{w}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf (T.over U)))
    (N : SheafOfModules.{w} (ringCatSheaf (T.over V)))
    (μ : (SheafOfModules.overMap (ringCatSheaf T) j).obj M ⟶ N)
    (l : (SheafOfModules.toSheaf _).obj (SheafOfModules.dual N) ⟶
      (J.overMapPullback AddCommGrpCat.{w} j).obj
        ((SheafOfModules.toSheaf _).obj (SheafOfModules.dual M)))
    (h : ∀ (B : Over V) (x : (SheafOfModules.dual N).val.obj (op B))
      (z : M.val.obj (op ((Over.map j).obj B))),
      evaluateSheafDualSection (T.over U) M ((Over.map j).obj B) z (l.hom.app (op B) x) =
        evaluateSheafDualSection (T.over V) N B (μ.val.app (op B) z) x) :
    ∃ t : SheafOfModules.dual N ⟶
        (SheafOfModules.overMap (ringCatSheaf T) j).obj (SheafOfModules.dual M),
      (SheafOfModules.toSheaf _).map t = l := by
  refine ⟨⟨PresheafOfModules.homMk l.hom ?_⟩, rfl⟩
  rintro ⟨B⟩ a x
  apply evaluateSheafDualSection_ext (M := M) (W := (Over.map j).obj B)
  have test (A : Over V) (i : A ⟶ B) (s : M.val.obj (op ((Over.map j).obj A))) :
      evaluateSheafDualSection (T.over U) M ((Over.map j).obj A) s
          ((SheafOfModules.dual M).val.map ((Over.map j).map i).op (l.hom.app (op B) (a • x))) =
      evaluateSheafDualSection (T.over U) M ((Over.map j).obj A) s
          ((SheafOfModules.dual M).val.map ((Over.map j).map i).op ((show (ringCatSheaf (T.over U)).obj.obj (op ((Over.map j).obj B)) from a) •
            (show (SheafOfModules.dual M).val.obj (op ((Over.map j).obj B)) from l.hom.app (op B) x))) := by
    have hn (y : (SheafOfModules.dual N).val.obj (op B)) :
        (SheafOfModules.dual M).val.map ((Over.map j).map i).op (l.hom.app (op B) y) =
          l.hom.app (op A) ((SheafOfModules.dual N).val.map i.op y) :=
      ConcreteCategory.congr_hom (l.hom.naturality i.op).symm y
    rw [hn, h, PresheafOfModules.map_smul, evaluateSheafDualSection_smul,
      PresheafOfModules.map_smul, evaluateSheafDualSection_smul, hn, h]
    rfl
  intro W k s
  have aux (Y : C) (u : Y ⟶ B.left) (p : Y ⟶ U)
      (hp : (u ≫ B.hom) ≫ j = p) (v : Over.mk p ⟶ (Over.map j).obj B)
      (hv : v.left = u) (z : M.val.obj (op (Over.mk p))) :
      evaluateSheafDualSection (T.over U) M (Over.mk p) z
          ((SheafOfModules.dual M).val.map v.op (l.hom.app (op B) (a • x))) =
      evaluateSheafDualSection (T.over U) M (Over.mk p) z
          ((SheafOfModules.dual M).val.map v.op
            ((show (ringCatSheaf (T.over U)).obj.obj (op ((Over.map j).obj B)) from a) •
            (show (SheafOfModules.dual M).val.obj (op ((Over.map j).obj B)) from l.hom.app (op B) x))) := by
    subst p
    have e : v = (Over.map j).map (Over.homMk u rfl : Over.mk (u ≫ B.hom) ⟶ B) :=
      Over.OverMorphism.ext hv
    rw [e]
    exact test (Over.mk (u ≫ B.hom)) (Over.homMk u rfl) z
  exact aux W.left k.left W.hom (by rw [Category.assoc]; exact Over.w k) k rfl s

end HodgeAtoms.Stack
