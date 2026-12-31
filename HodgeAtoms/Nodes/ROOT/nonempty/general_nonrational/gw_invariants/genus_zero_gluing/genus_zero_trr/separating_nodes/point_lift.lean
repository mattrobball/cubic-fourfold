module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.scheme_map
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app

/-! # Points of stacks given by objects over a field -/

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x

/-- Objects over a field with isomorphic images in a stack have the same image on points. -/
theorem stackPointsMap_mk_eq_of_iso {X X' Z : StackInGroupoids.{0}} {W : Scheme.{0}} (hW : IsSpecOfField W)
    (f : StackInGroupoids.Hom X Z) (f' : StackInGroupoids.Hom X' Z) (a : X.toSchPseudofunctor.obj ⟨op W⟩)
    (a' : X'.toSchPseudofunctor.obj ⟨op W⟩) (t : Nonempty (val(f,W,a) ≅ val(f',W,a'))) :
    stackPointsMap f (StackPoints.mk ⟨W, hW, a⟩) = stackPointsMap f' (StackPoints.mk ⟨W, hW, a'⟩) := by
  obtain ⟨t⟩ := t
  exact (stackPointsMap_mk f _ hW a).trans ((StackPoints.mk_eq_of_pullback_iso hW hW hW (𝟙 _) (𝟙 _)
    ((Z.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.mapIso t)).trans (stackPointsMap_mk f' _ hW a').symm)

/-- The points of an object over a field are the point that the object represents. -/
theorem StackPoints.ofObj_eq_mk {X : StackInGroupoids.{0}} {W : Scheme.{0}} (hW : IsSpecOfField W)
    (n : X.toSchPseudofunctor.obj ⟨op W⟩) (t : W) : StackPoints.ofObj n t = StackPoints.mk ⟨W, hW, n⟩ :=
  (StackPoints.ofObj_eq_quot_mk n t).trans (StackPoints.mk_eq_of_pullback_iso _ hW ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩
    (𝟙 _) (W.fromSpecResidueField t) ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).app _))

/-- **A map from a scheme lifts if its object lifts.** Let `f : S ⟶ U` be a map of stacks over a base and `μ` a map from a
scheme `W` over the base to `U`. If the object that `μ` defines is isomorphic to the image of an object of `S`, then `μ` lifts
to `S`. -/
theorem exists_schemeOverStack_lift {B W : Scheme.{0}} {S U : StackOver B} (f : StackOver.Hom S U) {k : W ⟶ B}
    (μ : StackOver.Hom (schemeOverStack (Over.mk k)) U) (y : S.X.toSchPseudofunctor.obj ⟨op W⟩)
    (q : Nonempty (val(f.left,W,y) ≅ val(μ.left,W,(⟨⟨𝟙 W⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩)))) :
    ∃ w : StackOver.Hom (schemeOverStack (Over.mk k)) S,
      Nonempty (@Iso (StackInGroupoids.toSchPseudofunctor (StackOver.X (schemeOverStack (Over.mk k))) ⟶
        StackInGroupoids.toSchPseudofunctor (StackOver.X U)) Pseudofunctor.StrongTrans.homCategory
          (w.left.vcomp f.left) μ.left) := by
  obtain ⟨q⟩ := q
  let o : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ := ⟨⟨𝟙 W⟩⟩
  have hk : S.str y = k := by
    have h₁ := StackOver.Hom.str_app f W y
    have h₂ := StackOver.Hom.str_app μ W o
    have h₃ : U.str val(f.left,W,y) = U.str val(μ.left,W,o) :=
      congrArg (pt (yoneda.obj B)) (eq_of_hom_schemeFibre ((U.toBase.app ⟨op W⟩).toFunctor.map q.hom))
    exact h₁.symm.trans (h₃.trans (h₂.trans (Category.id_comp k)))
  obtain ⟨w, ⟨v⟩⟩ := exists_schemeOverStack_hom_of_str y k hk
  obtain ⟨c, -⟩ := exists_cell_of_value_id (w.left.vcomp f.left) μ.left
    ((f.left.app ⟨op W⟩).toFunctor.mapIso v ≪≫ q)
  exact ⟨w, ⟨c⟩⟩

end HodgeAtoms.Stack
