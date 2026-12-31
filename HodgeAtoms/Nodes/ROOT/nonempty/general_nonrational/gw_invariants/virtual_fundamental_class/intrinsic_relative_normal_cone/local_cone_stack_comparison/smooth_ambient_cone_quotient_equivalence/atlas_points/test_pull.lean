module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlasTNat

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Cones CategoricalPullback
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry MonObj

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- The inverse pullback comparison for `tNat`: applying the pullback along `f` to the inverse
of `tNat` at `u` and then the inverse naturality isomorphism of `t` at `f` at `u` equals the
inverse composition comparison at `z₀` followed by the inverse of `tNat` at `f ≫ u`. -/
lemma tNat_pull_inv (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T) (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    {b b' : Scheme.{0}} (u : b ⟶ T) (f : b' ⟶ b) :
    (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (tNat S t z₀ hz₀ u).inv ≫
      (t.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨u⟩⟩ =
    (S.Z.X.toSchPseudofunctor.mapComp u.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀ ≫
      (tNat S t z₀ hz₀ (f ≫ u)).inv := by
  have hmapComp' :
      S.Z.X.toSchPseudofunctor.mapComp' u.op.toLoc f.op.toLoc (f ≫ u).op.toLoc rfl =
        S.Z.X.toSchPseudofunctor.mapComp u.op.toLoc f.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp (F := S.Z.X.toSchPseudofunctor)
      (f := u.op.toLoc) (g := f.op.toLoc)
  have hcomp'_eq :
      (SliceExtension.pullCompComponent (F := S.Q₀) u f z₀).hom =
        (S.Z.X.toSchPseudofunctor.mapComp' u.op.toLoc f.op.toLoc (f ≫ u).op.toLoc rfl).hom.toNatTrans.app z₀ :=
    pullCompComponent_eq_mapComp' (F := S.Q₀) u f z₀
  have hcomp_hom :
      (SliceExtension.pullCompComponent (F := S.Q₀) u f z₀).hom =
        (S.Z.X.toSchPseudofunctor.mapComp u.op.toLoc f.op.toLoc).hom.toNatTrans.app z₀ := by
    rw [hcomp'_eq, hmapComp']
  have hcomp_inv :
      (SliceExtension.pullCompComponent (F := S.Q₀) u f z₀).inv =
        (S.Z.X.toSchPseudofunctor.mapComp u.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀ := by
    have h : SliceExtension.pullCompComponent (F := S.Q₀) u f z₀ =
        (Cat.Hom.toNatIso (S.Z.X.toSchPseudofunctor.mapComp u.op.toLoc f.op.toLoc)).app z₀ :=
      Iso.ext hcomp_hom
    exact congrArg Iso.inv h
  have hmap_apply_hom :
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (tNat S t z₀ hz₀ u).hom =
        (SliceExtension.pull (F := S.Q₀) f).map (tNat S t z₀ hz₀ u).hom := by
    change (((StackOver.ofSlice S.Q₀ S.Q₀_isGroupoid S.Q₀_isStack).X.toSchPseudofunctor.map
        f.op.toLoc).toFunctor.map (tNat S t z₀ hz₀ u).hom) =
      (SliceExtension.pull (F := S.Q₀) f).map (tNat S t z₀ hz₀ u).hom
    rfl
  have hnat' :
      (t.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨u⟩⟩ ≫
          (tNat S t z₀ hz₀ (f ≫ u)).hom =
        (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (tNat S t z₀ hz₀ u).hom ≫
          (S.Z.X.toSchPseudofunctor.mapComp u.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀ := by
    rw [tNat_naturality_inv_pull S t z₀ hz₀ u f, ← hmap_apply_hom, hcomp_inv]
  have hleft :
      ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (tNat S t z₀ hz₀ u).inv ≫
        (t.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨u⟩⟩) ≫
        (tNat S t z₀ hz₀ (f ≫ u)).hom =
      (S.Z.X.toSchPseudofunctor.mapComp u.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀ := by
    rw [Category.assoc, hnat']
    exact Iso.inv_hom_id_map_assoc (tNat S t z₀ hz₀ u)
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor
      ((S.Z.X.toSchPseudofunctor.mapComp u.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀)
  calc
    (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (tNat S t z₀ hz₀ u).inv ≫
        (t.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨u⟩⟩
        = ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (tNat S t z₀ hz₀ u).inv ≫
            (t.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨u⟩⟩) ≫ 𝟙 _ :=
            (Category.comp_id _).symm
    _ = ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (tNat S t z₀ hz₀ u).inv ≫
            (t.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨u⟩⟩) ≫
            ((tNat S t z₀ hz₀ (f ≫ u)).hom ≫ (tNat S t z₀ hz₀ (f ≫ u)).inv) := by
            rw [Iso.hom_inv_id]
    _ = (((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (tNat S t z₀ hz₀ u).inv ≫
            (t.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨u⟩⟩) ≫
            (tNat S t z₀ hz₀ (f ≫ u)).hom) ≫ (tNat S t z₀ hz₀ (f ≫ u)).inv :=
            (Category.assoc _ _ _).symm
    _ = (S.Z.X.toSchPseudofunctor.mapComp u.op.toLoc f.op.toLoc).inv.toNatTrans.app z₀ ≫
            (tNat S t z₀ hz₀ (f ≫ u)).inv := by
            rw [hleft]

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
