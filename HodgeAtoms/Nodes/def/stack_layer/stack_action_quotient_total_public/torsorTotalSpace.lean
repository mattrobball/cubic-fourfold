module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorPullbackFst_isModHom

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))









section Torsors

local notation "TorsorSlice" => quotientSlice G.X (Over.mk (𝟙 S))

open Pseudofunctor.CoGrothendieck QuotientStack


set_option backward.isDefEq.respectTransparency false in
/-- The total space of a torsor is a scheme with action. An arrow over `V ⟶ U` gives the
equivariant map on total spaces by following its fibre arrow with the pullback projection. -/
def torsorTotalSpace : Pseudofunctor.CoGrothendieck (TorsorSlice) ⥤ Mod (Over S) G.X where
  obj x :=
    let q : QuotientStackObj G.X (Over.mk (𝟙 S)) x.base := x.fiber
    { X := q.E, mod := q.act }
  map {x y} f := by
    let q : QuotientStackObj G.X (Over.mk (𝟙 S)) x.base := x.fiber
    let r : QuotientStackObj G.X (Over.mk (𝟙 S)) y.base := y.fiber
    let m : q ⟶ pullbackObj f.base r := f.fiber
    let source : Mod (Over S) G.X := { X := q.E, mod := q.act }
    let middle : Mod (Over S) G.X :=
      { X := (pullbackObj f.base r).E, mod := (pullbackObj f.base r).act }
    let target : Mod (Over S) G.X := { X := r.E, mod := r.act }
    let a : source ⟶ middle := { hom := m.u, isModHom := m.equivariant }
    let b : middle ⟶ target :=
      { hom := pullback.fst r.π f.base, isModHom := torsorPullbackFst_isModHom G r f.base }
    exact a ≫ b
  map_id x := by
    apply Mod.Hom.ext
    let q : QuotientStackObj G.X (Over.mk (𝟙 S)) x.base := x.fiber
    exact congrArg QuotientStackHom.u
      ((pullbackIdIso (G := G.X) (P := Over.mk (𝟙 S)) x.base).app q).inv_hom_id
  map_comp {x y z} f g := by
    apply Mod.Hom.ext
    let q : QuotientStackObj G.X (Over.mk (𝟙 S)) x.base := x.fiber
    let r : QuotientStackObj G.X (Over.mk (𝟙 S)) y.base := y.fiber
    let s : QuotientStackObj G.X (Over.mk (𝟙 S)) z.base := z.fiber
    let a : q ⟶ pullbackObj f.base r := f.fiber
    let b : r ⟶ pullbackObj g.base s := g.fiber
    change (a.u ≫ (pullbackHom f.base b).u ≫
      (pullbackLeftPullbackSndIso s.π g.base f.base).hom) ≫
        pullback.fst s.π (f.base ≫ g.base) =
      (a.u ≫ pullback.fst r.π f.base) ≫ b.u ≫ pullback.fst s.π g.base
    have h : (pullbackHom f.base b).u ≫
        pullback.fst (pullbackObj g.base s).π f.base =
        pullback.fst r.π f.base ≫ b.u := pullback.lift_fst _ _ _
    erw [Category.assoc, Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
      reassoc_of% h, Category.assoc]



end Torsors

end HodgeAtoms.Stack
