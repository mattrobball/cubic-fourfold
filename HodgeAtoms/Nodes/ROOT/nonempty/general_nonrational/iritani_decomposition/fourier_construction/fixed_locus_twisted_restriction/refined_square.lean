module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_change
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m

/-- A compatible comparison over the refined square implies that the
pullbacks of the two original overlap maps coincide. -/
theorem bigJFixed_refined_square {X Y Z S W : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hS : IsDeligneMumford S) (hW : IsDeligneMumford W)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (u : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (f : S.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (g : S.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (α : f ≫ t ≅ g ≫ u) (r : W.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (β : (r ≫ f) ≫ t ≅ (r ≫ g) ≫ u)
    (hβ : β ≪≫ (α_ r g u) = (α_ r f t) ≪≫ Bicategory.whiskerLeftIso r α)
    (L M : Mod[X])
    (x : (P(E[t,hX,hY])).obj L ≅ (P(E[t,hX,hY])).obj M)
    (y : (P(E[u,hX,hZ])).obj L ≅ (P(E[u,hX,hZ])).obj M) :
    let a := etaleModuleCompIso t f hX hY hS
    let b := etaleModuleCompIso u g hX hZ hS
    let c := etaleModuleCompIso t (r ≫ f) hX hY hW
    let d := etaleModuleCompIso u (r ≫ g) hX hZ hW
    let e := etaleModuleTwoIso α hX hS
    let k := etaleModuleTwoIso β hX hW
    let z := (c.app L ≪≫ (P(E[r ≫ f,hY,hW])).mapIso x ≪≫ (c.app M).symm)
    let w := (d.app L ≪≫ (P(E[r ≫ g,hZ,hW])).mapIso y ≪≫ (d.app M).symm)
    z ≪≫ k.app M = k.app L ≪≫ w →
      (P(E[r,hS,hW])).map ((a.app L ≪≫ (P(E[f,hY,hS])).mapIso x ≪≫ (a.app M).symm).hom ≫ e.hom.app M) =
      (P(E[r,hS,hW])).map (e.hom.app L ≫ (b.app L ≪≫ (P(E[g,hZ,hS])).mapIso y ≪≫ (b.app M).symm).hom) := by
  intro a b c d e k z w h
  let i := etaleModuleTwoIso (α_ r f t) hX hW ≪≫ etaleModuleCompIso (f ≫ t) r hX hS hW
  have hx := bigJFixed_chart_change hX hY hS hW t f r L M x
  have hy := bigJFixed_chart_change hX hZ hS hW u g r L M y
  have hL := bigJFixed_cell_change hX hS hW α r β _ _ hβ L
  have hM := bigJFixed_cell_change hX hS hW α r β _ _ hβ M
  have he := congrArg Iso.hom h
  change z.hom ≫ k.hom.app M = k.hom.app L ≫ w.hom at he
  apply (cancel_epi (i.hom.app L)).mp
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  dsimp only at hx hy hL hM
  let j := etaleModuleTwoIso (α_ r g u) hX hW ≪≫ etaleModuleCompIso (g ≫ u) r hX hS hW
  let R := modulePullback.{1} Oet[S] Oet[W] E[r,hS,hW]
  refine ((reassoc_of% hx) (R.map (e.hom.app M))).symm.trans ?_
  refine (congrArg (z.hom ≫ ·) hM.symm).trans ?_
  refine ((reassoc_of% he) (j.hom.app M)).trans ?_
  refine (congrArg (k.hom.app L ≫ ·) hy).trans ?_
  exact (reassoc_of% hL) (R.map (b.app L ≪≫ (P(E[g,hZ,hS])).mapIso y ≪≫ (b.app M).symm).hom)
end HodgeAtoms
