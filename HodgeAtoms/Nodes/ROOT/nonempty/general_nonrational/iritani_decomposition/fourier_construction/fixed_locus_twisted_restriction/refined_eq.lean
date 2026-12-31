module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.refined_square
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
theorem bigJFixed_refined_eq {X Y Z S W : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hS : IsDeligneMumford S) (hW : IsDeligneMumford W)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (u : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (f : S.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (g : S.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (α : f ≫ t ≅ g ≫ u) (r : W.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (F : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (G : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hf : F = r ≫ f) (hg : G = r ≫ g)
    (β : F ≫ t ≅ G ≫ u)
    (hβ : β ≪≫ (eqToIso (congrArg (· ≫ u) hg) ≪≫ (α_ r g u)) =
      (eqToIso (congrArg (· ≫ t) hf) ≪≫ (α_ r f t)) ≪≫ Bicategory.whiskerLeftIso r α)
    (L M : Mod[X])
    (x : (P(E[t,hX,hY])).obj L ≅ (P(E[t,hX,hY])).obj M)
    (y : (P(E[u,hX,hZ])).obj L ≅ (P(E[u,hX,hZ])).obj M) :
    let a := etaleModuleCompIso t f hX hY hS
    let b := etaleModuleCompIso u g hX hZ hS
    let c := etaleModuleCompIso t F hX hY hW
    let d := etaleModuleCompIso u G hX hZ hW
    let e := etaleModuleTwoIso α hX hS
    let k := etaleModuleTwoIso β hX hW
    let z := (c.app L ≪≫ (P(E[F,hY,hW])).mapIso x ≪≫ (c.app M).symm)
    let w := (d.app L ≪≫ (P(E[G,hZ,hW])).mapIso y ≪≫ (d.app M).symm)
    z ≪≫ k.app M = k.app L ≪≫ w →
      (P(E[r,hS,hW])).map ((a.app L ≪≫ (P(E[f,hY,hS])).mapIso x ≪≫ (a.app M).symm).hom ≫ e.hom.app M) =
      (P(E[r,hS,hW])).map (e.hom.app L ≫ (b.app L ≪≫ (P(E[g,hZ,hS])).mapIso y ≪≫ (b.app M).symm).hom) := by
  subst F
  subst G
  simp only [eqToIso_refl, Iso.refl_trans] at hβ
  exact bigJFixed_refined_square hX hY hZ hS hW t u f g α r β hβ L M x y
end HodgeAtoms
