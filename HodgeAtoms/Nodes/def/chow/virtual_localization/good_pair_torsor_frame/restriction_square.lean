module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.compose_coord_transport
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.comparison_equivariance

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    Pseudofunctor.StrongTrans.homCategory a b
local notation "P(" j "," hX "," hY ")" => dmStackDerivedPullback j hX hY
local notation "Q(" XX "," H "," j "," hX "," hY ")" =>
  @dmStackDerivedPullback (XX).X (groupSchemeActionProduct H XX).X j hX hY
    (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
local notation "pr(" H "," XX ")" => groupSchemeActionProjectionPseudofunctor H XX
local notation "fst(" H "," XX ")" => actFst (G := H) (XX).toBase
local notation "Res(" i "," ρ ";" XX "," Y ";" H "," G ";" a "," b ";" hX "," hY "," hXG "," hYG ";" K "," δ "," ε ")" =>
  @IsRestrictedActionGroupoidIso (Y).X (XX).X (groupSchemeActionProduct G Y).X
    (groupSchemeActionProduct H XX).X (schemeStack (G).left) (schemeStack (H).left) i ρ fst(H,XX) fst(G,Y) pr(H,XX) (a).smul pr(G,Y) (b).smul
    hX hY hXG hYG K δ ε

/-- The two ways to restrict descent around a square give equivariantly isomorphic
complexes if automorphisms of the composite action map are detected at the unit. -/
theorem isEquivariantDerivedHom_of_restriction_square
    {S : Scheme.{u}} {G H T : Over S} [GrpObj G] [GrpObj H] [GrpObj T]
    {X L F Z : StackOver S}
    (hX : IsDeligneMumford X.X) (hL : IsDeligneMumford L.X)
    (hF : IsDeligneMumford F.X) (hZ : IsDeligneMumford Z.X)
    (a : DmStackGroupAction (G := H) X.X X.toBase)
    (l : DmStackGroupAction (G := T) L.X L.toBase)
    (b : DmStackGroupAction (G := G) F.X F.toBase)
    (z : DmStackGroupAction (G := G) Z.X Z.toBase)
    (hXG : IsDeligneMumford (groupSchemeActionProduct H X).X)
    (hLG : IsDeligneMumford (groupSchemeActionProduct T L).X)
    (hFG : IsDeligneMumford (groupSchemeActionProduct G F).X)
    (hZG : IsDeligneMumford (groupSchemeActionProduct G Z).X)
    (hFT : IsDeligneMumford (tripDom (G := G) F.toBase))
    (j : StackInGroupoids.Hom F.X L.X) (i : StackInGroupoids.Hom L.X X.X)
    (w : StackInGroupoids.Hom F.X Z.X) (g : StackInGroupoids.Hom Z.X X.X)
    (m : StackInGroupoids.Hom F.X X.X)
    (c : Cell(F.X, X.X; j.vcomp i, m)) (d : Cell(F.X, X.X; w.vcomp g, m))
    (π : StackInGroupoids.Hom (schemeStack G.left) (schemeStack H.left))
    (ρ : StackInGroupoids.Hom (schemeStack G.left) (schemeStack T.left))
    (σ : StackInGroupoids.Hom (schemeStack T.left) (schemeStack H.left))
    (τ : StackInGroupoids.Hom (schemeStack G.left) (schemeStack G.left))
    (hπ : ρ.vcomp σ = π) (hτ : τ.vcomp π = π)
    (rigid : ∀ α β : Cell((groupSchemeActionProduct G F).X, X.X; b.smul.vcomp m, b.smul.vcomp m),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b.unitMap α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b.unitMap β → α = β)
    (K : DerivedCategory (DifferentialStackModules X.X))
    (E : DerivedCategory (DifferentialStackModules L.X))
    (e : E = P(i,hX,hL).obj K)
    (δ : Q(X,H,pr(H,X),hX,hXG).obj K ≅ Q(X,H,a.smul,hX,hXG).obj K)
    (ε : Q(L,T,pr(T,L),hL,hLG).obj E ≅ Q(L,T,l.smul,hL,hLG).obj E)
    (δL : Q(L,T,pr(T,L),hL,hLG).obj (P(i,hX,hL).obj K) ≅ Q(L,T,l.smul,hL,hLG).obj (P(i,hX,hL).obj K))
    (δZ : Q(Z,G,pr(G,Z),hZ,hZG).obj (P(g,hX,hZ).obj K) ≅ Q(Z,G,z.smul,hZ,hZG).obj (P(g,hX,hZ).obj K))
    (δF : EquivariantActionGroupoidDescent S G hF b (P(j,hL,hF).obj E) hFG (smallEtaleHasDerivedCategory _)
      hFT (smallEtaleHasDerivedCategory _))
    (δW : EquivariantActionGroupoidDescent S G hF b (P(w,hZ,hF).obj (P(g,hX,hZ).obj K)) hFG
      (smallEtaleHasDerivedCategory _) hFT (smallEtaleHasDerivedCategory _))
    (he : δL = e ▸ ε)
    (hi : Res(i,σ;X,L;H,T;a,l;hX,hL,hXG,hLG;K,δ,δL))
    (hj : Res(j,ρ;L,F;T,G;l,b;hL,hF,hLG,hFG;E,ε,δF.descentIso))
    (hg : Res(g,π;X,Z;H,G;a,z;hX,hZ,hXG,hZG;K,δ,δZ))
    (hw : Res(w,τ;Z,F;G,G;z,b;hZ,hF,hZG,hFG;P(g,hX,hZ).obj K,δZ,δW.descentIso)) :
    let left := restrictionComparison j i m c hX hL hF K ≪≫ P(j,hL,hF).mapIso (eqToIso e).symm
    let right := restrictionComparison w g m d hX hZ hF K
    IsEquivariantDerivedHom hF b δF δW (left.symm ≪≫ right).hom := by
  intro left right
  exact isEquivariantDerivedHom_of_restricted_comparisons (X := X) (F := F)
    hX hF a b hXG hFG hFT m π rigid δF δW δ left right
    (IsRestrictedActionGroupoidIso.comp_coord_transport j i m c hX hL hF hXG hLG hFG hπ hi e he hj)
    (IsRestrictedActionGroupoidIso.comp_coord w g m d hX hZ hF hXG hZG hFG hτ hg hw)

end HodgeAtoms
