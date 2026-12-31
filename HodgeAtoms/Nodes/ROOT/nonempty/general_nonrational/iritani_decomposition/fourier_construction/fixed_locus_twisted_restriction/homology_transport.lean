module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.homology_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "DmRing" W:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor W)
set_option hygiene false in
set_option quotPrecheck false in
/-- The pullback of module sheaves along the morphism of stacks `f : W' ⟶ W`. -/
local notation "Mod[" W "," W' ";" f "," h₁ "," h₂ "]" =>
  modulePullback.{u + 1} (DmRing W) (DmRing W') (inducedEtaleRingedToposMorphism (X := W) (X' := W') f h₁ h₂)

/-- Top cohomology transports a commuting square of derived maps to the
same square with the ordinary étale pullback comparisons. -/
theorem bigJFixed_homology_transport {X Y Z V : StackInGroupoids.{u}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Y)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Z)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing V)))]
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (a : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (s : V.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (θ : s ≫ m ≅ a ≫ t)
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (DmRing X)))}
    {J : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Y)))}
    {K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Z)))}
    {N : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (DmRing V)))}
    (n : ℤ) (hL : L.IsLE n) (hJ : J.IsLE n) (hK : K.IsLE n)
    (b : (dmStackDerivedPullback t hX hY).obj L ⟶ J)
    (c : (dmStackDerivedPullback a hY hV).obj J ⟶ N)
    (d : (dmStackDerivedPullback m hX hZ).obj L ⟶ K)
    (e : (dmStackDerivedPullback s hZ hV).obj K ⟶ N)
    (eq : (dmStackDerivedPullback a hY hV).map b ≫ c =
      (((dmDerivedPullbackCompIso t a hX hY hV).symm ≪≫
        (dmEtaleDerivedTwoMorphism hX hV θ).symm ≪≫
          dmDerivedPullbackCompIso m s hX hZ hV).hom.app L ≫
        (dmStackDerivedPullback s hZ hV).map d) ≫ e) :
    let κ := (etaleModuleCompIso t a hX hY hV).symm ≪≫
      (etaleModuleTwoIso θ hX hV).symm ≪≫ etaleModuleCompIso m s hX hZ hV
    let T := derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism t hX hY) L n hL
    let M := derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism m hX hZ) L n hL
    let A := derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism a hY hV) J n hJ
    let S := derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism s hZ hV) K n hK
    Mod[Y,V;a,hY,hV].map (T.inv ≫ (DerivedCategory.homologyFunctor _ n).map b) ≫
        A.inv ≫ (DerivedCategory.homologyFunctor _ n).map c =
      κ.hom.app ((DerivedCategory.homologyFunctor _ n).obj L) ≫
        Mod[Z,V;s,hZ,hV].map (M.inv ≫ (DerivedCategory.homologyFunctor _ n).map d) ≫
          S.inv ≫ (DerivedCategory.homologyFunctor _ n).map e := by
  intro κ T M A S
  have ht := (derivedPullbackTopHomology_isIso (inducedEtaleRingedToposMorphism t hX hY) L n hL).choose
  have hm := (derivedPullbackTopHomology_isIso (inducedEtaleRingedToposMorphism m hX hZ) L n hL).choose
  have H := bigJFixed_homology_square hX hY hZ hV t a m s θ n L hL ht hm
  have Hb := derivedPullbackTopHomologyIso_naturality (inducedEtaleRingedToposMorphism a hY hV) b n ht hJ
  have Hd := derivedPullbackTopHomologyIso_naturality (inducedEtaleRingedToposMorphism s hZ hV) d n hm hK
  let F := DerivedCategory.homologyFunctor (SheafOfModules.{u+1} (ringCatSheaf (DmRing V))) n
  let U := derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism a hY hV) _ n ht
  have leg {C D : Type (u + 2)} [Category.{u+1} C] [Category.{u+1} D]
      (G : C ⥤ D) {W X Y : C} {J K N : D} (T : W ≅ X) (U : J ≅ G.obj W)
      (A : K ≅ G.obj Y) (b : W ⟶ Y) (c : K ⟶ N) (d : J ⟶ K)
      (hn : d ≫ A.hom = U.hom ≫ G.map b) :
      (U.hom ≫ G.map T.hom) ≫ G.map (T.inv ≫ b) ≫ A.inv ≫ c = d ≫ c := by
    rw [Category.assoc,← Category.assoc (G.map _),← Functor.map_comp,
      Iso.hom_inv_id_assoc,← Category.assoc,← hn,Category.assoc,Iso.hom_inv_id_assoc]
  let W := derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism s hZ hV) _ n hm
  have chase {C : Type (u + 2)} [Category.{u+1} C]
      {A B D E G I N : C} {p : A ⟶ B} {a : B ⟶ D} {q : E ⟶ G} {b : G ⟶ I}
      {x : A ⟶ E} {k : D ⟶ I} {u : D ⟶ N} {v : I ⟶ N} {c : A ⟶ N} {d : E ⟶ N}
      [Epi p] [Epi a]
      (h : x ≫ q ≫ b = p ≫ a ≫ k)
      (hl : (p ≫ a) ≫ u = c) (hr : (q ≫ b) ≫ v = d) (he : c = x ≫ d) : u = k ≫ v := by
    apply (cancel_epi (p ≫ a)).mp
    rw [hl,he,← hr,← Category.assoc,h,← Category.assoc p a k,Category.assoc (p ≫ a)]
  let x := (dmDerivedPullbackCompIso t a hX hY hV).inv.app L ≫
    (dmEtaleDerivedTwoMorphism hX hV θ).inv.app L ≫ (dmDerivedPullbackCompIso m s hX hZ hV).hom.app L
  refine chase (x := F.map x) (p := U.hom) (a := Mod[Y,V;a,hY,hV].map T.hom)
    (q := W.hom) (b := Mod[Z,V;s,hZ,hV].map M.hom) H
    (leg _ T U A _ _ _ Hb) (leg _ M W S _ _ _ Hd) ?_
  have he : (dmStackDerivedPullback a hY hV).map b ≫ c =
      x ≫ (dmStackDerivedPullback s hZ hV).map d ≫ e := by
    rw [eq, Category.assoc]
    rfl
  have hx := congrArg F.map he
  rw [F.map_comp _ c,F.map_comp x,F.map_comp _ e] at hx
  exact hx
end HodgeAtoms.Stack
