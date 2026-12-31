module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

namespace HodgeAtoms.Stack.ChartCongruences

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

universe u

set_option quotPrecheck false

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)

theorem induced_eq {X X' : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X' X)
    (hX₁ hX₂ : IsDeligneMumford X) (hX'₁ hX'₂ : IsDeligneMumford X') :
    inducedEtaleRingedToposMorphism f hX₁ hX'₁ =
      inducedEtaleRingedToposMorphism f hX₂ hX'₂ := by
  have e1 : hX₁ = hX₂ := Subsingleton.elim _ _
  have e2 : hX'₁ = hX'₂ := Subsingleton.elim _ _
  subst e1 e2
  rfl

theorem outer_congr
    {D S_U : Type (u+2)} {C0 : Type (u+1)}
    [Category.{u+1} D] [Category.{u+1} S_U] [Category.{u+1} C0]
    {J : GrothendieckTopology C0}
    (R_Z : S_U ⥤ Sheaf J (Type (u+1)))
    {F G : D ⥤ S_U} (h1 h2 : F = G) (B : D) (V : C0ᵒᵖ)
    {α : Type (u+1)} (f : α ⟶ (R_Z.obj (G.obj B)).obj.obj V)
    {x₁ x₂ : α} (hx : x₁ = x₂) :
    ConcreteCategory.hom ((R_Z.map ((eqToIso h1).inv.app B)).hom.app V) (ConcreteCategory.hom f x₁) =
    ConcreteCategory.hom ((R_Z.map ((eqToIso h2).inv.app B)).hom.app V) (ConcreteCategory.hom f x₂) := by
  have e : h1 = h2 := Subsingleton.elim _ _
  subst e hx
  rfl

theorem d_congr {U P : Scheme.{u}}
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))) (W : P.Opens)
    {g₁ g₂ : Sheaf.RingedToposMorphism (EtaleRing P) (EtaleRing U)} (hg : g₁ = g₂)
    {hD₁ :
      Sheaf.moduleDirectImage g₁ ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
          sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})) =
      (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
        sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})) ⋙
        g₁.geometric.R}
    {hD₂ :
      Sheaf.moduleDirectImage g₂ ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
          sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})) =
      (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
        sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})) ⋙
        g₂.geometric.R}
    {x₁ : ((etaleZariskiRingedToposMorphism P).geometric.R.obj
      ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
        sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).obj
        ((Sheaf.moduleDirectImage g₁).obj B))).obj.obj (small W)}
    {x₂ : ((etaleZariskiRingedToposMorphism P).geometric.R.obj
      ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
        sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).obj
        ((Sheaf.moduleDirectImage g₂).obj B))).obj.obj (small W)}
    (hx : HEq x₁ x₂) :
    HEq
      (ConcreteCategory.hom
        (((etaleZariskiRingedToposMorphism P).geometric.R.map ((eqToIso hD₁).hom.app B)).hom.app (small W)) x₁)
      (ConcreteCategory.hom
        (((etaleZariskiRingedToposMorphism P).geometric.R.map ((eqToIso hD₂).hom.app B)).hom.app (small W)) x₂) := by
  subst hg
  cases hx
  have eD : hD₁ = hD₂ := Subsingleton.elim _ _
  subst eD
  exact HEq.rfl

theorem mate_congr {U P : Scheme.{u}}
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))) (W : P.Opens)
    {g₁ g₂ : Sheaf.RingedToposMorphism (EtaleRing P) (EtaleRing U)} (hg : g₁ = g₂)
    {mate₁ : A ⟶ (Sheaf.moduleDirectImage g₁).obj B}
    {mate₂ : A ⟶ (Sheaf.moduleDirectImage g₂).obj B}
    (hmate : HEq mate₁ mate₂)
    {x₁ x₂ : ((etaleZariskiRingedToposMorphism P).geometric.R.obj
      ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
        sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).obj A)).obj.obj
      (small W)}
    (hx : x₁ = x₂) :
    let flatP := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
      sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})
    HEq
      (ConcreteCategory.hom
        (((etaleZariskiRingedToposMorphism P).geometric.R.map (flatP.map mate₁)).hom.app (small W)) x₁)
      (ConcreteCategory.hom
        (((etaleZariskiRingedToposMorphism P).geometric.R.map (flatP.map mate₂)).hom.app (small W)) x₂) := by
  subst hg
  cases hmate
  subst hx
  exact HEq.rfl

theorem homEquiv_heq {U P : Scheme.{u}} (i : U ⟶ P)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (hP₁ hP₂ : IsDeligneMumford (schemeStack P))
    (hU₁ hU₂ : IsDeligneMumford (schemeStack U))
    (cP₁ cP₂ : (etaleTopology (schemeStack P).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (cU₁ cU₂ : (etaleTopology (schemeStack U).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (wU₁ wU₂ : HasWeakSheafify (etaleTopology (schemeStack U).toSchPseudofunctor) AddCommGrpCat.{u+1})
    (bU₁ bU₂ : (etaleTopology (schemeStack U).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u+1})
    (m₁ : (@Sheaf.modulePullback _ _ _ _ _ _ cP₁ cU₁ wU₁ bU₁ _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) hP₁ hU₁)).obj A ⟶ B)
    (m₂ : (@Sheaf.modulePullback _ _ _ _ _ _ cP₂ cU₂ wU₂ bU₂ _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) hP₂ hU₂)).obj A ⟶ B)
    (hm : HEq m₁ m₂) :
    HEq
      ((@Sheaf.modulePullbackDirectImageAdjunction _ _ _ _ _ _ cP₁ cU₁ wU₁ bU₁ _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap i) hP₁ hU₁)).homEquiv A B m₁)
      ((@Sheaf.modulePullbackDirectImageAdjunction _ _ _ _ _ _ cP₂ cU₂ wU₂ bU₂ _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap i) hP₂ hU₂)).homEquiv A B m₂) := by
  have eP : hP₁ = hP₂ := Subsingleton.elim _ _
  have eU : hU₁ = hU₂ := Subsingleton.elim _ _
  have ecP : cP₁ = cP₂ := Subsingleton.elim _ _
  have ecU : cU₁ = cU₂ := Subsingleton.elim _ _
  have ewU : wU₁ = wU₂ := Subsingleton.elim _ _
  have ebU : bU₁ = bU₂ := Subsingleton.elim _ _
  subst eP eU ecP ecU ewU ebU
  cases hm
  exact HEq.rfl

theorem dp_congr {P : Scheme.{u}}
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P))) (W : P.Opens)
    {hDP₁ hDP₂ :
      Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P) ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).fst) ⋙
          sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology P))
            (forget AddCommGrpCat.{u+1})) =
      (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
        sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})) ⋙
        (etaleZariskiRingedToposMorphism P).geometric.R}
    (s₀ : ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P) ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).fst) ⋙
          sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology P))
            (forget AddCommGrpCat.{u+1}))).obj A).obj.obj (small W)) :
    ConcreteCategory.hom (((eqToIso hDP₁).app A).hom.hom.app (small W)) s₀ =
    ConcreteCategory.hom (((eqToIso hDP₂).app A).hom.hom.app (small W)) s₀ := by
  have e : hDP₁ = hDP₂ := Subsingleton.elim _ _
  subst e
  rfl

end HodgeAtoms.Stack.ChartCongruences
