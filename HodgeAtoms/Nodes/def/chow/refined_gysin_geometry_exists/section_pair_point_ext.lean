module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

local notation3 (prettyPrint := false) "sp(" U "," p ")" =>
  (⟨_, show ULift (Discrete (_ ⟶ U)) from ⟨⟨p⟩⟩⟩ :
    (schemeStack U).toSchPseudofunctor.CoGrothendieck)

local notation3 (prettyPrint := false) "obj(" F "," U "," j "," h ")" =>
  (⟨AlgSpace.ofScheme.obj U, j, h⟩ : AlgebraicSpaceEtaleObject (F).toSchPseudofunctor)

local notation3 (prettyPrint := false) "evalInv(" X "," U "," s ")" =>
  (ι (X).toSchPseudofunctor U).map
    (((s).2.inv.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U))))

/-- On scheme charts a section pair is determined by the induced arrow
between test points. The two arrows of the target scheme need not be chosen alike. -/
theorem sectionPair_ext_of_point_arrow
    {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {U T : Scheme.{u}} (j : StackInGroupoids.Hom (schemeStack U) F)
    (t : StackInGroupoids.Hom (schemeStack T) X)
    (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (s r : (sectionPairPresheaf i obj(X,T,t,ht) hX hF).obj (op obj(F,U,j,hj)))
    (a : sp(T, s.1.hom.app (op U) (𝟙 U)) ⟶ sp(T, 𝟙 T))
    (b : sp(T, r.1.hom.app (op U) (𝟙 U)) ⟶ sp(T, 𝟙 T))
    (h : evalInv(X,U,s) ≫ (Pseudofunctor.CoGrothendieck.map t).map a =
         evalInv(X,U,r) ≫ (Pseudofunctor.CoGrothendieck.map t).map b) : s = r := by
  have hb : a.base = b.base := by
    have h0 := congrArg (fun k => k.base) h
    change 𝟙 U ≫ a.base = 𝟙 U ≫ b.base at h0
    simpa only [Category.id_comp] using h0
  have hφ : s.1 = r.1 := by
    have h0 : s.1.hom.app (op U) (𝟙 U) = r.1.hom.app (op U) (𝟙 U) :=
      (schemeStack_arrow_base a).symm.trans ((congrArg (· ≫ 𝟙 T) hb).trans
        (schemeStack_arrow_base b))
    ext V x
    have hn := NatTrans.naturality_apply s.1.hom x.op (𝟙 U)
    have hm := NatTrans.naturality_apply r.1.hom x.op (𝟙 U)
    change s.1.hom.app V (x ≫ 𝟙 U) = x ≫ s.1.hom.app (op U) (𝟙 U) at hn
    change r.1.hom.app V (x ≫ 𝟙 U) = x ≫ r.1.hom.app (op U) (𝟙 U) at hm
    rw [Category.comp_id, h0] at hn
    rw [Category.comp_id] at hm
    exact hn.trans hm.symm
  obtain ⟨φ, α⟩ := s
  obtain ⟨ψ, β⟩ := r
  change φ = ψ at hφ
  subst ψ
  have hab := schemeStack_arrow_ext a b hb
  subst b
  have hv := eq_of_comp_eq_of_base_eq X.toSchPseudofunctor X.isGroupoid
    ((ι X.toSchPseudofunctor U).map
      ((α.inv.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))))
    ((ι X.toSchPseudofunctor U).map
      ((β.inv.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))))
    ((Pseudofunctor.CoGrothendieck.map t).map a) rfl h
  let _ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
    (F := X.toSchPseudofunctor) U
  have hα : α.inv = β.inv := by
    apply (Pseudofunctor.yonedaEquiv.{u + 1} X.toSchPseudofunctor U).functor.map_injective
    apply (ι X.toSchPseudofunctor U).map_injective
    exact hv
  have he : α.symm = β.symm := Iso.ext hα
  exact Sigma.ext rfl (heq_of_eq (congrArg Iso.symm he))

end HodgeAtoms.Stack
