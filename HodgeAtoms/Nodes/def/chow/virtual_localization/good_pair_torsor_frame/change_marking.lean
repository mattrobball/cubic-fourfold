module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.retract
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.unit_naturality
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.uniqueness
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marking_fixed
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.conjugate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restricted_natural
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.restricted_naturality
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
variable {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
variable (p : StackInGroupoids.Hom P X.X) (action : DmStackGroupAction (G := G) X.X X.toBase)
variable (O : DmTorsorActionOverlap q p action)
variable (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase))

/-- A marked summand may be transported across isomorphic projections with the same group coordinate. -/
theorem torsorMarking_change_projection
    (p₀ : StackInGroupoids.Hom P X.X) (O₀ : DmTorsorActionOverlap q p₀ action)
    (e : Cell(P, X.X; p, p₀))
    (he : O₀.transition.vcomp (actFst (G := G) X.toBase) =
      O.transition.vcomp (actFst (G := G) X.toBase))
    (hR : IsDeligneMumford (twoFibreProductStack q q))
    {E K : DerivedCategory (DifferentialStackModules Z)}
    {A B : DerivedCategory (DifferentialStackModules X.X)}
    (j : (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p₀ hX hP).obj A)
    (k : (dmStackDerivedPullback q hZ hP).obj K ≅ (dmStackDerivedPullback p hX hP).obj B)
    (α : EquivariantActionGroupoidDescent S G hX action A hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
    (β : EquivariantActionGroupoidDescent S G hX action B hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
    (hj : DmEquivariantTorsorObjectMarking q p₀ action O₀ hX hP hZ hGX hTriple j α)
    (hk : DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple k β)
    (i : A ⟶ B) (hi : IsEquivariantDerivedHom hX action α β i)
    (split : ∃ r : B ⟶ A, i ≫ r = 𝟙 _) :
  let R := twoFibreProductStack q q
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let θ := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := P) (X := Z)
    q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
  ∀ (d : StackInGroupoids.Hom P R)
    (_ : d.vcomp b = Pseudofunctor.StrongTrans.id P.toSchPseudofunctor)
    (_ : ∀ x y : Cell(R, X.X; b.vcomp p, b.vcomp p),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) d x =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) d y → x = y)
    (_ : ∀ f : (dmStackDerivedPullback q hZ hP).obj E ⟶ (dmStackDerivedPullback q hZ hP).obj K,
        (dmStackDerivedPullback d hR hP).map
          ((dmStackDerivedPullback a hP hR).map f ≫ θ.hom.app K) =
        (dmStackDerivedPullback d hR hP).map
          (θ.hom.app E ≫ (dmStackDerivedPullback b hP hR).map f)),
  DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple
    (j ≪≫ ((dmEtaleDerivedTwoMorphism hX hP e).app A).symm) α := by
  intro R a b θ d hd rigid diag
  refine torsorMarking_of_retract q p action O hX hP hZ hGX hTriple hR _ k α β hk i hi split
    ?_ d hd rigid diag
  refine (isRestrictedActionGroupoidIso_iff ..).mpr ⟨O₀.transition, ?_, _, _,
    (torsorMarking_iff_restriction q p₀ action O₀ hX hP hZ hGX hTriple p e hR j α).mp hj⟩
  exact he.trans (by rfl)

end HodgeAtoms
