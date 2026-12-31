module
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

/-- A second marking on a split subobject can be transported to the overlap of the
ambient marking when the kernel pair is rigid along its diagonal. -/
theorem torsorMarking_of_retract
    (hR : IsDeligneMumford (twoFibreProductStack q q))
    {E K : DerivedCategory (DifferentialStackModules Z)}
    {A B : DerivedCategory (DifferentialStackModules X.X)}
    (j : (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj A)
    (k : (dmStackDerivedPullback q hZ hP).obj K ≅ (dmStackDerivedPullback p hX hP).obj B)
    (α : EquivariantActionGroupoidDescent S G hX action A hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
    (β : EquivariantActionGroupoidDescent S G hX action B hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
    (hk : DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple k β)
    (i : A ⟶ B) (hi : IsEquivariantDerivedHom hX action α β i)
    (split : ∃ r : B ⟶ A, i ≫ r = 𝟙 _) :
  let R := twoFibreProductStack q q
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let θ := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := P) (X := Z)
    q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
  let g := actFst (G := G) X.toBase
  let coord := Pseudofunctor.StrongTrans.id (schemeStack G.left).toSchPseudofunctor
  let ε := ((dmStackDerivedPullback a hP hR).mapIso j).symm ≪≫ θ.app E ≪≫
    (dmStackDerivedPullback b hP hR).mapIso j
  IsRestrictedActionGroupoidIso p coord g (O.transition.vcomp g) s action.smul a b
    hX hP hGX hR A α.descentIso ε →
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
  DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple j α := by
  intro R a b product s θ g coord ε hj d hd rigid diag
  have hk' := (torsorMarking_iff_fixed q p action O hX hP hZ hGX hTriple hR k β).mp hk
  let ζ := ((dmStackDerivedPullback a hP hR).mapIso k).symm ≪≫ θ.app K ≪≫
    (dmStackDerivedPullback b hP hR).mapIso k
  have hz : IsRestrictedActionGroupoidIso p coord g (O.transition.vcomp g) s action.smul a b
      hX hP hGX hR B β.descentIso ζ :=
    (isRestrictedActionGroupoidIso_iff ..).mpr ⟨O.transition, rfl, O.before, O.afterAction, hk'⟩
  have hf := (isEquivariantDerivedHom_iff hX action α β i).mp hi
  have hn := IsRestrictedActionGroupoidIso.natural_of_unit
    (exists_twoFibreProductCell (groupToBase (G := G)) X.toBase) hd rigid hj hz i hf
    (conjugate_natural_after_pullback _ _ _ j k (θ.app E) (θ.app K) _ diag)
  have he := fixedObstructionDescentIso_natural p O.transition s action.smul a b
    O.before O.afterAction hX hP hGX hR i α.descentIso β.descentIso hf
  rw [← hk'] at he
  apply (torsorMarking_iff_fixed q p action O hX hP hZ hGX hTriple hR j α).mpr
  apply Iso.ext
  obtain ⟨r, hr⟩ := split
  have : IsSplitMono i := ⟨⟨⟨r, hr⟩⟩⟩
  exact (cancel_mono ((dmStackDerivedPullback b hP hR).map
    ((dmStackDerivedPullback p hX hP).map i))).mp (hn.symm.trans he)

end HodgeAtoms
