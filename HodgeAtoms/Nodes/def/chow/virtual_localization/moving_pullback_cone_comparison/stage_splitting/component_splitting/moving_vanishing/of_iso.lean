module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.moving_vanishing.truncated_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.moving_vanishing.trivial_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.coinduced_homology
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.faces_affine_flat

public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.moving_vanishing.general_invariant

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H] {F X : StackOver S}

local notation "Bs" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "prF" => groupSchemeActionProjectionPseudofunctor H F
local notation "prX" => groupSchemeActionProjectionPseudofunctor G X

/-- Let a stack `F` with the trivial action of a flat group scheme `H` map to a stack `X` with the
action of a flat group scheme `G`, along a homomorphism `H ⟶ G`, and let `φ` be an equivariant arrow
to the truncated cotangent complex of `X`. The restriction of `φ` to `F`, followed by the cotangent
comparison, is invariant under the automorphism that the restricted descent gives for the trivial
action. -/
theorem restricted_truncated_arrow_of_iso
    {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
    {actB : DmStackGroupAction (S := S) (G := G) (Bs).X (Bs).toBase}
    {actF : DmStackGroupAction (S := S) (G := H) F.X F.toBase}
    {actB' : DmStackGroupAction (S := S) (G := H) (Bs).X (Bs).toBase}
    (m : EquivariantDmStackMorphism X.X (Bs).X X.toBase (Bs).toBase X.toBase actX actB)
    (n : EquivariantDmStackMorphism F.X (Bs).X F.toBase (Bs).toBase F.toBase actF actB')
    (hb : actB.smul = groupSchemeActionProjectionPseudofunctor G Bs)
    (hb' : actB'.smul = groupSchemeActionProjectionPseudofunctor H Bs)
    (ha : actF.smul = prF)
    (hF : IsDeligneMumford F.X) (hX : IsDeligneMumford X.X)
    (hTF : IsDeligneMumford (groupSchemeActionProduct H F).X)
    (hTX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hS : IsAlgebraicStack (schemeStack S))
    (hTB : IsAlgebraicStack (groupSchemeActionProduct G Bs).X)
    (hTB' : IsAlgebraicStack (groupSchemeActionProduct H Bs).X)
    (A : RelativeDmCotangentPresentation X.toBase) (B : RelativeDmCotangentPresentation m.onProduct)
    (C : RelativeDmCotangentPresentation F.toBase) (E : RelativeDmCotangentPresentation n.onProduct)
    (hG : Flat G.hom) (hH : Flat H.hom)
    (ρ : H ⟶ G) (i : StackInGroupoids.Hom F.X X.X)
    (cell : (i ≫ X.toBase : F.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      F.toBase ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (A.cotangentObject hX hS))
    (oK : (dmStackDerivedPullback (X := X.X) (X' := (groupSchemeActionProduct G X).X)
        prX hX hTX).obj K ≅
      (dmStackDerivedPullback (X := X.X) (X' := (groupSchemeActionProduct G X).X)
        actX.smul hX hTX).obj K)
    (hφ : dmTruncatedPullback (X := X.X) (Y := (groupSchemeActionProduct G X).X) prX hX hTX φ ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map
          (dmCotangentTorusLinearization m hX hS hTX hTB A B hG).hom =
      oK.hom ≫ dmTruncatedPullback (X := X.X) (Y := (groupSchemeActionProduct G X).X)
        actX.smul hX hTX φ)
    (s : (dmStackDerivedPullback (X := F.X) (X' := (groupSchemeActionProduct H F).X)
          prF hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K) ≅
      (dmStackDerivedPullback (X := F.X) (X' := (groupSchemeActionProduct H F).X)
          actF.smul hF hTF).obj
        ((dmStackDerivedPullback i hX hF).obj K))
    (coord : StackInGroupoids.Hom (schemeStack H.left) (schemeStack G.left))
    (hcoord : coord = schemeStackMap ρ.left)
    (hs : IsRestrictedActionGroupoidIso (F := F.X) (X := X.X)
      (TF := (groupSchemeActionProduct H F).X) (TX := (groupSchemeActionProduct G X).X)
      (U := schemeStack H.left) (V := schemeStack G.left) i coord
      (actFst (G := G) X.toBase) (actFst (G := H) F.toBase)
      prX actX.smul prF actF.smul hX hF hTX hTF K oK s) :
    (s ≪≫ dmStackDerivedPullbackEqualityAppIso (Y := (groupSchemeActionProduct H F).X)
        (Z := F.X) actF.smul prF ha hF hTF _).hom ≫
      (dmStackDerivedPullback (X := F.X) (X' := (groupSchemeActionProduct H F).X)
          prF hF hTF).map
        (dmTruncatedPullback i hX hF φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent hX hF hS hS X.toBase F.toBase i
          (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val) =
      (dmStackDerivedPullback (X := F.X) (X' := (groupSchemeActionProduct H F).X)
          prF hF hTF).map
        (dmTruncatedPullback i hX hF φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent hX hF hS hS X.toBase F.toBase i
          (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val) := by
  subst coord
  have h := (isRestrictedActionGroupoidIso_iff (F := F.X) (X := X.X)
    (TF := (groupSchemeActionProduct H F).X) (TX := (groupSchemeActionProduct G X).X)
    (U := schemeStack H.left) (V := schemeStack G.left)
    i (schemeStackMap ρ.left) (actFst (G := G) X.toBase) (actFst (G := H) F.toBase)
    prX actX.smul prF actF.smul hX hF hTX hTF K oK s).mp hs
  refine h.elim fun v hv => hv.2.elim fun before hb₀ => hb₀.elim fun after he => ?_
  exact restricted_truncated_arrow_invariant (F := F) (X := X) m n hb hb' ha hF hX hTF hTX
    hS hTB hTB' A B C E hG hH ρ i cell v hv.1 before after φ oK hφ s he

end HodgeAtoms
