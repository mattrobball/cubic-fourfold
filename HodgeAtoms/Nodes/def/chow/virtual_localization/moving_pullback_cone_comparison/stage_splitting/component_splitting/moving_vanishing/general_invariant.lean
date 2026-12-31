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
theorem restricted_truncated_arrow_invariant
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
    (h : StackInGroupoids.Hom (groupSchemeActionProduct H F).X (groupSchemeActionProduct G X).X)
    (hh : h.vcomp (actFst (G := G) X.toBase) =
      (actFst (G := H) F.toBase).vcomp (schemeStackMap ρ.left))
    (before : (prF ≫ i : (groupSchemeActionProduct H F).X.toSchPseudofunctor ⟶
      X.X.toSchPseudofunctor) ≅ h ≫ prX)
    (after : (actF.smul ≫ i : (groupSchemeActionProduct H F).X.toSchPseudofunctor ⟶
      X.X.toSchPseudofunctor) ≅ h ≫ actX.smul)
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
    (hs : s = fixedObstructionDescentIso (F := F.X) (X := X.X)
        (TF := (groupSchemeActionProduct H F).X) (TX := (groupSchemeActionProduct G X).X)
        i h prX actX.smul prF actF.smul before after hX hF hTX hTF K oK) :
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
  subst hs
  have := hH
  obtain ⟨-, hl, hr⟩ := dmModulePullback_exact_of_flat (X := F.X)
    (Y := (groupSchemeActionProduct H F).X) prF hF hTF
    (actionProjection_flat (G := H) (tB := F.toBase))
  obtain ⟨v, hv, hv'⟩ := exists_trivial_cotangent_restriction m n hb hb' ha hF hX hTF hTX hS hTB
    hTB' A B C E hG hH ρ i cell h hh before after
  exact truncated_invariant_composite (F := F.X) (Y := (groupSchemeActionProduct H F).X)
    hF hTF actF.smul prF ha hl hr _ _ _ _ v
    (dmTruncatedPullback_restrictedDescent_natural (F := F.X) (X := X.X)
      (TF := (groupSchemeActionProduct H F).X) (TX := (groupSchemeActionProduct G X).X)
      i h prX actX.smul prF actF.smul before after hX hF hTX hTF φ _ _ hφ) hv hv'

end HodgeAtoms
