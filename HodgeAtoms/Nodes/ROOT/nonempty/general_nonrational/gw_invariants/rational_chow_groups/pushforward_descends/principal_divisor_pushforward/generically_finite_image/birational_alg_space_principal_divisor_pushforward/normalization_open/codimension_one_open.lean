module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.scheme_isomorphism_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The open isomorphism locus contains the generic points of all codimension-one substacks. -/
@[blueprint "birational_alg_space.codimension_one_open"]
theorem birational_algSpace_codimension_one_open {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    {X Y : StackOver (Spec (.of K))}
    (XW : IntegralClosedSubstack X) (hXW : XW.W.objects.prop = ⊤)
    (YW : IntegralClosedSubstack Y) (hYW : YW.W.objects.prop = ⊤)
    (hDim : YW.dimension = ((k + 1).toNat : WithBot ℕ∞))
    (hNormal : IsNormalDMStack Y.X.toSchPseudofunctor)
    (p : StackOver.Hom X Y)
    (hp : IsProperMorphismDMStacks
      ⟨XW.isDeligneMumford, XW.isSeparated, XW.isFiniteType⟩
      ⟨YW.isDeligneMumford, YW.isSeparated, YW.isFiniteType⟩ p)
    (hp_rep : IsRepresentableWith
      (fun Z _ _ => ∃ V : Scheme.{u}, Nonempty (yoneda.obj V ≅ Z)) p.left)
    (hBirat : ∃ (V : Scheme.{u}) (_ : Nonempty V)
      (j : StackInGroupoids.Hom (schemeStack V) Y.X),
      representableOpenImmersion _ _ j ∧ DenseRange (StackPoints.ofScheme j) ∧
      ∀ b : Scheme.{u}ᵒᵖ,
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j).app ⟨b⟩).toFunctor.IsEquivalence) :
    ∃ (V : StackOver (Spec (.of K))) (j : StackOver.Hom V Y)
      (g : StackPoints V.X → StackPoints Y.X),
      representableOpenImmersion _ _ j.left ∧
      Nonempty (StackPoints V.X) ∧ DenseRange g ∧
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (z : T),
        g (StackPoints.ofScheme t z) = StackPoints.ofScheme (t.vcomp j.left) z) ∧
      (∀ b : Scheme.{u}ᵒᵖ,
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j.left).app ⟨b⟩).toFunctor.IsEquivalence) ∧
      ∀ (E : IntegralClosedSubstack Y),
        E.dimension = WithBot.some (Int.toNat k : ℕ∞) →
        ∃ v : StackPoints V.X, IsGenericPoint (g v) (Set.range E.W.pointsMap) := by
  obtain ⟨n, _hn, U, U', f, f', a, q, h, ha_etale, hCover, hProps, hCart, hlift_family⟩ :=
    birational_algSpace_codimension_one_open_atlas_base_change
      k hk XW hXW YW hYW hDim hNormal p hp hp_rep hBirat
  have hW : ∀ i, ∃ Wloc : (U i).Opens,
      (∀ y : U i, ringKrullDim ((U i).presheaf.stalk y) = 1 → y ∈ Wloc.carrier) ∧
      IsIso ((h i) ∣_ Wloc) := by
    intro i
    obtain ⟨hIntU, hIntU', _hRed, hLFTf, hQCf, hLFTf', hQCf',
      _hNorm, _hDimU, hProper, hover, hGen, hBir, hNormStalk⟩ := hProps i
    haveI := hIntU
    haveI := hIntU'
    haveI := hLFTf
    haveI := hQCf
    haveI := hLFTf'
    haveI := hQCf'
    haveI := hProper
    haveI : IsLocallyNoetherian (U i) := LocallyOfFiniteType.isLocallyNoetherian (f i)
    haveI : CompactSpace (U i) := QuasiCompact.compactSpace_of_compactSpace (f i)
    haveI : IsNoetherian (U i) :=
      { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
    exact birational_algSpace_codimension_one_open_scheme_isomorphism_locus
      (U i) (U' i) (h i) hGen hBir hNormStalk
  choose Wloc hContains hIso using hW
  have hlift : ∀ (E : IntegralClosedSubstack Y),
      E.dimension = WithBot.some (Int.toNat k : ℕ∞) →
      ∃ i : Fin n, ∃ z : U i, z ∈ (Wloc i).carrier ∧
        IsGenericPoint (StackPoints.ofScheme (a i) z) (Set.range E.W.pointsMap) := by
    intro E hE
    obtain ⟨i, z, hGeneric, hDimOne⟩ := hlift_family E hE
    exact ⟨i, z, hContains i z hDimOne, hGeneric⟩
  obtain ⟨V, j, hj, hV, hDense, hPoints, hFiberwise, hGeneric⟩ :=
    birational_algSpace_codimension_one_open_descent
      k hk XW hXW YW hYW hDim p (n := n) (U := U) (U' := U') (a := a)
      (q := q) (h := h) (W := Wloc) ha_etale hCover hCart hIso hlift
  refine ⟨V, j, HodgeAtoms.Stack.stackPointsMap j.left, hj, hV, ?_, hPoints, ?_, ?_⟩
  · exact hDense
  · intro b
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hFiberwise (Opposite.unop b)
  · intro E hE
    obtain ⟨v, hv⟩ := hGeneric E hE
    exact ⟨v, hv⟩

end HodgeAtoms.Stack
