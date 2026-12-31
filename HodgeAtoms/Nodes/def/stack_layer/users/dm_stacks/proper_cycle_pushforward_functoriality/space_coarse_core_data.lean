module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.is_coarse_image_weight
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.exists_coarse_image_weight
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_restriction_good
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_subspace_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_restriction_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_points_homeomorph_tau_ceti
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_moduli_space_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.separated_to_quasi_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChow.CycleResidueDegreeSubspace
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ClosedSubspaceCyclePushforward
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_square_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChow.FieldSpaceSituation
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteHilbert.LciLocusCoverProperties
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteHilbert.LciLocusCoverProperties

/-!
# Coarse-space core data for the proper pushforward comparison: construction step

Construction step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_data_tuple`:
for separated finite-type Deligne-Mumford stacks `X, Y, Z` over `Spec K` and proper
`p : X ⟶ Y`, `q : Y ⟶ Z`, there is a `BaseSpaceDimensionSituation` over `Spec K` with good
algebraic spaces `X', Y', Z'` (the coarse moduli spaces), proper `f, g` between them,
bijections between the integral closed substacks of dimension `k` and the integral closed
subspaces of `δ`-dimension `k`, homeomorphisms between the stack point spaces and the
space point spaces carrying the point set of each attached subspace to the closure of the
image of the substack and compatible for `p`, `q` and `p ≫ q`, finite support of cycles in
every dimension, and quasi-compactness of the identity of `X'`. It also supplies coarse
moduli spaces `MX, MY, MZ` over `Spec K` with coarse maps `πX, πY, πZ`, induced coarse
morphisms `fM, gM` with `πY` after `p` (resp. `πZ` after `q`, `πZ` after `p ≫ q`)
isomorphic by invertible modification to `fM` after `πX` (resp. `gM` after `πY`,
`fM ≫ gM` after `πX`), and identifications of `X', Y', Z'` with the restrictions of
`MX, MY, MZ` to the big fppf site under which `f, g, f ≫ g` correspond to `fM, gM,
fM ≫ gM`; positive rational coarse image weights `mX, mY, mZ` on the generators of
dimension `k`, each specified by `isCoarseImageWeight` relative to the corresponding
coarse moduli space, coarse map, structure map and restriction identification (the
generic degree of the selected coarse space of the generator over its reduced image in
the ambient coarse space); and the representative clauses `repX, repY, repZ` pinning
the homeomorphisms `eX, eY, eZ` to the coarse maps `πX, πY, πZ` on field-valued
points (on a field-valued point the homeomorphism is the map on points induced by the
restriction identification applied to the class represented by the image under the
coarse map, with base point read off through the structure map to the base of `D`);
the degree clauses for `f`, `g` and `f ≫ g` are `space_coarse_degree_one`
applied to this data, and assembling the two gives `space_coarse_data_tuple`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- The coarse point homeomorphism intertwines an induced coarse morphism with the
original map of stacks on points: one-arrow step of `spaceCoarseCoreData`. -/
private theorem spaceCoarseCoreData_hfun {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    {MX MY : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
      (Spec (CommRingCat.of K)))}
    (πX : StackOver.Hom X (StackOver.ofAlgSpace MX))
    (πY : StackOver.Hom Y (StackOver.ofAlgSpace MY))
    (p : StackOver.Hom X Y) (fM : MX.left ⟶ MY.left)
    (hsq : πX.left.vcomp (ofPresheafHom fM.hom) = p.left.vcomp πY.left)
    {eXc : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X) inferInstance}
    (heXc : ∀ a : StackFieldPoint X.X.toSchPseudofunctor,
      eXc (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        Points.mk ⟨a.S, a.isSpecOfField,
          pt MX.left.obj ((πX.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩)
    {eYc : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X) inferInstance}
    (heYc : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      eYc (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        Points.mk ⟨a.S, a.isSpecOfField,
          pt MY.left.obj ((πY.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩) :
    ∀ x : dmFiniteTypeProperStacks.points X.X,
      Points.map fM.hom (eXc x) = eYc (HodgeAtoms.Stack.stackPointsMap p.left x) := by
  intro x
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  show Points.map fM.hom (eXc (Quot.mk _ a)) =
    eYc (HodgeAtoms.Stack.stackPointsMap p.left (Quot.mk _ a))
  rw [show (Quot.mk _ a : dmFiniteTypeProperStacks.points X.X) =
      Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ from rfl,
    show (Quot.mk _ a : dmFiniteTypeProperStacks.points X.toOver.left) =
      (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
        HodgeAtoms.Stack.StackPoints X.X) from rfl, heXc a]
  have hmk : HodgeAtoms.Stack.stackPointsMap p.left
        (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
          dmFiniteTypeProperStacks.points X.toOver.left) =
      (Quot.mk _ ⟨a.S, a.isSpecOfField,
        (p.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
        dmFiniteTypeProperStacks.points Y.toOver.left) :=
    stackPointsMap_mk _ _ _ _
  have hmk2 : eYc (Quot.mk _ ⟨a.S, a.isSpecOfField,
        (p.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
        dmFiniteTypeProperStacks.points Y.X) =
      Points.mk ⟨a.S, a.isSpecOfField,
        pt MY.left.obj ((πY.left.app ⟨op a.S⟩).toFunctor.obj
          ((p.left.app ⟨op a.S⟩).toFunctor.obj a.x))⟩ :=
    heYc ⟨a.S, a.isSpecOfField, (p.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
  calc Points.map fM.hom (Points.mk ⟨a.S, a.isSpecOfField,
          pt MX.left.obj ((πX.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩)
      = Points.mk ⟨a.S, a.isSpecOfField,
          pt MY.left.obj ((πY.left.app ⟨op a.S⟩).toFunctor.obj
            ((p.left.app ⟨op a.S⟩).toFunctor.obj a.x))⟩ := by
        rw [Points.map_mk]
        congr
        · have hsec := congrArg (fun η => pt _ ((η.app ⟨op a.S⟩).toFunctor.obj a.x)) hsq
          exact hsec
    _ = eYc (Quot.mk _ ⟨a.S, a.isSpecOfField,
          (p.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) := hmk2.symm
    _ = eYc (HodgeAtoms.Stack.stackPointsMap p.left
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) := (congrArg eYc hmk).symm

/-- The representative clause pinning the composite homeomorphism (coarse point
homeomorphism followed by the inverse restriction comparison) to the coarse map on
field-valued points: one-stack step of `spaceCoarseCoreData`. -/
private theorem spaceCoarseCoreData_rep {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    {M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
      (Spec (CommRingCat.of K)))}
    (πX : StackOver.Hom X (StackOver.ofAlgSpace M))
    {eXc : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X) inferInstance}
    (heXc : ∀ a : StackFieldPoint X.X.toSchPseudofunctor,
      eXc (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        Points.mk ⟨a.S, a.isSpecOfField,
          pt M.left.obj ((πX.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hk : B.Contains (Spec (CommRingCat.of K)))
    {eR : @Homeomorph (Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left) M.hom.hom).toFunctor)
      (Points ((TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left)))
      (Stacks.AlgebraicGeometry.Space.pointTopology B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left) M.hom.hom).toFunctor)
      inferInstance}
    (heR : ∀ p : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left) M.hom.hom).toFunctor,
      eR (p.class B (Spec (CommRingCat.of K)) hk _) =
        Points.mk ⟨Spec (CommRingCat.of p.carrier),
          ⟨CommRingCat.of p.carrier, Field.toIsField p.carrier, ⟨Iso.refl _⟩⟩, p.value.1⟩)
    {eX : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left) M.hom.hom).toFunctor)}
    (heX : ∀ x, eX x = eR.symm (eXc x)) :
    ∀ (κ : Type u) [Field κ] (hκ : B.Contains (Spec (CommRingCat.of κ)))
        (hκspec : IsSpecOfField (Spec (CommRingCat.of κ)))
        (x : X.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of κ))⟩),
      eX (StackPoints.mk ⟨Spec (CommRingCat.of κ), hκspec, x⟩) =
        Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left) M.hom.hom).toFunctor
          (Iso.refl _).hom
          (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.«class» B (Spec (CommRingCat.of K)) hk
            (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
              (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left) M.hom.hom).toFunctor
            ⟨κ, hκ,
              M.hom.hom.app _
                (pt M.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x)),
              ⟨pt M.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x),
                (StacksBridge.mem_spaceRestriction_iff B (Spec (CommRingCat.of K)) hk
                  (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left)
                  M.hom.hom _ _).2 rfl⟩⟩) := by
  intro κ _ hκ hκspec x
  have h2 : eXc (StackPoints.mk ⟨Spec (CommRingCat.of κ), hκspec, x⟩) =
      Points.mk ⟨Spec (CommRingCat.of κ), hκspec,
        pt M.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x)⟩ :=
    heXc ⟨Spec (CommRingCat.of κ), hκspec, x⟩
  have h1 := heR ⟨κ, hκ, M.hom.hom.app _
      (pt M.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x)),
    ⟨pt M.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x),
      (StacksBridge.mem_spaceRestriction_iff B (Spec (CommRingCat.of K)) hk
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left)
        M.hom.hom _ _).2 rfl⟩⟩
  rw [heX (StackPoints.mk ⟨Spec (CommRingCat.of κ), hκspec, x⟩)]
  rw [show (Iso.refl _).hom = 𝟙 _ from rfl,
    Stacks.AlgebraicGeometry.Space.pointsMap_id, h2.trans h1.symm]
  simp only [Homeomorph.symm_apply_apply, id_eq] <;> rfl

/-- Coarse-space tuple for the proper pushforward comparison, construction step: see the
file docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_core_data"]
theorem spaceCoarseCoreData {K : Type u} [Field K]
    {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q)
    (k : ℤ) :
    ∃ (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
      (X' Y' Z' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u)
      (sX' : X' ⟶ D.space) (sY' : Y' ⟶ D.space) (sZ' : Z' ⟶ D.space)
      (hX' : D.IsGood sX') (hY' : D.IsGood sY') (hZ' : D.IsGood sZ')
      (f : X' ⟶ Y') (g : Y' ⟶ Z')
      (hfB : f ≫ sY' = sX') (hgB : g ≫ sZ' = sY')
      (hfgB : (f ≫ g) ≫ sZ' = sX') (hidB : (𝟙 X') ≫ sX' = sX')
      (hf : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem f)
      (hg : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem g)
      (hfg : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem (f ≫ g))
      (hid : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem (𝟙 X'))
      (ιX : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
        {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem X' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sX' Z = k})
      (ιY : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
        {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem Y' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sY' Z = k})
      (ιZ : {W : IntegralClosedSubstack Z //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
        {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem Z' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sZ' Z = k})
      (eX : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
        (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem X'))
      (eY : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
        (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem Y'))
      (eZ : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Z.X)
        (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem Z'))
      (hJac : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty D.site D.base D.base_mem D.space
        (fun T : Scheme.{u} => JacobsonSpace T))
      (hδ0 : ∀ b : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space,
        IsClosed ({b} : Set (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space)) →
          D.delta b = 0)
      (hDbase : D.base = Spec (CommRingCat.of K))
      (MX MY MZ : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
        (Spec (CommRingCat.of K))))
      (πX : StackOver.Hom X (StackOver.ofAlgSpace MX))
      (πY : StackOver.Hom Y (StackOver.ofAlgSpace MY))
      (πZ : StackOver.Hom Z (StackOver.ofAlgSpace MZ))
      (hπX : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 MX.left πX.left)
      (hπY : coarseModuliSpaceDMStack Y hY.1 hY.2.1 hY.2.2 MY.left πY.left)
      (hπZ : coarseModuliSpaceDMStack Z hZ.1 hZ.2.1 hZ.2.2 MZ.left πZ.left)
      (qMX : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left ⟶
        yoneda.obj D.base)
      (qMY : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left ⟶
        yoneda.obj D.base)
      (qMZ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MZ.left ⟶
        yoneda.obj D.base)
      (hqMX : qMX ≫ yoneda.map (eqToHom hDbase) = MX.hom.hom)
      (hqMY : qMY ≫ yoneda.map (eqToHom hDbase) = MY.hom.hom)
      (hqMZ : qMZ ≫ yoneda.map (eqToHom hDbase) = MZ.hom.hom)
      (fM : MX.left ⟶ MY.left) (gM : MY.left ⟶ MZ.left)
      (hfMbase : fM.hom ≫ qMY = qMX) (hgMbase : gM.hom ≫ qMZ = qMY)
      (hfgMbase : (fM ≫ gM).hom ≫ qMZ = qMX)
      (hcompatM : Nonempty (Pseudofunctor.StrongTrans.Modification
        (πX.left.vcomp (ofPresheafHom fM.hom)) (p.left.vcomp πY.left)))
      (hcompatG : Nonempty (Pseudofunctor.StrongTrans.Modification
        (πY.left.vcomp (ofPresheafHom gM.hom)) (q.left.vcomp πZ.left)))
      (hcompatFG : Nonempty (Pseudofunctor.StrongTrans.Modification
        (πX.left.vcomp (ofPresheafHom (fM ≫ gM).hom))
        ((show X.toOver ⟶ Z.toOver from p ≫ q).left.vcomp πZ.left)))
      (αX : (StacksBridge.spaceRestriction D.site D.base D.base_mem
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor ≅ X')
      (αY : (StacksBridge.spaceRestriction D.site D.base D.base_mem
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left) qMY).toFunctor ≅ Y')
      (αZ : (StacksBridge.spaceRestriction D.site D.base D.base_mem
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MZ.left) qMZ).toFunctor ≅ Z')
      (hαf : αX.hom ≫ f =
        StacksBridge.spaceRestrictionMap fM.hom hfMbase ≫ αY.hom)
      (hαg : αY.hom ≫ g =
        StacksBridge.spaceRestrictionMap gM.hom hgMbase ≫ αZ.hom)
      (hαfg : αX.hom ≫ (f ≫ g) =
        StacksBridge.spaceRestrictionMap (fM ≫ gM).hom hfgMbase ≫ αZ.hom)
      (mX : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
      (hmX : ∀ w : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, 0 < mX w)
      (hmXspec : ∀ w : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        isCoarseImageWeight (MX := MX) (πX := πX) (qMX := qMX) (αX := αX)
          D hDbase hqMX sX' hX' w.1 (mX w))
      (mY : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
      (hmY : ∀ w : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, 0 < mY w)
      (hmYspec : ∀ w : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        isCoarseImageWeight (MX := MY) (πX := πY) (qMX := qMY) (αX := αY)
          D hDbase hqMY sY' hY' w.1 (mY w))
      (mZ : {W : IntegralClosedSubstack Z //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
      (hmZ : ∀ w : {W : IntegralClosedSubstack Z //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, 0 < mZ w)
      (hmZspec : ∀ w : {W : IntegralClosedSubstack Z //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        isCoarseImageWeight (MX := MZ) (πX := πZ) (qMX := qMZ) (αX := αZ)
          D hDbase hqMZ sZ' hZ' w.1 (mZ w))
      (repX : ∀ (κ : Type u) [Field κ]
          (hκ : D.site.Contains (Spec (CommRingCat.of κ)))
          (hκspec : IsSpecOfField (Spec (CommRingCat.of κ)))
          (x : X.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of κ))⟩),
        eX (StackPoints.mk ⟨Spec (CommRingCat.of κ), hκspec, x⟩) =
          Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
            (StacksBridge.spaceRestriction D.site D.base D.base_mem
              (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor
            αX.hom
            (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.«class» D.site D.base D.base_mem
              (StacksBridge.spaceRestriction D.site D.base D.base_mem
                (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor
              ⟨κ, hκ,
                qMX.app _
                  (pt MX.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x)),
                ⟨pt MX.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x),
                  (StacksBridge.mem_spaceRestriction_iff D.site D.base D.base_mem
                    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX _ _).2
                    rfl⟩⟩))
      (repY : ∀ (κ : Type u) [Field κ]
          (hκ : D.site.Contains (Spec (CommRingCat.of κ)))
          (hκspec : IsSpecOfField (Spec (CommRingCat.of κ)))
          (y : Y.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of κ))⟩),
        eY (StackPoints.mk ⟨Spec (CommRingCat.of κ), hκspec, y⟩) =
          Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
            (StacksBridge.spaceRestriction D.site D.base D.base_mem
              (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left) qMY).toFunctor
            αY.hom
            (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.«class» D.site D.base D.base_mem
              (StacksBridge.spaceRestriction D.site D.base D.base_mem
                (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left) qMY).toFunctor
              ⟨κ, hκ,
                qMY.app _
                  (pt MY.left.obj ((πY.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj y)),
                ⟨pt MY.left.obj ((πY.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj y),
                  (StacksBridge.mem_spaceRestriction_iff D.site D.base D.base_mem
                    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left) qMY _ _).2
                    rfl⟩⟩))
      (repZ : ∀ (κ : Type u) [Field κ]
          (hκ : D.site.Contains (Spec (CommRingCat.of κ)))
          (hκspec : IsSpecOfField (Spec (CommRingCat.of κ)))
          (z : Z.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of κ))⟩),
        eZ (StackPoints.mk ⟨Spec (CommRingCat.of κ), hκspec, z⟩) =
          Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
            (StacksBridge.spaceRestriction D.site D.base D.base_mem
              (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MZ.left) qMZ).toFunctor
            αZ.hom
            (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.«class» D.site D.base D.base_mem
              (StacksBridge.spaceRestriction D.site D.base D.base_mem
                (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MZ.left) qMZ).toFunctor
              ⟨κ, hκ,
                qMZ.app _
                  (pt MZ.left.obj ((πZ.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj z)),
                ⟨pt MZ.left.obj ((πZ.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj z),
                  (StacksBridge.mem_spaceRestriction_iff D.site D.base D.base_mem
                    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MZ.left) qMZ _ _).2
                    rfl⟩⟩)),
      (∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' m),
        Function.HasFiniteSupport α.val) ∧
      (∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sY' m),
        Function.HasFiniteSupport α.val) ∧
      (∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' m),
        Function.HasFiniteSupport α.val) ∧
      Stacks.AlgebraicGeometry.Space.IsQuasiCompact D.site D.base D.base_mem (𝟙 X') ∧
      (∀ (w : {W : IntegralClosedSubstack X //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
          Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X' (ιX w).1.subspace =
            closure (⇑eX '' Set.range
              (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left))) ∧
      (∀ (w : {W : IntegralClosedSubstack Y //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
          Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Y' (ιY w).1.subspace =
            closure (⇑eY '' Set.range
              (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver Y).left))) ∧
      (∀ (w : {W : IntegralClosedSubstack Z //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
          Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Z' (ιZ w).1.subspace =
            closure (⇑eZ '' Set.range
              (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver Z).left))) ∧
      (∀ x : dmFiniteTypeProperStacks.points X.X,
          Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X' f (eX x) =
            eY (HodgeAtoms.Stack.stackPointsMap p.left x)) ∧
      (∀ x : dmFiniteTypeProperStacks.points Y.X,
          Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem Y' g (eY x) =
            eZ (HodgeAtoms.Stack.stackPointsMap q.left x)) ∧
      (∀ x : dmFiniteTypeProperStacks.points X.X,
          Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X' (f ≫ g) (eX x) =
            eZ (HodgeAtoms.Stack.stackPointsMap
              (show X.toOver ⟶ Z.toOver from p ≫ q).left x)) := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.X) :=
    dmFiniteTypeProperStacks.pointsTopology Z.X
  obtain ⟨MX, πX, hMXsepS, hMXftS, hπX⟩ := coarseModuliSpace_exists X hX.1 hX.2.1 hX.2.2
  obtain ⟨MY, πY, hMYsepS, hMYftS, hπY⟩ := coarseModuliSpace_exists Y hY.1 hY.2.1 hY.2.2
  obtain ⟨MZ, πZ, hMZsepS, hMZftS, hπZ⟩ := coarseModuliSpace_exists Z hZ.1 hZ.2.1 hZ.2.2
  have hMX : IsDeligneMumford (StackOver.ofAlgSpace MX).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace MX) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace MX) :=
    ⟨algebraicSpace_isDeligneMumford MX.left, hMXsepS, hMXftS⟩
  have hMY : IsDeligneMumford (StackOver.ofAlgSpace MY).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace MY) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace MY) :=
    ⟨algebraicSpace_isDeligneMumford MY.left, hMYsepS, hMYftS⟩
  have hMZ : IsDeligneMumford (StackOver.ofAlgSpace MZ).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace MZ) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace MZ) :=
    ⟨algebraicSpace_isDeligneMumford MZ.left, hMZsepS, hMZftS⟩
  have hXsd : IsSeparatedDMFiniteType X := ⟨hX.1, hX.2.1, hX.2.2⟩
  have hYsd : IsSeparatedDMFiniteType Y := ⟨hY.1, hY.2.1, hY.2.2⟩
  have hZsd : IsSeparatedDMFiniteType Z := ⟨hZ.1, hZ.2.1, hZ.2.2⟩
  have hpresMX : ∃ π : EtalePresentation
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left), True := by
    obtain ⟨U, a, ha⟩ := MX.left.property.exists_etaleAtlas
    exact ⟨⟨U, a, ha⟩, trivial⟩
  obtain ⟨πMX, -⟩ := hpresMX
  have hpresMY : ∃ π : EtalePresentation
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left), True := by
    obtain ⟨U, a, ha⟩ := MY.left.property.exists_etaleAtlas
    exact ⟨⟨U, a, ha⟩, trivial⟩
  obtain ⟨πMY, -⟩ := hpresMY
  have hpresMZ : ∃ π : EtalePresentation
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MZ.left), True := by
    obtain ⟨U, a, ha⟩ := MZ.left.property.exists_etaleAtlas
    exact ⟨⟨U, a, ha⟩, trivial⟩
  obtain ⟨πMZ, -⟩ := hpresMZ
  obtain ⟨jX, hjXmod, -⟩ := coarseModuliFactorOver_existsUnique hXsd πX hπX (show X.toOver ⟶ (StackOver.ofAlgSpace MY).toOver from p ≫ πY)
  obtain ⟨jY, hjYmod, -⟩ := coarseModuliFactorOver_existsUnique hYsd πY hπY (show Y.toOver ⟶ (StackOver.ofAlgSpace MZ).toOver from q ≫ πZ)
  set fM := jX.left with hfMdef
  set gM := jY.left with hgMdef
  have hfMbase : fM.hom ≫ MY.hom.hom = MX.hom.hom :=
    congrArg (fun φ => φ.hom) jX.w
  have hgMbase : gM.hom ≫ MZ.hom.hom = MY.hom.hom :=
    congrArg (fun φ => φ.hom) jY.w
  have hfgMbase : (fM ≫ gM).hom ≫ MZ.hom.hom = MX.hom.hom := by
    rw [show (fM ≫ gM).hom = fM.hom ≫ gM.hom from rfl, CategoryTheory.Category.assoc,
      hgMbase, hfMbase]
  have hcompatM : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πX.left.vcomp (ofPresheafHom fM.hom)) (p.left.vcomp πY.left)) := hjXmod
  have hcompatG : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πY.left.vcomp (ofPresheafHom gM.hom)) (q.left.vcomp πZ.left)) := hjYmod
  have hsqX : πX.left.vcomp (ofPresheafHom fM.hom) = p.left.vcomp πY.left :=
    strongTrans_eq_of_modification_ofAlgSpace hjXmod
  have hsqY : πY.left.vcomp (ofPresheafHom gM.hom) = q.left.vcomp πZ.left :=
    strongTrans_eq_of_modification_ofAlgSpace hjYmod
  have hcompatFG : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πX.left.vcomp (ofPresheafHom (fM ≫ gM).hom))
      ((show X.toOver ⟶ Z.toOver from p ≫ q).left.vcomp πZ.left)) := by
    have heq : πX.left.vcomp (ofPresheafHom (fM ≫ gM).hom) =
        (show X.toOver ⟶ Z.toOver from p ≫ q).left.vcomp πZ.left := by
      have heq' : πX.left.vcomp (ofPresheafHom (fM ≫ gM).hom) =
          (p.left.vcomp q.left).vcomp πZ.left := by
        have s1 : πX.left.vcomp (ofPresheafHom (fM ≫ gM).hom) =
            πX.left.vcomp ((ofPresheafHom fM.hom).vcomp (ofPresheafHom gM.hom)) := by
          rw [show (fM ≫ gM).hom = fM.hom ≫ gM.hom from rfl, ofPresheafHom_comp_algSpace]
        have s2 : πX.left.vcomp ((ofPresheafHom fM.hom).vcomp (ofPresheafHom gM.hom)) =
            (πX.left.vcomp (ofPresheafHom fM.hom)).vcomp (ofPresheafHom gM.hom) :=
          (strongTrans_vcomp_assoc_algSpace πX.left (ofPresheafHom fM.hom)
            (ofPresheafHom gM.hom)).symm
        have s3 : (πX.left.vcomp (ofPresheafHom fM.hom)).vcomp (ofPresheafHom gM.hom) =
            (p.left.vcomp πY.left).vcomp (ofPresheafHom gM.hom) :=
          congrArg (fun η => η.vcomp (ofPresheafHom gM.hom)) hsqX
        have s4 : (p.left.vcomp πY.left).vcomp (ofPresheafHom gM.hom) =
            p.left.vcomp (πY.left.vcomp (ofPresheafHom gM.hom)) :=
          strongTrans_vcomp_assoc_algSpace p.left πY.left (ofPresheafHom gM.hom)
        have s5 : p.left.vcomp (πY.left.vcomp (ofPresheafHom gM.hom)) =
            p.left.vcomp (q.left.vcomp πZ.left) :=
          congrArg (fun η => p.left.vcomp η) hsqY
        have s6 : p.left.vcomp (q.left.vcomp πZ.left) =
            (p.left.vcomp q.left).vcomp πZ.left :=
          (strongTrans_vcomp_assoc_algSpace p.left q.left πZ.left).symm
        exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
      exact heq'
    rw [heq]
    exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
  have hπXprop : IsProperMorphismDMStacks hX hMX πX :=
    coarseMap_isProper hX MX hMX πX hπX
  have hπYprop : IsProperMorphismDMStacks hY hMY πY :=
    coarseMap_isProper hY MY hMY πY hπY
  have hπZprop : IsProperMorphismDMStacks hZ hMZ πZ :=
    coarseMap_isProper hZ MZ hMZ πZ hπZ
  have hcommX : (show X.X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace MX).X.toSchPseudofunctor from πX.left) ≫
        (StackOver.ofAlgSpaceMap jX).left =
      (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left) ≫ πY.left := by
    rw [StackOver.ofAlgSpaceMap_left]
    exact hsqX
  have hcommY : (show Y.X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace MY).X.toSchPseudofunctor from πY.left) ≫
        (StackOver.ofAlgSpaceMap jY).left =
      (show Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left) ≫ πZ.left := by
    rw [StackOver.ofAlgSpaceMap_left]
    exact hsqY
  have hfMprop : IsProperMorphismDMStacks hMX hMY (StackOver.ofAlgSpaceMap jX) :=
    coarseSquare_isProper hX hY MX MY hMX hMY πX hπX p hp πY hπYprop
      (StackOver.ofAlgSpaceMap jX) hcommX
  have hgMprop : IsProperMorphismDMStacks hMY hMZ (StackOver.ofAlgSpaceMap jY) :=
    coarseSquare_isProper hY hZ MY MZ hMY hMZ πY hπY q hq πZ hπZprop
      (StackOver.ofAlgSpaceMap jY) hcommY
  have hsepMX : IsSeparatedHom MX.hom.hom :=
    (algebraic_space_agreement_separated MX).mp hMXsepS
  have hFTMX : IsQuasiCompactHom MX.hom.hom ∧
      HoldsViaSome @LocallyOfFiniteType MX.hom.hom :=
    (algebraic_space_agreement_finite_type MX inferInstance inferInstance).mp hMXftS
  have hsepMY : IsSeparatedHom MY.hom.hom :=
    (algebraic_space_agreement_separated MY).mp hMYsepS
  have hFTMY : IsQuasiCompactHom MY.hom.hom ∧
      HoldsViaSome @LocallyOfFiniteType MY.hom.hom :=
    (algebraic_space_agreement_finite_type MY inferInstance inferInstance).mp hMYftS
  have hsepMZ : IsSeparatedHom MZ.hom.hom :=
    (algebraic_space_agreement_separated MZ).mp hMZsepS
  have hFTMZ : IsQuasiCompactHom MZ.hom.hom ∧
      HoldsViaSome @LocallyOfFiniteType MZ.hom.hom :=
    (algebraic_space_agreement_finite_type MZ inferInstance inferInstance).mp hMZftS
  have hQSMX : dmFiniteTypeProperStacks.IsQuasiSeparatedHom MX.hom.hom :=
    dmFiniteTypeProperStacks_isQuasiSeparatedHom_of_isSeparatedHom MX.hom.hom hsepMX
  have hQSMY : dmFiniteTypeProperStacks.IsQuasiSeparatedHom MY.hom.hom :=
    dmFiniteTypeProperStacks_isQuasiSeparatedHom_of_isSeparatedHom MY.hom.hom hsepMY
  have hQSMZ : dmFiniteTypeProperStacks.IsQuasiSeparatedHom MZ.hom.hom :=
    dmFiniteTypeProperStacks_isQuasiSeparatedHom_of_isSeparatedHom MZ.hom.hom hsepMZ
  obtain ⟨eXc, heXc⟩ := coarseMap_pointsHomeomorph hX MX πX hπX
  obtain ⟨eYc, heYc⟩ := coarseMap_pointsHomeomorph hY MY πY hπY
  obtain ⟨eZc, heZc⟩ := coarseMap_pointsHomeomorph hZ MZ πZ hπZ
  obtain ⟨B0, hB0⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    {Spec (CommRingCat.of K), πMX.U, πMY.U, πMZ.U}
  have hk0 : B0.Contains (Spec (CommRingCat.of K)) := hB0 _ (by simp)
  have hπMX0 : B0.Contains πMX.U := hB0 _ (by simp)
  have hπMY0 : B0.Contains πMY.U := hB0 _ (by simp)
  have hπMZ0 : B0.Contains πMZ.U := hB0 _ (by simp)
  set SX0 := (StacksBridge.spaceRestriction B0 (Spec (CommRingCat.of K)) hk0
    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left)
    MX.hom.hom).toFunctor with hSX0def
  set SY0 := (StacksBridge.spaceRestriction B0 (Spec (CommRingCat.of K)) hk0
    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left)
    MY.hom.hom).toFunctor with hSY0def
  set SZ0 := (StacksBridge.spaceRestriction B0 (Spec (CommRingCat.of K)) hk0
    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MZ.left)
    MZ.hom.hom).toFunctor with hSZ0def
  set sX0 : SX0 ⟶ (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0).space :=
    Stacks.AlgebraicGeometry.Space.toYonedaId B0 (Spec (CommRingCat.of K)) hk0 SX0 with hsX0def
  set sY0 : SY0 ⟶ (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0).space :=
    Stacks.AlgebraicGeometry.Space.toYonedaId B0 (Spec (CommRingCat.of K)) hk0 SY0 with hsY0def
  set sZ0 : SZ0 ⟶ (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0).space :=
    Stacks.AlgebraicGeometry.Space.toYonedaId B0 (Spec (CommRingCat.of K)) hk0 SZ0 with hsZ0def
  obtain ⟨hgoodX0, -, -⟩ := spaceRestrictionGood B0 hk0 MX.left.property MX.hom.hom πMX
    hπMX0 hQSMX hFTMX
  obtain ⟨hgoodY0, -, -⟩ := spaceRestrictionGood B0 hk0 MY.left.property MY.hom.hom πMY
    hπMY0 hQSMY hFTMY
  obtain ⟨hgoodZ0, -, -⟩ := spaceRestrictionGood B0 hk0 MZ.left.property MZ.hom.hom πMZ
    hπMZ0 hQSMZ hFTMZ
  obtain ⟨eRX0, heRX0⟩ := spacePointsHomeomorphTauCeti B0 hk0 MX.left.property MX.hom.hom
    πMX hπMX0
  obtain ⟨eRY0, heRY0⟩ := spacePointsHomeomorphTauCeti B0 hk0 MY.left.property MY.hom.hom
    πMY hπMY0
  obtain ⟨eRZ0, heRZ0⟩ := spacePointsHomeomorphTauCeti B0 hk0 MZ.left.property MZ.hom.hom
    πMZ hπMZ0
  set eX0 : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology B0 (Spec (CommRingCat.of K)) hk0 SX0) :=
    eXc.trans eRX0.symm with heX0def
  set eY0 : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology B0 (Spec (CommRingCat.of K)) hk0 SY0) :=
    eYc.trans eRY0.symm with heY0def
  set eZ0 : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Z.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology B0 (Spec (CommRingCat.of K)) hk0 SZ0) :=
    eZc.trans eRZ0.symm with heZ0def
  have hJac0 : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B0
      (Spec (CommRingCat.of K)) hk0
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0).space
      (fun T : Scheme.{u} => JacobsonSpace T) :=
    Stacks.AlgebraicGeometry.Space.hasEtaleLocalProperty_of_representable B0
      (Spec (CommRingCat.of K)) hk0
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0).space
      (fun T : Scheme.{u} => JacobsonSpace T)
      (Stacks.AlgebraicGeometry.Space.baseObject K B0 hk0) (Iso.refl _)
      (inferInstanceAs (JacobsonSpace (Spec (CommRingCat.of K))))
  have hδ00 : ∀ b : Stacks.AlgebraicGeometry.Space.points B0 (Spec (CommRingCat.of K)) hk0
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0).space,
      IsClosed ({b} : Set (Stacks.AlgebraicGeometry.Space.points B0 (Spec (CommRingCat.of K)) hk0
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0).space)) →
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0).delta b = 0 :=
    fun b _ => Stacks.AlgebraicGeometry.Space.fieldSpaceSituation_delta K B0 hk0 b
  obtain ⟨ιX0, -⟩ := coarseSubspaceEquiv hX (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0)
    sX0 hgoodX0 eX0 hJac0 hδ00 k
  obtain ⟨ιY0, -⟩ := coarseSubspaceEquiv hY (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0)
    sY0 hgoodY0 eY0 hJac0 hδ00 k
  obtain ⟨ιZ0, -⟩ := coarseSubspaceEquiv hZ (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0)
    sZ0 hgoodZ0 eZ0 hJac0 hδ00 k
  have hsmallX : Small.{u} {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} := by
    haveI : Small.{u} (Stacks.AlgebraicGeometry.Space.points B0 (Spec (CommRingCat.of K)) hk0 SX0) :=
      Stacks.AlgebraicGeometry.Space.small_points B0 (Spec (CommRingCat.of K)) hk0 hgoodX0.1
    apply small_of_injective (f := fun w => Stacks.AlgebraicGeometry.Space.subspacePointSet B0
      (Spec (CommRingCat.of K)) hk0 SX0 (ιX0 w).1.subspace)
    intro a b hab
    apply ιX0.injective
    apply Subtype.ext
    exact Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.eq_of_subspacePointSet_eq
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0) hgoodX0.1 hab
  have hsmallY : Small.{u} {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} := by
    haveI : Small.{u} (Stacks.AlgebraicGeometry.Space.points B0 (Spec (CommRingCat.of K)) hk0 SY0) :=
      Stacks.AlgebraicGeometry.Space.small_points B0 (Spec (CommRingCat.of K)) hk0 hgoodY0.1
    apply small_of_injective (f := fun w => Stacks.AlgebraicGeometry.Space.subspacePointSet B0
      (Spec (CommRingCat.of K)) hk0 SY0 (ιY0 w).1.subspace)
    intro a b hab
    apply ιY0.injective
    apply Subtype.ext
    exact Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.eq_of_subspacePointSet_eq
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0) hgoodY0.1 hab
  have hsmallZ : Small.{u} {W : IntegralClosedSubstack Z //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} := by
    haveI : Small.{u} (Stacks.AlgebraicGeometry.Space.points B0 (Spec (CommRingCat.of K)) hk0 SZ0) :=
      Stacks.AlgebraicGeometry.Space.small_points B0 (Spec (CommRingCat.of K)) hk0 hgoodZ0.1
    apply small_of_injective (f := fun w => Stacks.AlgebraicGeometry.Space.subspacePointSet B0
      (Spec (CommRingCat.of K)) hk0 SZ0 (ιZ0 w).1.subspace)
    intro a b hab
    apply ιZ0.injective
    apply Subtype.ext
    exact Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.eq_of_subspacePointSet_eq
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B0 hk0) hgoodZ0.1 hab
  haveI := hsmallX
  haveI := hsmallY
  haveI := hsmallZ
  have hpresWX : ∀ w : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      ∃ π : EtalePresentation (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
        (selectedCoarseDenseAffineOpen X w.1).1.left), True := by
    intro w
    obtain ⟨U, a, ha⟩ :=
      (selectedCoarseDenseAffineOpen X w.1).1.left.property.exists_etaleAtlas
    exact ⟨⟨U, a, ha⟩, trivial⟩
  choose πWX hπWXtrue using hpresWX
  have hpresWY : ∀ w : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      ∃ π : EtalePresentation (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
        (selectedCoarseDenseAffineOpen Y w.1).1.left), True := by
    intro w
    obtain ⟨U, a, ha⟩ :=
      (selectedCoarseDenseAffineOpen Y w.1).1.left.property.exists_etaleAtlas
    exact ⟨⟨U, a, ha⟩, trivial⟩
  choose πWY hπWYtrue using hpresWY
  have hpresWZ : ∀ w : {W : IntegralClosedSubstack Z //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      ∃ π : EtalePresentation (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
        (selectedCoarseDenseAffineOpen Z w.1).1.left), True := by
    intro w
    obtain ⟨U, a, ha⟩ :=
      (selectedCoarseDenseAffineOpen Z w.1).1.left.property.exists_etaleAtlas
    exact ⟨⟨U, a, ha⟩, trivial⟩
  choose πWZ hπWZtrue using hpresWZ
  set sch : (({W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ⊕
      {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) ⊕
      {W : IntegralClosedSubstack Z //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) ⊕ Fin 4 → Scheme.{u} :=
    fun i => match i with
      | Sum.inl (Sum.inl (Sum.inl w)) => (πWX w).U
      | Sum.inl (Sum.inl (Sum.inr w)) => (πWY w).U
      | Sum.inl (Sum.inr w) => (πWZ w).U
      | Sum.inr i => ![Spec (CommRingCat.of K), πMX.U, πMY.U, πMZ.U] i with hschdef
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing (Set.range sch)
  have hk : B.Contains (Spec (CommRingCat.of K)) := hB _ ⟨Sum.inr 0, by simp [hschdef]⟩
  have hπMXB : B.Contains πMX.U := hB _ ⟨Sum.inr 1, by simp [hschdef]⟩
  have hπMYB : B.Contains πMY.U := hB _ ⟨Sum.inr 2, by simp [hschdef]⟩
  have hπMZB : B.Contains πMZ.U := hB _ ⟨Sum.inr 3, by simp [hschdef]⟩
  have hπWXB : ∀ w : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, B.Contains (πWX w).U :=
    fun w => hB _ ⟨Sum.inl (Sum.inl (Sum.inl w)), rfl⟩
  have hπWYB : ∀ w : {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, B.Contains (πWY w).U :=
    fun w => hB _ ⟨Sum.inl (Sum.inl (Sum.inr w)), rfl⟩
  have hπWZB : ∀ w : {W : IntegralClosedSubstack Z //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, B.Contains (πWZ w).U :=
    fun w => hB _ ⟨Sum.inl (Sum.inr w), rfl⟩
  obtain ⟨hgoodX, hqcXid, hcompX⟩ := spaceRestrictionGood B hk MX.left.property MX.hom.hom πMX
    hπMXB hQSMX hFTMX
  obtain ⟨hgoodY, hqcYid, hcompY⟩ := spaceRestrictionGood B hk MY.left.property MY.hom.hom πMY
    hπMYB hQSMY hFTMY
  obtain ⟨hgoodZ, hqcZid, hcompZ⟩ := spaceRestrictionGood B hk MZ.left.property MZ.hom.hom πMZ
    hπMZB hQSMZ hFTMZ
  set SX := (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left)
    MX.hom.hom).toFunctor with hSXdef
  set SY := (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left)
    MY.hom.hom).toFunctor with hSYdef
  set SZ := (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MZ.left)
    MZ.hom.hom).toFunctor with hSZdef
  set sX' : SX ⟶ (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space :=
    Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk SX with hsX'def
  set sY' : SY ⟶ (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space :=
    Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk SY with hsY'def
  set sZ' : SZ ⟶ (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space :=
    Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk SZ with hsZ'def
  obtain ⟨eRX, heRX⟩ := spacePointsHomeomorphTauCeti B hk MX.left.property MX.hom.hom
    πMX hπMXB
  obtain ⟨eRY, heRY⟩ := spacePointsHomeomorphTauCeti B hk MY.left.property MY.hom.hom
    πMY hπMYB
  obtain ⟨eRZ, heRZ⟩ := spacePointsHomeomorphTauCeti B hk MZ.left.property MZ.hom.hom
    πMZ hπMZB
  set eX : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology B (Spec (CommRingCat.of K)) hk SX) :=
    eXc.trans eRX.symm with heXdef
  set eY : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology B (Spec (CommRingCat.of K)) hk SY) :=
    eYc.trans eRY.symm with heYdef
  set eZ : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Z.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology B (Spec (CommRingCat.of K)) hk SZ) :=
    eZc.trans eRZ.symm with heZdef
  have hJac : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B (Spec (CommRingCat.of K)) hk
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space
      (fun T : Scheme.{u} => JacobsonSpace T) :=
    Stacks.AlgebraicGeometry.Space.hasEtaleLocalProperty_of_representable B
      (Spec (CommRingCat.of K)) hk
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space
      (fun T : Scheme.{u} => JacobsonSpace T)
      (Stacks.AlgebraicGeometry.Space.baseObject K B hk) (Iso.refl _)
      (inferInstanceAs (JacobsonSpace (Spec (CommRingCat.of K))))
  have hδ0 : ∀ b : Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space,
      IsClosed ({b} : Set (Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space)) →
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).delta b = 0 :=
    fun b _ => Stacks.AlgebraicGeometry.Space.fieldSpaceSituation_delta K B hk b
  obtain ⟨ιX, hιX⟩ := coarseSubspaceEquiv hX (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk)
    sX' hgoodX eX hJac hδ0 k
  obtain ⟨ιY, hιY⟩ := coarseSubspaceEquiv hY (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk)
    sY' hgoodY eY hJac hδ0 k
  obtain ⟨ιZ, hιZ⟩ := coarseSubspaceEquiv hZ (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk)
    sZ' hgoodZ eZ hJac hδ0 k
  set f : SX ⟶ SY := StacksBridge.spaceRestrictionMap fM.hom hfMbase with hfdef
  set g : SY ⟶ SZ := StacksBridge.spaceRestrictionMap gM.hom hgMbase with hgdef
  have hfB : f ≫ sY' = sX' := by
    rw [Stacks.AlgebraicGeometry.Stack.eq_toYonedaId B (Spec (CommRingCat.of K)) hk (f ≫ sY'),
      hsX'def]
  have hgB : g ≫ sZ' = sY' := by
    rw [Stacks.AlgebraicGeometry.Stack.eq_toYonedaId B (Spec (CommRingCat.of K)) hk (g ≫ sZ'),
      hsY'def]
  have hfgB : (f ≫ g) ≫ sZ' = sX' := by
    rw [CategoryTheory.Category.assoc, hgB, hfB]
  have hidB : (𝟙 SX) ≫ sX' = sX' := by rw [CategoryTheory.Category.id_comp]
  have hf : Stacks.AlgebraicGeometry.Space.IsProper B (Spec (CommRingCat.of K)) hk f := by
    rw [hfdef]
    exact spaceRestrictionProper B hk hMX hMY πMX hπMXB πMY hπMYB jX hfMprop
  have hg : Stacks.AlgebraicGeometry.Space.IsProper B (Spec (CommRingCat.of K)) hk g := by
    rw [hgdef]
    exact spaceRestrictionProper B hk hMY hMZ πMY hπMYB πMZ hπMZB jY hgMprop
  have hfg : Stacks.AlgebraicGeometry.Space.IsProper B (Spec (CommRingCat.of K)) hk (f ≫ g) :=
    Stacks.AlgebraicGeometry.Space.isProper_comp B (Spec (CommRingCat.of K)) hk hgoodX.1 hgoodY.1
      hgoodZ.1 f g hf hg
  have hid : Stacks.AlgebraicGeometry.Space.IsProper B (Spec (CommRingCat.of K)) hk (𝟙 SX) :=
    Stacks.AlgebraicGeometry.Space.isProper_of_isIso B (Spec (CommRingCat.of K)) hk (𝟙 SX)
  have hαf : (Iso.refl SX).hom ≫ f =
      StacksBridge.spaceRestrictionMap fM.hom hfMbase ≫ (Iso.refl SY).hom := by
    rw [hfdef]
    exact (CategoryTheory.Category.id_comp _).trans (CategoryTheory.Category.comp_id _).symm
  have hαg : (Iso.refl SY).hom ≫ g =
      StacksBridge.spaceRestrictionMap gM.hom hgMbase ≫ (Iso.refl SZ).hom := by
    rw [hgdef]
    exact (CategoryTheory.Category.id_comp _).trans (CategoryTheory.Category.comp_id _).symm
  have hαfg : (Iso.refl SX).hom ≫ (f ≫ g) =
      StacksBridge.spaceRestrictionMap (fM ≫ gM).hom hfgMbase ≫ (Iso.refl SZ).hom := by
    rw [hfdef, hgdef]
    simp only [CategoryTheory.Iso.refl_hom, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id]
    exact StacksBridge.spaceRestrictionMap_comp fM.hom gM.hom hfMbase hgMbase hfgMbase
  have hqMXp : MX.hom.hom ≫ yoneda.map (eqToHom
      (rfl : (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).base =
        Spec (CommRingCat.of K))) = MX.hom.hom :=
    CategoryTheory.Category.comp_id _
  have hqMYp : MY.hom.hom ≫ yoneda.map (eqToHom
      (rfl : (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).base =
        Spec (CommRingCat.of K))) = MY.hom.hom :=
    CategoryTheory.Category.comp_id _
  have hqMZp : MZ.hom.hom ≫ yoneda.map (eqToHom
      (rfl : (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).base =
        Spec (CommRingCat.of K))) = MZ.hom.hom :=
    CategoryTheory.Category.comp_id _
  have hmXall : ∀ w : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      ∃ m : ℚ, 0 < m ∧ isCoarseImageWeight (MX := MX) (πX := πX)
        (qMX := MX.hom.hom) (αX := Iso.refl SX)
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) rfl hqMXp sX' hgoodX w.1 m := by
    intro w
    exact existsCoarseImageWeightPos hX πX hπX B hk hqMXp hgoodX πMX hπMXB w.1
      ⟨πWX w, hπWXB w⟩
  have hmX : ∀ w : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      0 < Classical.choose (hmXall w) ∧ isCoarseImageWeight (MX := MX) (πX := πX)
        (qMX := MX.hom.hom) (αX := Iso.refl SX)
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) rfl hqMXp sX' hgoodX w.1
        (Classical.choose (hmXall w)) :=
    fun w => Classical.choose_spec (hmXall w)
  have hmYall : ∀ w : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      ∃ m : ℚ, 0 < m ∧ isCoarseImageWeight (MX := MY) (πX := πY)
        (qMX := MY.hom.hom) (αX := Iso.refl SY)
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) rfl hqMYp sY' hgoodY w.1 m := by
    intro w
    exact existsCoarseImageWeightPos hY πY hπY B hk hqMYp hgoodY πMY hπMYB w.1
      ⟨πWY w, hπWYB w⟩
  have hmY : ∀ w : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      0 < Classical.choose (hmYall w) ∧ isCoarseImageWeight (MX := MY) (πX := πY)
        (qMX := MY.hom.hom) (αX := Iso.refl SY)
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) rfl hqMYp sY' hgoodY w.1
        (Classical.choose (hmYall w)) :=
    fun w => Classical.choose_spec (hmYall w)
  have hmZall : ∀ w : {W : IntegralClosedSubstack Z //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      ∃ m : ℚ, 0 < m ∧ isCoarseImageWeight (MX := MZ) (πX := πZ)
        (qMX := MZ.hom.hom) (αX := Iso.refl SZ)
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) rfl hqMZp sZ' hgoodZ w.1 m := by
    intro w
    exact existsCoarseImageWeightPos hZ πZ hπZ B hk hqMZp hgoodZ πMZ hπMZB w.1
      ⟨πWZ w, hπWZB w⟩
  have hmZ : ∀ w : {W : IntegralClosedSubstack Z //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      0 < Classical.choose (hmZall w) ∧ isCoarseImageWeight (MX := MZ) (πX := πZ)
        (qMX := MZ.hom.hom) (αX := Iso.refl SZ)
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) rfl hqMZp sZ' hgoodZ w.1
        (Classical.choose (hmZall w)) :=
    fun w => Classical.choose_spec (hmZall w)
  have hdiag : ∀ {F G : SchemePresheaf.{u}}
      {qF : F ⟶ yoneda.obj (Spec (CommRingCat.of K))}
      {qG : G ⟶ yoneda.obj (Spec (CommRingCat.of K))}
      {φ : F ⟶ G} {hφ : φ ≫ qG = qF}
      {eF : @Homeomorph (Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F qF).toFunctor)
        (Points F)
        (Stacks.AlgebraicGeometry.Space.pointTopology B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F qF).toFunctor)
        inferInstance}
      {eG : @Homeomorph (Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk G qG).toFunctor)
        (Points G)
        (Stacks.AlgebraicGeometry.Space.pointTopology B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk G qG).toFunctor)
        inferInstance}
      (heF : ∀ p : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F qF).toFunctor,
        eF (p.class B (Spec (CommRingCat.of K)) hk _) =
          Points.mk ⟨Spec (CommRingCat.of p.carrier),
            ⟨CommRingCat.of p.carrier, Field.toIsField p.carrier, ⟨Iso.refl _⟩⟩, p.value.1⟩)
      (heG : ∀ p : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk G qG).toFunctor,
        eG (p.class B (Spec (CommRingCat.of K)) hk _) =
          Points.mk ⟨Spec (CommRingCat.of p.carrier),
            ⟨CommRingCat.of p.carrier, Field.toIsField p.carrier, ⟨Iso.refl _⟩⟩, p.value.1⟩)
      (t : Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F qF).toFunctor),
      eG (Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk _
          (StacksBridge.spaceRestrictionMap φ hφ) t) = Points.map φ (eF t) := by
    intro F G qF qG φ hφ eF eG heF heG t
    obtain ⟨p, rfl⟩ := Quot.exists_rep t
    rw [Stacks.AlgebraicGeometry.Space.pointsMap_class, heF p, heG, Points.map_mk]
    congr
    exact StacksBridge.spaceRestrictionMap_app φ hφ _ p.value
  have hcommP : ∀ x : dmFiniteTypeProperStacks.points X.X,
      Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk SX f (eX x) =
        eY (HodgeAtoms.Stack.stackPointsMap p.left x) := by
    intro x
    apply eRY.injective
    have hL : eRY (Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk SX f
        (eX x)) = Points.map fM.hom (eXc x) := by
      have hd : eRY (Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk SX f
          (eX x)) = Points.map fM.hom (eRX (eX x)) := hdiag heRX heRY (eX x)
      have he : eRX (eX x) = eXc x := by
        rw [heXdef]
        simp
      exact hd.trans (congrArg (Points.map fM.hom) he)
    have hR : eRY (eY (HodgeAtoms.Stack.stackPointsMap p.left x)) =
        eYc (HodgeAtoms.Stack.stackPointsMap p.left x) := by
      rw [heYdef]
      simp
    rw [hL, hR]
    exact spaceCoarseCoreData_hfun πX πY p fM hsqX heXc heYc x
  have hcommQ : ∀ x : dmFiniteTypeProperStacks.points Y.X,
      Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk SY g (eY x) =
        eZ (HodgeAtoms.Stack.stackPointsMap q.left x) := by
    intro x
    apply eRZ.injective
    have hL : eRZ (Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk SY g
        (eY x)) = Points.map gM.hom (eYc x) := by
      have hd : eRZ (Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk SY g
          (eY x)) = Points.map gM.hom (eRY (eY x)) := hdiag heRY heRZ (eY x)
      have he : eRY (eY x) = eYc x := by
        rw [heYdef]
        simp
      exact hd.trans (congrArg (Points.map gM.hom) he)
    have hR : eRZ (eZ (HodgeAtoms.Stack.stackPointsMap q.left x)) =
        eZc (HodgeAtoms.Stack.stackPointsMap q.left x) := by
      rw [heZdef]
      simp
    rw [hL, hR]
    exact spaceCoarseCoreData_hfun πY πZ q gM hsqY heYc heZc x
  have hcommFG : ∀ x : dmFiniteTypeProperStacks.points X.X,
      Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk SX (f ≫ g) (eX x) =
        eZ (HodgeAtoms.Stack.stackPointsMap
          (show X.toOver ⟶ Z.toOver from p ≫ q).left x) := by
    intro x
    rw [Stacks.AlgebraicGeometry.Space.pointsMap_comp]
    simp only [Function.comp_apply]
    rw [hcommP x, hcommQ]
    congr 1
    exact congrFun (stackPointsMap_comp_of_iso p.left q.left
      (show X.toOver ⟶ Z.toOver from p ≫ q).left (Iso.refl _)) x
  have hfinX : ∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) sX' m),
      Function.HasFiniteSupport α.val := by
    intro m α
    haveI : CompactSpace (Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk SX) :=
      hcompX
    exact Stacks.AlgebraicGeometry.Space.finite_support_of_compactSpace
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) sX' m α
  have hfinY : ∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) sY' m),
      Function.HasFiniteSupport α.val := by
    intro m α
    haveI : CompactSpace (Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk SY) :=
      hcompY
    exact Stacks.AlgebraicGeometry.Space.finite_support_of_compactSpace
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) sY' m α
  have hfinZ : ∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) sZ' m),
      Function.HasFiniteSupport α.val := by
    intro m α
    haveI : CompactSpace (Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk SZ) :=
      hcompZ
    exact Stacks.AlgebraicGeometry.Space.finite_support_of_compactSpace
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) sZ' m α
  refine ⟨Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk, SX, SY, SZ, sX', sY', sZ',
    hgoodX, hgoodY, hgoodZ, f, g, hfB, hgB, hfgB, hidB, hf, hg, hfg, hid, ιX, ιY, ιZ,
    eX, eY, eZ, hJac, hδ0, rfl, MX, MY, MZ, πX, πY, πZ, hπX, hπY, hπZ,
    MX.hom.hom, MY.hom.hom, MZ.hom.hom, hqMXp, hqMYp, hqMZp, fM, gM, hfMbase, hgMbase,
    hfgMbase, hcompatM, hcompatG, hcompatFG, Iso.refl SX, Iso.refl SY, Iso.refl SZ,
    hαf, hαg, hαfg, fun w => Classical.choose (hmXall w), fun w => (hmX w).1,
    fun w => (hmX w).2, fun w => Classical.choose (hmYall w), fun w => (hmY w).1,
    fun w => (hmY w).2, fun w => Classical.choose (hmZall w), fun w => (hmZ w).1,
    fun w => (hmZ w).2, spaceCoarseCoreData_rep πX heXc B hk heRX (fun x => by simp [heXdef]), spaceCoarseCoreData_rep πY heYc B hk heRY (fun x => by simp [heYdef]), spaceCoarseCoreData_rep πZ heZc B hk heRZ (fun x => by simp [heZdef]), ?_⟩
  exact ⟨hfinX, hfinY, hfinZ, hqcXid, hιX, hιY, hιZ, hcommP, hcommQ, hcommFG⟩

end HodgeAtoms.Stack
