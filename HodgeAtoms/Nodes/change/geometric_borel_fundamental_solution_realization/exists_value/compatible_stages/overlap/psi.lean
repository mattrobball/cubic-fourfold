module

public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.unique
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Capping with the cotangent line at a marking preserves equality of the pullbacks of two classes
on two mixed spaces to their common comparison space. -/
theorem commonFst_psi_eq_commonSnd_psi
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X Y.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) {v d : ℤ}
    (a c : EdidinGrahamStablePair (K := ℂ) r v d) (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let q := stackActionQuotientForget GTor(r) X.stack X.action
    ∀ (h : EdidinGrahamChowComparisons q v d)
      (La Lc : StackFiniteLocallyFreeModule (stackActionQuotient GTor(r) X.stack X.action).X)
      (_ : IsStableMapQuotientMarkedLine Y T hT n β ρ i La)
      (_ : IsStableMapQuotientMarkedLine Y T hT n β ρ i Lc)
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (a.mixed q).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left La))]
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (c.mixed q).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (c.toQuotient q).left Lc))]
      (k k' : ℤ) (x : rationalChowGroup (a.mixed q).X k) (x' : rationalChowGroup (c.mixed q).X k')
      (e : k + c.pair.dimension = k' + a.pair.dimension)
      (e' : k - 1 + c.pair.dimension = k' - 1 + a.pair.dimension)
      (_ : rationalChowReindex e (rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a)
          (a.commonFst c q) (h.fstFlat a c) c.pair.dimension (h.fstDim a c) k x) =
        rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM c)
          (a.commonSnd c q) (h.sndFlat a c) a.pair.dimension (h.sndDim a c) k' x'),
      rationalChowReindex e' (rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a)
          (a.commonFst c q) (h.fstFlat a c) c.pair.dimension (h.fstDim a c) (k - 1)
          (firstChernChowOperation (a.mixed q) (h.mixedDM a)
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left La)) k x)) =
        rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM c)
          (a.commonSnd c q) (h.sndFlat a c) a.pair.dimension (h.sndDim a c) (k' - 1)
          (firstChernChowOperation (c.mixed q) (h.mixedDM c)
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (c.toQuotient q).left Lc)) k' x') := by
  intro X q h La Lc hLa hLc hLaInv hLcInv k k' x x' e e' hx
  have hLaInvI := hLaInv
  have hLcInvI := hLcInv
  let pa := (a.toQuotient q).left
  let pc := (c.toQuotient q).left
  let g1 := a.commonFst c q
  let g2 := a.commonSnd c q
  let Ba := stackFiniteLocallyFree_pullback pa La
  let Bc := stackFiniteLocallyFree_pullback pc Lc
  let P1 := stackFiniteLocallyFree_pullback g1.left Ba
  let P2 := stackFiniteLocallyFree_pullback g2.left Bc
  let p1 := g1.left.vcomp pa
  let p2 := g2.left.vcomp pc
  let Q1a := stackFiniteLocallyFree_pullback p1 La
  let Q1c := stackFiniteLocallyFree_pullback p1 Lc

  -- Invertibility of the pulled-back modules on the common space.
  have hInvP1 : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (a.common c q).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale P1) := by
    obtain ⟨eiso⟩ := stackFiniteLocallyFree_toEtale_pullback_iso
      g1.left (h.mixedDM a).1 (h.comparisonDM a c).1
      (stackFiniteLocallyFree_pullback pa La)
    refine TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} eiso (h := ?_)
    exact isInvertible_rationalSectionPullbackTarget
      g1.left (h.comparisonDM a c).1 (h.mixedDM a).1
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback pa La))
      hLaInv
  have hInvP2 : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (a.common c q).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale P2) := by
    obtain ⟨eiso⟩ := stackFiniteLocallyFree_toEtale_pullback_iso
      g2.left (h.mixedDM c).1 (h.comparisonDM a c).1
      (stackFiniteLocallyFree_pullback pc Lc)
    refine TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} eiso (h := ?_)
    exact isInvertible_rationalSectionPullbackTarget
      g2.left (h.comparisonDM a c).1 (h.mixedDM c).1
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback pc Lc))
      hLcInv

  -- Comparison of the two pullbacks along the two projections of the 2-fibre product.
  let eP1Q1a : P1.carrier ≅ Q1a.carrier :=
    stackFiniteLocallyFree_pullbackCompIso g1.left pa La
  have σ : @Iso _ Pseudofunctor.StrongTrans.homCategory p1 p2 :=
    TauCeti.Stack.twoFiberProduct.iso pa pc
  obtain ⟨eP2Q1c⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
    g2.left pc p1 σ.symm Lc
  have hInvQ1a : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (a.common c q).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale Q1a) := by
    obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso eP1Q1a
    exact TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} e (h := hInvP1)
  have hInvQ1c : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (a.common c q).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale Q1c) := by
    obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso eP2Q1c
    exact TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} e (h := hInvP2)

  -- Equality of the first Chern operations of the two marked lines on the common space.
  let m0 : ℤ := k' + (a.pair.dimension : ℤ)
  have h1 : firstChernChowOperation (a.common c q) (h.comparisonDM a c)
        (stackFiniteLocallyFree_toEtale P1) m0 =
      firstChernChowOperation (a.common c q) (h.comparisonDM a c)
        (stackFiniteLocallyFree_toEtale Q1a) m0 := by
    obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso eP1Q1a
    exact firstChernChowOperation_iso (a.common c q) (h.comparisonDM a c)
      (stackFiniteLocallyFree_toEtale P1) (stackFiniteLocallyFree_toEtale Q1a) e m0
  have h2 : firstChernChowOperation (a.common c q) (h.comparisonDM a c)
        (stackFiniteLocallyFree_toEtale Q1a) m0 =
      firstChernChowOperation (a.common c q) (h.comparisonDM a c)
        (stackFiniteLocallyFree_toEtale Q1c) m0 := by
    exact isStableMapQuotientMarkedLine_firstChernChowOperation_eq
      Y T hT n β ρ i (a.common c q) (h.comparisonDM a c) p1 hLa hLc m0
  have h3 : firstChernChowOperation (a.common c q) (h.comparisonDM a c)
        (stackFiniteLocallyFree_toEtale Q1c) m0 =
      firstChernChowOperation (a.common c q) (h.comparisonDM a c)
        (stackFiniteLocallyFree_toEtale P2) m0 := by
    obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso eP2Q1c
    exact (firstChernChowOperation_iso (a.common c q) (h.comparisonDM a c)
      (stackFiniteLocallyFree_toEtale P2) (stackFiniteLocallyFree_toEtale Q1c) e m0).symm
  have hEq := h1.trans (h2.trans h3)

  -- The hypothesis and the two flat-pullback reindex identities.
  let y : rationalChowGroup (a.common c q).X (k + (c.pair.dimension : ℤ)) :=
    rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a)
      (a.commonFst c q) (h.fstFlat a c) c.pair.dimension (h.fstDim a c) k x
  let z : rationalChowGroup (a.common c q).X (k' + (a.pair.dimension : ℤ)) :=
    rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM c)
      (a.commonSnd c q) (h.sndFlat a c) a.pair.dimension (h.sndDim a c) k' x'
  let zA : rationalChowGroup (a.common c q).X (k - 1 + (c.pair.dimension : ℤ)) :=
    rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a)
      (a.commonFst c q) (h.fstFlat a c) c.pair.dimension (h.fstDim a c) (k - 1)
      (firstChernChowOperation (a.mixed q) (h.mixedDM a)
        (stackFiniteLocallyFree_toEtale Ba) k x)
  let zC : rationalChowGroup (a.common c q).X (k' - 1 + (a.pair.dimension : ℤ)) :=
    rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM c)
      (a.commonSnd c q) (h.sndFlat a c) a.pair.dimension (h.sndDim a c) (k' - 1)
      (firstChernChowOperation (c.mixed q) (h.mixedDM c)
        (stackFiniteLocallyFree_toEtale Bc) k' x')
  have h1a : k + (c.pair.dimension : ℤ) - 1 = k - 1 + (c.pair.dimension : ℤ) := by omega
  have h2a : k - 1 + (c.pair.dimension : ℤ) = k - 1 + (c.pair.dimension : ℤ) := rfl
  have h1c : k' + (a.pair.dimension : ℤ) - 1 = k' - 1 + (a.pair.dimension : ℤ) := by omega
  have h2c : k' - 1 + (a.pair.dimension : ℤ) = k' - 1 + (a.pair.dimension : ℤ) := rfl
  have hA := firstChernChowOperation_flatPullback_reindex (K := ℂ)
    (X := a.common c q) (Y := a.mixed q)
    (h.comparisonDM a c) (h.mixedDM a) g1 (h.fstFlat a c)
    c.pair.dimension (h.fstDim a c)
    Ba P1 ⟨Iso.refl (stackFiniteLocallyFree_toEtale P1)⟩
    (m := k) (l := k - 1 + (c.pair.dimension : ℤ)) h1a h2a x
  have hC := firstChernChowOperation_flatPullback_reindex (K := ℂ)
    (X := a.common c q) (Y := c.mixed q)
    (h.comparisonDM a c) (h.mixedDM c) g2 (h.sndFlat a c)
    a.pair.dimension (h.sndDim a c)
    Bc P2 ⟨Iso.refl (stackFiniteLocallyFree_toEtale P2)⟩
    (m := k') (l := k' - 1 + (a.pair.dimension : ℤ)) h1c h2c x'
  let W1 : rationalChowGroup (a.common c q).X (k + (c.pair.dimension : ℤ) - 1) :=
    firstChernChowOperation (a.common c q) (h.comparisonDM a c)
      (stackFiniteLocallyFree_toEtale P1) (k + (c.pair.dimension : ℤ)) y
  let W2 : rationalChowGroup (a.common c q).X (k' + (a.pair.dimension : ℤ) - 1) :=
    firstChernChowOperation (a.common c q) (h.comparisonDM a c)
      (stackFiniteLocallyFree_toEtale P2) (k' + (a.pair.dimension : ℤ)) z
  have h2a_eq : rationalChowReindex h2a zA = zA :=
    (rationalChowReindex_eq_proof h2a rfl zA).trans (rationalChowReindex_rfl zA)
  have h2c_eq : rationalChowReindex h2c zC = zC :=
    (rationalChowReindex_eq_proof h2c rfl zC).trans (rationalChowReindex_rfl zC)
  have hzA : zA = rationalChowReindex h1a W1 := h2a_eq.symm.trans hA.symm
  have hzC : zC = rationalChowReindex h1c W2 := h2c_eq.symm.trans hC.symm
  have htr : rationalChowReindex (X := (a.common c q).X) (e.trans e.symm) y = y :=
    (rationalChowReindex_eq_proof (e.trans e.symm) rfl y).trans (rationalChowReindex_rfl y)
  have hy : y = rationalChowReindex (X := (a.common c q).X) e.symm z := by
    have h := congrArg (fun w => rationalChowReindex (X := (a.common c q).X) e.symm w) hx
    rw [rationalChowReindex_trans_apply e e.symm y] at h
    rwa [htr] at h
  let h' : k' + (a.pair.dimension : ℤ) - 1 = k + (c.pair.dimension : ℤ) - 1 :=
    congrArg (fun t : ℤ => t - 1) e.symm
  have hW1 : W1 = rationalChowReindex h' W2 := by
    calc
      W1 = firstChernChowOperation (a.common c q) (h.comparisonDM a c)
            (stackFiniteLocallyFree_toEtale P1) (k + (c.pair.dimension : ℤ))
            (rationalChowReindex (X := (a.common c q).X) e.symm z) := by
            dsimp only [W1]
            rw [hy]
      _ = rationalChowReindex h' (firstChernChowOperation (a.common c q)
            (h.comparisonDM a c) (stackFiniteLocallyFree_toEtale P1)
            (k' + (a.pair.dimension : ℤ)) z) :=
            firstChernChowOperation_reindex (a.common c q) (h.comparisonDM a c)
              (stackFiniteLocallyFree_toEtale P1) e.symm h' z
      _ = rationalChowReindex h' W2 := by
            dsimp only [W2]
            rw [hEq]
  change rationalChowReindex e' zA = zC
  have hAterm : rationalChowReindex e' zA =
      rationalChowReindex (h'.trans (h1a.trans e')) W2 := by
    calc
      rationalChowReindex e' zA
          = rationalChowReindex e' (rationalChowReindex h1a W1) := by rw [hzA]
      _ = rationalChowReindex (h1a.trans e') W1 :=
            rationalChowReindex_trans_apply h1a e' W1
      _ = rationalChowReindex (h1a.trans e') (rationalChowReindex h' W2) := by rw [hW1]
      _ = rationalChowReindex (h'.trans (h1a.trans e')) W2 :=
            rationalChowReindex_trans_apply h' (h1a.trans e') W2
  rw [hAterm, ← hzC]

end HodgeAtoms.Stack

