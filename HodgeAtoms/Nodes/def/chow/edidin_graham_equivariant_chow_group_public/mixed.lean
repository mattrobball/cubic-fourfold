module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.edidinGrahamMixedQuotient
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) Point


/-- The mixed space for the chosen pair. -/
def EdidinGrahamStablePair.mixed {t : ℕ} {v d : ℤ} {Q : StackOver S}
    (a : EdidinGrahamStablePair (K := K) t v d) (q : StackOver.Hom Q (BT t)) :
    StackOver S :=
  edidinGrahamMixedQuotient (G := T t) (B := a.pair.quotient) (Q := Q)
    q a.pair.torsorObject a.classifying a.classifies

/-- Projection of the mixed space to the action quotient. -/
def EdidinGrahamStablePair.toQuotient {t : ℕ} {v d : ℤ} {Q : StackOver S}
    (a : EdidinGrahamStablePair (K := K) t v d) (q : StackOver.Hom Q (BT t)) :
    StackOver.Hom (a.mixed q) Q :=
  StackOver.twoFibreProductFst q a.classifying

/-- The common comparison space for two good pairs. -/
def EdidinGrahamStablePair.common {t : ℕ} {v d : ℤ} {Q : StackOver S}
    (a b : EdidinGrahamStablePair (K := K) t v d) (q : StackOver.Hom Q (BT t)) :
    StackOver S :=
  StackOver.twoFibreProduct (a.toQuotient q) (b.toQuotient q)

/-- First projection of the common comparison space. -/
def EdidinGrahamStablePair.commonFst {t : ℕ} {v d : ℤ} {Q : StackOver S}
    (a b : EdidinGrahamStablePair (K := K) t v d) (q : StackOver.Hom Q (BT t)) :
    StackOver.Hom (a.common b q) (a.mixed q) :=
  StackOver.twoFibreProductFst (a.toQuotient q) (b.toQuotient q)

/-- Let `K` be a field and `T` the split torus of rank `t` over `K`, with classifying stack
`BT = [Spec K/T]`. For stacks `Q` over `Spec K` and a morphism `q : Q → BT`, the second
projection of `common(a,b,q)` is a morphism to `mixed(b,q)`, the second projection of the
2-fibre product of the quotient projections from `mixed(a,q)` and `mixed(b,q)` to `Q`. -/
def EdidinGrahamStablePair.commonSnd {t : ℕ} {v d : ℤ} {Q : StackOver S}
    (a b : EdidinGrahamStablePair (K := K) t v d) (q : StackOver.Hom Q (BT t)) :
    StackOver.Hom (a.common b q) (b.mixed q) :=
  StackOver.twoFibreProductSnd (a.toQuotient q) (b.toQuotient q)

/-- The geometric hypotheses for the flat Chow comparisons of stable-range mixed spaces. -/
structure EdidinGrahamChowComparisons {t : ℕ} {Q : StackOver S}
    (q : StackOver.Hom Q (BT t)) (v d : ℤ) where
  mixedDM : ∀ a : EdidinGrahamStablePair (K := K) t v d,
    IsSeparatedDMFiniteType (a.mixed q)
  comparisonDM : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
    IsSeparatedDMFiniteType (a.common b q)
  fstFlat : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
    IsFlatMorphismDMStacks (a.commonFst b q).left
  sndFlat : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
    IsFlatMorphismDMStacks (a.commonSnd b q).left
  fstDim : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
    IsPureRelativeDimensionDMStacks (a.commonFst b q).left b.pair.dimension
  sndDim : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
    IsPureRelativeDimensionDMStacks (a.commonSnd b q).left a.pair.dimension

/-- Pullback of the first representative to the common mixed space. -/
def EdidinGrahamChowComparisons.fstPullback {t : ℕ} {v d : ℤ} {Q : StackOver S}
    {q : StackOver.Hom Q (BT t)} (h : EdidinGrahamChowComparisons q v d)
    (a b : EdidinGrahamStablePair (K := K) t v d) :
    rationalChowGroup (a.mixed q).X (v + a.pair.dimension - t) →ₗ[ℚ]
      rationalChowGroup
        (a.common b q).X
        (v + a.pair.dimension - t + b.pair.dimension) :=
  rationalChowFlatPullback (h.comparisonDM a b) (h.mixedDM a)
    (a.commonFst b q)
    (h.fstFlat a b) b.pair.dimension (h.fstDim a b) _

/-- Pullback of the second representative to the same Chow degree on the common mixed space. -/
def EdidinGrahamChowComparisons.sndPullback {t : ℕ} {v d : ℤ} {Q : StackOver S}
    {q : StackOver.Hom Q (BT t)} (h : EdidinGrahamChowComparisons q v d)
    (a b : EdidinGrahamStablePair (K := K) t v d) :
    rationalChowGroup (b.mixed q).X (v + b.pair.dimension - t) →ₗ[ℚ]
      rationalChowGroup
        (a.common b q).X
        (v + a.pair.dimension - t + b.pair.dimension) :=
  (rationalChowReindex (by ring)).comp
    (rationalChowFlatPullback (h.comparisonDM a b) (h.mixedDM b)
      (a.commonSnd b q)
      (h.sndFlat a b) a.pair.dimension (h.sndDim a b) _)

/-- The stable-range equivariant Chow group as compatible families of mixed-space classes. -/
@[blueprint "edidin_graham_equivariant_chow_group"]
def edidinGrahamEquivariantChowGroup {t : ℕ} {v d : ℤ} {Q : StackOver S}
    {q : StackOver.Hom Q (BT t)}
    (h : EdidinGrahamChowComparisons q v d) :
    Submodule ℚ (∀ a : EdidinGrahamStablePair (K := K) t v d,
      rationalChowGroup (a.mixed q).X (v + a.pair.dimension - t)) where
  carrier := {x | ∀ a b, h.fstPullback a b (x a) = h.sndPullback a b (x b)}
  zero_mem' := by
    simp
  add_mem' := by
    intro x y hx hy a b
    change (h.fstPullback a b) (x a + y a) = (h.sndPullback a b) (x b + y b)
    rw [map_add, map_add, hx a b, hy a b]
  smul_mem' := by
    intro c x hx a b
    change (h.fstPullback a b) (c • x a) = (h.sndPullback a b) (c • x b)
    rw [map_smul, map_smul, hx a b]

end HodgeAtoms.Stack
