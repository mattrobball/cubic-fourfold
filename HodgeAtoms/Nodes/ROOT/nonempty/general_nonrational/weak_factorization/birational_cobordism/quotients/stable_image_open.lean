module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
import TauCeti.Topology.Constructible.Jacobson
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- A stable open is the preimage of its image under a geometric quotient map: with a point it
contains the whole fibre of the quotient map. -/
theorem geometricQuotient_preimage_image_eq
    {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens)
    (stable : letI := ClosedPointAction.action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {Q : Scheme} (q : Q ⟶ 𝐒) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q)
    (geometric : (quotients v normal).2.2.1 U stable q pi)
    (W : V.Opens)
    (stableW : letI := ClosedPointAction.action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W → (u • x).val ∈ W) :
    pi.left ⁻¹' (pi.left '' {x : U.toScheme | x.val ∈ W}) = {x : U.toScheme | x.val ∈ W} := by
  obtain ⟨hint, hsep, hlft, hqc, inv, -, orb, -⟩ := geometric
  let p : U.toScheme ⟶ Q := pi.left
  have hpq : p ≫ q = U.ι ≫ v := Over.w pi
  let A : Set U.toScheme := {x | x.val ∈ W}
  have hAo : IsOpen A := W.isOpen.preimage continuous_subtypeVal
  have hJU : JacobsonSpace U.toScheme := LocallyOfFiniteType.jacobsonSpace (U.ι ≫ v)
  have hJQ : JacobsonSpace Q := LocallyOfFiniteType.jacobsonSpace q
  have hNQ : IsLocallyNoetherian Q := LocallyOfFiniteType.isLocallyNoetherian q
  have hNU : IsLocallyNoetherian U.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ v)
  have hCQ : CompactSpace Q := (quasiCompact_iff_compactSpace q).mp hqc
  have hCV : CompactSpace V := (quasiCompact_iff_compactSpace v).mp inferInstance
  have hNV : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian v
  have hNV' : IsNoetherian V := {}
  have hCU : CompactSpace U.toScheme := by
    have : TopologicalSpace.NoetherianSpace V := inferInstance
    exact isCompact_iff_compactSpace.mp
      (TopologicalSpace.NoetherianSpace.isCompact (U : Set V))
  have hp_lft : LocallyOfFiniteType p := by
    have : LocallyOfFiniteType (p ≫ q) := by rw [hpq]; infer_instance
    exact locallyOfFiniteType_of_comp p q
  have hp_qc : QuasiCompact p := inferInstance
  have hp_fp : LocallyOfFinitePresentation p := inferInstance
  have hAc : Topology.IsConstructible A := by
    have : IsNoetherian U.toScheme := {}
    have : TopologicalSpace.NoetherianSpace U.toScheme := inferInstance
    exact (TopologicalSpace.NoetherianSpace.isCompact A).isConstructible hAo
  change p ⁻¹' (p '' A) = A
  refine (Set.subset_preimage_image _ _).antisymm' ?_
  intro w hw
  by_contra hwA
  have hC : Topology.IsConstructible (p '' A ∩ p '' Aᶜ) :=
    (Scheme.Hom.isConstructible_image p hAc).inter
      (Scheme.Hom.isConstructible_image p hAc.compl)
  obtain ⟨y, ⟨⟨a, haA, hay⟩, ⟨b, hbA, hby⟩⟩, hy⟩ :=
    hC.nonempty_inter_closedPoints ⟨p w, hw, ⟨w, hwA, rfl⟩⟩
  have hfib : IsClosed (p ⁻¹' {y}) := hy.preimage p.continuous
  obtain ⟨a', ⟨ha'A, ha'y⟩, ha'c⟩ := nonempty_inter_closedPoints
    (Z := A ∩ p ⁻¹' {y}) ⟨a, haA, hay⟩ (hAo.isLocallyClosed.inter hfib.isLocallyClosed)
  obtain ⟨b', ⟨hb'A, hb'y⟩, hb'c⟩ := nonempty_inter_closedPoints
    (Z := Aᶜ ∩ p ⁻¹' {y}) ⟨b, hbA, hby⟩
    (hAo.isClosed_compl.isLocallyClosed.inter hfib.isLocallyClosed)
  let := ClosedPointAction.openAction v U stable
  let := ClosedPointAction.action (U.ι ≫ v)
  let := ClosedPointAction.action v
  obtain ⟨x, hx, horb⟩ := orb ⟨y, hy⟩
  have h1 : (⟨a', ha'c⟩ : closedPoints U.toScheme) ∈ MulAction.orbit Kˣ x := by
    rw [← horb]; exact ha'y
  have h2 : (⟨b', hb'c⟩ : closedPoints U.toScheme) ∈ MulAction.orbit Kˣ x := by
    rw [← horb]; exact hb'y
  obtain ⟨u, hu⟩ : (⟨b', hb'c⟩ : closedPoints U.toScheme) ∈
      MulAction.orbit Kˣ (⟨a', ha'c⟩ : closedPoints U.toScheme) := by
    rw [MulAction.orbit_eq_iff.mpr h1]; exact h2
  have key := ClosedPointAction.openAction_closedPoints v U stable u ⟨a', ha'c⟩
  apply hb'A
  change U.ι b' ∈ W
  have hb : (u • (⟨a', ha'c⟩ : closedPoints U.toScheme)).val = b' := congrArg Subtype.val hu
  rw [← hb, key]
  apply stableW
  rw [ClosedPointAction.closedPointEquiv_val, Over.comp_left]
  change U.ι (((ClosedPointAction.closedPointEquiv (U.ι ≫ v)).symm ⟨a', ha'c⟩).left
    (IsLocalRing.closedPoint K)) ∈ W
  rw [← ClosedPointAction.closedPointEquiv_val, Equiv.apply_symm_apply]
  exact ha'A

/-- The image of a stable open under a geometric quotient map is open. -/
@[blueprint "geometric_quotient_stable_image_open"]
theorem geometricQuotient_stable_image_isOpen
    {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens)
    (stable : letI := ClosedPointAction.action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {Q : Scheme} (q : Q ⟶ 𝐒) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q)
    (geometric : (quotients v normal).2.2.1 U stable q pi)
    (W : V.Opens)
    (stableW : letI := ClosedPointAction.action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W → (u • x).val ∈ W) :
    IsOpen (pi.left '' {x : U.toScheme | x.val ∈ W}) := by
  have hq : Topology.IsQuotientMap pi.left := geometric.2.2.2.2.2.1
  rw [← hq.isOpen_preimage,
    geometricQuotient_preimage_image_eq v normal U stable q pi geometric W stableW]
  exact W.isOpen.preimage continuous_subtypeVal

end HodgeAtoms
