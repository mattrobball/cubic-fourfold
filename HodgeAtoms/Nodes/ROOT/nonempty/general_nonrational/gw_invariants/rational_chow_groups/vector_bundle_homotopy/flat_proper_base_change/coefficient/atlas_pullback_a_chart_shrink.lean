module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Topology.Sober
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import TauCeti.Topology.Sober
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Shrink a locally Noetherian scheme to the irreducible component of a
generic point: an open subscheme containing the point, in which the point is
generic and every point is a specialization of it, and which is Noetherian.
Step of `flatProperAtlasPullbackAChart`. -/
@[blueprint "stack_flat_proper_atlas_pullback_a_chart_shrink"]
theorem flatProperAtlasPullbackAChartShrink {A : Scheme.{u}}
    (hA : IsLocallyNoetherian A) (a : A) (ha : a ∈ genericPoints A) :
    ∃ (Ω : A.Opens) (haΩ : a ∈ Ω),
      (⟨a, haΩ⟩ : Ω.toScheme) ∈ genericPoints Ω.toScheme ∧
      (∀ y : A, y ∈ Ω → a ⤳ y) ∧ IsNoetherian Ω.toScheme := by
  classical
  haveI : IsLocallyNoetherian A := hA
  obtain ⟨W, hWaff, haW, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : A.Opens)) (x := a) trivial
  haveI : IsNoetherianRing Γ(A, W) := hA.component_noetherian ⟨W, hWaff⟩
  haveI : TopologicalSpace.NoetherianSpace W.toScheme :=
    noetherianSpace_of_isAffineOpen W hWaff
  haveI : IsNoetherian W.toScheme :=
    (AlgebraicGeometry.isNoetherian_iff _).mpr ⟨inferInstance, inferInstance⟩
  set aW : W.toScheme := ⟨a, haW⟩ with haWdef
  have ha' : ∀ y : A, y ⤳ a → y = a := (TauCeti.mem_genericPoints_iff).mp ha
  have haW' : ∀ y : W.toScheme, y ⤳ aW → y = aW := by
    intro y hy
    have hya : W.ι y ⤳ a := hy.map W.ι.continuous
    exact Subtype.ext (ha' _ hya)
  have haWgen : aW ∈ genericPoints W.toScheme :=
    (TauCeti.mem_genericPoints_iff).mpr haW'
  have hC : closure {aW} ∈ irreducibleComponents W.toScheme := haWgen
  set ΩW := W.toScheme.irreducibleComponentOpen (closure {aW}) with hΩWdef
  have haΩW : aW ∈ ΩW := by
    intro hmem
    obtain ⟨C, hCmem, haWC⟩ := Set.mem_sUnion.mp hmem
    obtain ⟨hCcomp, hCne⟩ := hCmem
    rw [Set.mem_singleton_iff] at hCne
    have hCle : C ⊆ closure {aW} :=
      hC.2 hCcomp.1 (closure_minimal (Set.singleton_subset_iff.mpr haWC)
        (isClosed_of_mem_irreducibleComponents C hCcomp))
    exact hCne (Set.Subset.antisymm
      (closure_minimal (Set.singleton_subset_iff.mpr haWC)
        (isClosed_of_mem_irreducibleComponents C hCcomp)) hCle).symm
  set Ω := (ΩW.ι ≫ W.ι).opensRange with hΩdef
  have haΩ : a ∈ Ω :=
    Scheme.Hom.mem_opensRange.mpr ⟨⟨aW, haΩW⟩, rfl⟩
  have hspec : ∀ y : A, y ∈ Ω → a ⤳ y := by
    intro y hy
    obtain ⟨yΩW, hyy⟩ := Scheme.Hom.mem_opensRange.mp hy
    have hyW : ΩW.ι yΩW ∈ closure {aW} :=
      Hironaka.Resolution.mem_of_mem_irreducibleComponentOpen yΩW.2
    have hsp : aW ⤳ ΩW.ι yΩW := specializes_iff_mem_closure.mpr hyW
    have hspA := hsp.map W.ι.continuous
    rw [← hyy]
    exact hspA
  set aΩ : Ω.toScheme := ⟨a, haΩ⟩ with haΩdef
  have hgenΩ : aΩ ∈ genericPoints Ω.toScheme :=
    (TauCeti.mem_genericPoints_iff).mpr (fun y hy => by
      have hyA : Ω.ι y ⤳ a := hy.map Ω.ι.continuous
      exact Subtype.ext (ha' _ hyA))
  have hcompact : CompactSpace Ω.toScheme := by
    haveI : TopologicalSpace.NoetherianSpace ΩW.toScheme :=
      Topology.IsInducing.noetherianSpace ΩW.ι.isOpenEmbedding.isInducing
    haveI : CompactSpace ΩW.toScheme := inferInstance
    have hbij : Function.Bijective ((ΩW.ι ≫ W.ι).isoOpensRange.hom) := by
      constructor
      · intro y₁ y₂ hy
        have h2 : (ΩW.ι ≫ W.ι).isoOpensRange.inv
            ((ΩW.ι ≫ W.ι).isoOpensRange.hom y₁) =
          (ΩW.ι ≫ W.ι).isoOpensRange.inv
            ((ΩW.ι ≫ W.ι).isoOpensRange.hom y₂) := congrArg _ hy
        have e1 : ((ΩW.ι ≫ W.ι).isoOpensRange.hom ≫
            (ΩW.ι ≫ W.ι).isoOpensRange.inv) y₁ = y₁ := by
          rw [(ΩW.ι ≫ W.ι).isoOpensRange.hom_inv_id]
          rfl
        have e2 : ((ΩW.ι ≫ W.ι).isoOpensRange.hom ≫
            (ΩW.ι ≫ W.ι).isoOpensRange.inv) y₂ = y₂ := by
          rw [(ΩW.ι ≫ W.ι).isoOpensRange.hom_inv_id]
          rfl
        rw [Scheme.Hom.comp_apply] at e1 e2
        rw [e1, e2] at h2
        exact h2
      · intro y
        refine ⟨(ΩW.ι ≫ W.ι).isoOpensRange.inv y, ?_⟩
        have e : ((ΩW.ι ≫ W.ι).isoOpensRange.inv ≫
            (ΩW.ι ≫ W.ι).isoOpensRange.hom) y = y := by
          rw [(ΩW.ι ≫ W.ι).isoOpensRange.inv_hom_id]
          rfl
        rw [Scheme.Hom.comp_apply] at e
        exact e
    refine ⟨?_⟩
    rw [show (Set.univ : Set Ω.toScheme) =
        Set.range ((ΩW.ι ≫ W.ι).isoOpensRange.hom) from
        (Set.range_eq_univ.mpr hbij.2).symm]
    exact isCompact_range (ΩW.ι ≫ W.ι).isoOpensRange.hom.continuous
  haveI : CompactSpace Ω.toScheme := hcompact
  exact ⟨Ω, haΩ, hgenΩ, hspec,
    (AlgebraicGeometry.isNoetherian_iff _).mpr ⟨inferInstance, inferInstance⟩⟩

end HodgeAtoms.Stack
