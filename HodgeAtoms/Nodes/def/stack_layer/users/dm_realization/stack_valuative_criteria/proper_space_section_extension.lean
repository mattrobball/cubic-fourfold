module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_proper
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.ValuativeCriteria
import StacksFrontier.AlgebraicGeometry.Spaces.Valuative.PushDownSolution
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.SmallerBaseRestriction
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.StacksBridge

namespace HodgeAtoms.Stack

universe u

/-- A section over the fraction field of a discrete valuation ring extends uniquely along a
proper morphism of algebraic spaces to the spectrum of the valuation ring. -/
@[blueprint "def.stack_layer.users.dm_realization.stack_valuative_criteria.proper_space_section_extension"]
theorem properSpace_section_extension
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj (Spec (CommRingCat.of R)))
    (π : EtalePresentation F) (hproper : IsProperHom q)
    (ξ : F.obj (op (Spec (CommRingCat.of K))))
    (hξ : q.app (op (Spec (CommRingCat.of K))) ξ =
      Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    ∃! ξR : F.obj (op (Spec (CommRingCat.of R))),
      q.app (op (Spec (CommRingCat.of R))) ξR = 𝟙 (Spec (CommRingCat.of R)) ∧
        F.map (Spec.map (CommRingCat.ofHom (algebraMap R K))).op ξR = ξ := by
  -- A big fppf site containing both spectra and the scheme of the presentation.
  let S₀ : Set Scheme.{u} :=
    Set.range (fun i : Fin 3 => match i with
      | 0 => Spec (CommRingCat.of R)
      | 1 => Spec (CommRingCat.of K)
      | 2 => π.U)
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing S₀
  have hS : B.Contains (Spec (CommRingCat.of R)) := hB _ ⟨0, rfl⟩
  have hKmem : B.Contains (Spec (CommRingCat.of K)) := hB _ ⟨1, rfl⟩
  have hπmem : B.Contains π.U := hB _ ⟨2, rfl⟩
  have hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (Spec (CommRingCat.of R)) hS
      (spaceRestriction B (Spec (CommRingCat.of R)) hS F q).toFunctor :=
    isAlgebraicSpace_spaceRestriction B _ hS F hF q π hπmem
  -- The structural morphism of the restriction is proper over `Spec R`.
  have hproperS : Stacks.AlgebraicGeometry.Space.IsProper B (Spec (CommRingCat.of R)) hS
      (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of R)) hS
        (spaceRestriction B (Spec (CommRingCat.of R)) hS F q).toFunctor) := by
    let U : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of R)) hS := Over.mk (𝟙 (B.obj hS))
    have h := (isProperHom_iff_isProper_spaceRestriction B (Spec (CommRingCat.of R)) hS U
      F hF q π hπmem hG).mp hproper
    have heq := Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B (Spec (CommRingCat.of R))
      (Spec (CommRingCat.of R)) hS hS U.hom ⟨_, hG⟩
    have h2 : Stacks.AlgebraicGeometry.Space.IsProper B (Spec (CommRingCat.of R)) hS
        (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom
          (spaceRestriction B (Spec (CommRingCat.of R)) hS F q).toFunctor) := by
      rw [← heq]
      exact (Stacks.AlgebraicGeometry.Space.isProper_isIso_comp_iff B (Spec (CommRingCat.of R)) hS _ _).mpr h
    exact (Stacks.AlgebraicGeometry.Space.isProper_relocalizeToYoneda_iff B (Spec (CommRingCat.of R))
      (Spec (CommRingCat.of R)) hS hS U.hom _ hG).mp h2
  obtain ⟨hsep, -, huc⟩ := hproperS
  have hqs := Stacks.AlgebraicGeometry.Space.isQuasiSeparated_of_isSeparated B _ hS hsep
  have hexist := Stacks.AlgebraicGeometry.Space.valuativeCriterion_existence_of_isQuasiSeparated_of_universallyClosed
    hG (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ hS (Over.mk (𝟙 (B.obj hS)))) _ hqs huc
  have hliftAll := (Stacks.AlgebraicGeometry.Space.valuativeCriterion_existence_iff_lift_of_isSeparated hG
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ hS (Over.mk (𝟙 (B.obj hS)))) hsep).mp hexist
  -- Maps out of a representable into the terminal representable are unique.
  have hterm : ∀ {X : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of R)) hS}
      (a b : yoneda.obj X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS)))), a = b := by
    intro X a b
    apply yonedaEquiv.injective
    exact Limits.IsTerminal.hom_ext Over.mkIdTerminal _ _
  -- The valuative square of the restricted structural morphism at `ξ`.
  let j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R K))
  let Robj : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of R)) hS :=
    Stacks.AlgebraicGeometry.siteObject B _ hS hS (𝟙 (Spec (CommRingCat.of R)))
  let Kobj : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of R)) hS :=
    Stacks.AlgebraicGeometry.siteObject B _ hS hKmem (j ≫ 𝟙 _)
  let G := (spaceRestriction B (Spec (CommRingCat.of R)) hS F q).toFunctor
  let f : G ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS))) := Stacks.AlgebraicGeometry.Space.toYonedaId B _ hS G
  have hξmem : ξ ∈ (spaceRestriction B (Spec (CommRingCat.of R)) hS F q).obj (op Kobj) := by
    rw [mem_spaceRestriction_iff]
    show q.app (op (Spec (CommRingCat.of K))) ξ = j ≫ 𝟙 _
    rw [hξ, Category.comp_id]
  let ξG : G.obj (op Kobj) := ⟨ξ, hξmem⟩
  let sq : Stacks.AlgebraicGeometry.Space.ValuativeSquare f :=
    { R := R
      K := K
      ring_mem := hS
      field_mem := hKmem
      base := 𝟙 _
      generic := yonedaEquiv.symm ξG
      special := yoneda.map (Over.mkIdTerminal.from Robj)
      comm := hterm _ _ }
  obtain ⟨lift⟩ := hliftAll sq
  have hsub : Subsingleton sq.Lift :=
    Stacks.AlgebraicGeometry.Space.valuativeCriterion_uniqueness_of_isSeparated f hsep sq
  -- The section over `Spec R` coming from the lift.
  let ηG : G.obj (op Robj) := yonedaEquiv lift.map
  let ξR : F.obj (op (Spec (CommRingCat.of R))) := ηG.1
  have hξR1 : q.app (op (Spec (CommRingCat.of R))) ξR = 𝟙 (Spec (CommRingCat.of R)) := by
    have hmem := (mem_spaceRestriction_iff B _ hS F q (op Robj) ηG.1).mp ηG.2
    exact hmem
  have hsqgen : sq.generic = yonedaEquiv.symm ξG := rfl
  have hξR2 : F.map j.op ξR = ξ := by
    have h := congrArg yonedaEquiv lift.generic_comm
    rw [← yonedaEquiv_naturality, hsqgen, Equiv.apply_symm_apply] at h
    have h2 := congrArg Subtype.val h
    exact h2
  refine ⟨ξR, ⟨hξR1, hξR2⟩, ?_⟩
  intro η hη
  -- Every other such section gives a lift of the same square, hence equals `lift`.
  have hηmem : η ∈ (spaceRestriction B (Spec (CommRingCat.of R)) hS F q).obj (op Robj) := by
    rw [mem_spaceRestriction_iff]
    show q.app (op (Spec (CommRingCat.of R))) η = 𝟙 _
    exact hη.1
  let liftη : sq.Lift :=
    { map := yonedaEquiv.symm ⟨η, hηmem⟩
      generic_comm := by
        apply yonedaEquiv.injective
        rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, hsqgen,
          Equiv.apply_symm_apply]
        refine Subtype.ext ?_
        show F.map j.op η = ξ
        exact hη.2
      special_comm := hterm _ _ }
  have hEqL : liftη = lift := @Subsingleton.elim _ hsub liftη lift
  have hmap : liftη.map = lift.map := congrArg _ hEqL
  have h := congrArg yonedaEquiv hmap
  rw [show liftη.map = yonedaEquiv.symm (⟨η, hηmem⟩ : G.obj (op Robj)) from rfl,
    Equiv.apply_symm_apply] at h
  exact congrArg Subtype.val h

end HodgeAtoms.Stack
