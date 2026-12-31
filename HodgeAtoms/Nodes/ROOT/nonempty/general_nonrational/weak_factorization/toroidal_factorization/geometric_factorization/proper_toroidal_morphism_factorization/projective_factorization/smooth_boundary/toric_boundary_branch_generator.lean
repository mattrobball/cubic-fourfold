module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.AtPoint
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormula.MinimalPrimeResidueField
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Algebra.Module.SpanRankOperations
public import Hironaka.Algebra.Local.RegularSystem
public import Hironaka.Algebra.Local.Defs
public import Hironaka.Algebra.RegularSmooth.SmoothAt
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
public import StacksFrontier.AlgebraicGeometry.SmoothAtFiber.Locality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_boundary_is_snc_at_regular
import Hironaka.Resolution.Algebraic.Snc.DictionaryComponents
import Hironaka.Scheme.IdealSheaf.Order.Along
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import Mathlib.RingTheory.Localization.Ideal

public section

open AlgebraicGeometry TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Toric local structure at a regular point: a regular system of parameters of the local
ring whose members cut out every maximal boundary component through the point. -/
private theorem toric_local_structure
    (X : HodgeAtoms.ToricVarietyOver 𝐒) (q : X.X.left)
    [IsRegularLocalRing (X.X.left.presheaf.stalk q)] :
    ∃ (n : ℕ) (z : Fin n → X.X.left.presheaf.stalk q),
      IsLocalRing.IsRegularSystemOfParameters z ∧
      ∀ (E : TopologicalSpace.IrreducibleCloseds X.X.left)
        (hEsub : (E : Set X.X.left) ⊆ (Set.range X.embedding.left)ᶜ)
        (hEmax : Maximal (fun F : TopologicalSpace.IrreducibleCloseds X.X.left =>
          (F : Set X.X.left) ⊆ (Set.range X.embedding.left)ᶜ) E)
        (hqE : q ∈ E),
        ∃ i, ∀ h : E.isIrreducible'.genericPoint ⤳ q,
          Ideal.span {z i} = Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h := by
  obtain ⟨n, z, hz, hP⟩ := toricVarietyOver_boundary_isSncAt_of_isRegularLocalRing X q
  refine ⟨n, z, hz, ?_⟩
  intro E hEsub hEmax hqE
  let Z : Closeds X.X.left :=
    ⟨(Set.range X.embedding.left)ᶜ,
      X.embedding_isOpenImmersion.base_open.isOpen_range.isClosed_compl⟩
  have hEset : (E : Set X.X.left) ⊆ (Z : Set X.X.left) := hEsub
  let η : X.X.left := E.isIrreducible'.genericPoint
  have hgen : IsGenericPoint η (E : Set X.X.left) :=
    E.isIrreducible'.isGenericPoint_genericPoint E.isClosed
  have hcl : closure ({η} : Set X.X.left) = (E : Set X.X.left) := hgen.def
  have hηmax :
      Maximal (fun T : Set X.X.left => T ⊆ (Z : Set X.X.left) ∧ IsIrreducible T) (E : Set X.X.left) := by
    refine ⟨⟨hEset, E.isIrreducible⟩, ?_⟩
    intro T hT hET
    let F : IrreducibleCloseds X.X.left := ⟨closure T, hT.2.closure, isClosed_closure⟩
    have hFsub : (F : Set X.X.left) ⊆ (Set.range X.embedding.left)ᶜ :=
      closure_minimal hT.1 Z.isClosed
    have hle : F ≤ E := hEmax.2 hFsub <| SetLike.coe_subset_coe.mp <| by
      show (E : Set X.X.left) ⊆ closure T
      exact hET.trans subset_closure
    have hFE : (F : Set X.X.left) ⊆ (E : Set X.X.left) :=
      SetLike.coe_subset_coe.mpr hle
    exact subset_closure.trans hFE
  have hηsup : η ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support.genericPoints := by
    rw [Closeds.mem_genericPoints_iff, hcl, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hηmax
  have hstalk_min :=
    Hironaka.Sequence.stalkIdeal_vanishingIdeal_mem_minimalPrimes
      (Scheme.IdealSheafData.vanishingIdeal Z) hηsup (hgen.specializes hqE)
  obtain ⟨i, hi⟩ := hP _ hstalk_min
  refine ⟨i, ?_⟩
  intro h
  have hprime : Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h =
      (Scheme.IdealSheafData.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {η}))) q := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hqU, -⟩ :=
      X.X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ q) isOpen_univ
    let hηU : η ∈ U := h.mem_open U.isOpen hqU
    letI : Algebra (X.X.left.presheaf.obj (Opposite.op U)) (X.X.left.presheaf.stalk q) :=
      (X.X.left.presheaf.germ U q hqU).hom.toAlgebra
    have hloc : IsLocalization.AtPrime (X.X.left.presheaf.stalk q)
        (hU.primeIdealOf (⟨q, hqU⟩ : U)).asIdeal :=
      hU.isLocalization_stalk (⟨q, hqU⟩ : U)
    have hmap :=
      IsLocalization.map_under
        (hU.primeIdealOf (⟨q, hqU⟩ : U)).asIdeal.primeCompl
        (X.X.left.presheaf.stalk q)
        (Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h)
    have hcomap :=
      TauCeti.AlgebraicGeometry.Scheme.comap_germ_comap_stalkSpecializes_maximalIdeal hU hqU h
    rw [Hironaka.Sequence.stalkIdeal_vanishingIdeal_closure_singleton ⟨U, hU⟩ hηU hqU]
    refine hmap.symm.trans ?_
    rw [Ideal.under_def, RingHom.algebraMap_toAlgebra (X.X.left.presheaf.germ U q hqU).hom]
    congr 1
  exact hi.symm.trans hprime.symm

/-- Toric local branch: at a smooth point `q` of a toric variety outside the dense torus,
every maximal irreducible component `E` of the complement of the torus through `q` is cut
out in the local ring at `q` by a single element outside `𝔪_q ^ 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.smooth_boundary.toric_boundary_branch_generator"]
theorem toricBoundary_branch_generator
    (X : HodgeAtoms.ToricVarietyOver 𝐒) (q : X.X.left)
    (hq : Stacks.InfinitesimalLifting.SmoothAt X.X.hom q)
    (hqT : q ∉ Set.range X.embedding.left)
    (E : TopologicalSpace.IrreducibleCloseds X.X.left)
    (hEsub : (E : Set X.X.left) ⊆ (Set.range X.embedding.left)ᶜ)
    (hEmax : Maximal (fun F : TopologicalSpace.IrreducibleCloseds X.X.left =>
      (F : Set X.X.left) ⊆ (Set.range X.embedding.left)ᶜ) E)
    (hqE : q ∈ E) :
    ∃ x : ↥(X.X.left.presheaf.stalk q),
      x ∈ IsLocalRing.maximalIdeal _ ∧ x ∉ (IsLocalRing.maximalIdeal _) ^ 2 ∧
      ∀ h : E.isIrreducible'.genericPoint ⤳ q,
        Ideal.span {x} = Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h := by
  haveI : LocallyOfFiniteType X.X.hom := X.locallyOfFiniteType
  haveI : IsLocallyNoetherian X.X.left := LocallyOfFiniteType.isLocallyNoetherian X.X.hom
  have hregX : IsRegularLocalRing ↥(X.X.left.presheaf.stalk q) := by
    have hmem : q ∈ X.X.hom.smoothLocus := by
      rw [AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_exists_smooth]
      obtain ⟨U, hqU, hU⟩ := hq
      exact ⟨U, hqU, (Stacks.InfinitesimalLifting.smooth_ι_comp_iff_smooth_resLE _ U).mpr hU⟩
    exact AlgebraicGeometry.Scheme.mem_regularLocus.mp
      ((AlgebraicGeometry.Scheme.Hom.mem_regularLocus_iff_mem_smoothLocus _).mpr hmem)
  haveI : IsRegularLocalRing ↥(X.X.left.presheaf.stalk q) := hregX
  obtain ⟨n, z, hz, hE⟩ := toric_local_structure X q
  obtain ⟨i, hi⟩ := hE E hEsub hEmax hqE
  have hzmem : ∀ j, z j ∈ IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q) := by
    intro j
    rw [← hz.1]
    exact Ideal.subset_span (Set.mem_range_self j)
  refine ⟨z i, hzmem i, ?_, fun h => ?_⟩
  · by_contra hi2
    have hi2' : z i ∈ (IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)) ^ 2 := hi2
    have hz0 : (IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)).toCotangent ⟨z i, hzmem i⟩ = 0 :=
      (Ideal.toCotangent_eq_zero _ _).mpr hi2'
    have hspan_sub : Submodule.span (X.X.left.presheaf.stalk q)
        (Set.range fun j => (⟨z j, hzmem j⟩ :
          IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q))) = ⊤ := by
      apply (Submodule.map_injective_of_injective
        (IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)).injective_subtype)
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
      exact hz.1
    have htop : Submodule.span (IsLocalRing.ResidueField (X.X.left.presheaf.stalk q))
        (Set.range ((IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)).toCotangent ∘
          fun j => (⟨z j, hzmem j⟩ :
            IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)))) = ⊤ := by
      rw [Set.range_comp]
      exact (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mpr hspan_sub
    have hrange : Set.range ((IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)).toCotangent ∘
          fun j => (⟨z j, hzmem j⟩ :
            IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)))
        = insert 0 (Set.range fun j : {j // j ≠ i} =>
            (IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)).toCotangent ⟨z j.1, hzmem j.1⟩) := by
      ext y
      constructor
      · rintro ⟨j, rfl⟩
        simp only [Function.comp_apply]
        by_cases hj : j = i
        · subst hj
          simp [hz0]
        · exact Set.mem_insert_iff.mpr (Or.inr ⟨⟨j, hj⟩, rfl⟩)
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨i, hz0⟩
        · exact ⟨j.1, rfl⟩
    have htopw : Submodule.span (IsLocalRing.ResidueField (X.X.left.presheaf.stalk q))
        (Set.range fun j : {j // j ≠ i} =>
          (IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)).toCotangent ⟨z j.1, hzmem j.1⟩) = ⊤ := by
      rw [hrange, Submodule.span_insert_zero] at htop
      exact htop
    have hle := finrank_le_of_span_eq_top htopw
    have hcard : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
      simp
    have hfin : Module.finrank (IsLocalRing.ResidueField (X.X.left.presheaf.stalk q))
        ((IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)).Cotangent) = n :=
      (IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg
        (IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk q)).fg_of_isNoetherianRing).symm.trans
        (IsLocalRing.spanFinrank_maximalIdeal_eq_of_natCast_eq hz.2)
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.2
    rw [hcard] at hle
    omega
  · exact hi h

end HodgeAtoms
