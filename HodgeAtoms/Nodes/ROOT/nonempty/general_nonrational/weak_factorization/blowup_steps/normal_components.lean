module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components"]
theorem normal_components
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    (hnormal : ∀ x : X,
      IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃ (ι : Type u) (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ X),
      (∀ i, IsIntegral (Y i) ∧
        (∀ x : Y i,
          IsDomain ((Y i).presheaf.stalk x) ∧
            IsIntegrallyClosed ((Y i).presheaf.stalk x)) ∧
        IsOpenImmersion (f i) ∧ IsClopen (Set.range (f i))) ∧
      Pairwise (fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) ∧
      (⋃ i, Set.range (f i)) = Set.univ ∧
      Nonempty (IsColimit (Cofan.mk X f)) := by
  classical
  let ι := {T : Set X // T ∈ irreducibleComponents X}
  let I : ι → X.IdealSheafData := fun i =>
    Scheme.IdealSheafData.vanishingIdeal
      ⟨i.1, isClosed_of_mem_irreducibleComponents i.1 i.2⟩
  let Y : ι → Scheme.{u} := fun i => (I i).subscheme
  let f : ∀ i, Y i ⟶ X := fun i => (I i).subschemeι
  have hcomponent (i : ι) := irreducible_component_open_integral X hnormal i.1 i.2
  have hrange (i : ι) : Set.range (f i) = i.1 := by
    change Set.range (I i).subschemeι = i.1
    rw [Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hopen : ∀ i, IsOpenImmersion (f i) := by
    have : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x => (hnormal x).1
    have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun _ => inferInstance
    have : AlgebraicGeometry.IsReduced X := isReduced_of_isReduced_stalk X
    intro i
    let U : X.Opens := ⟨i.1, (hcomponent i).1⟩
    have hsub : Set.range (f i) ⊆ Set.range U.ι := by
      rw [hrange, Scheme.Opens.range_ι]
      exact Set.Subset.rfl
    let g : Y i ⟶ U.toScheme := AlgebraicGeometry.IsOpenImmersion.lift U.ι (f i) hsub
    have hfac : g ≫ U.ι = f i := AlgebraicGeometry.IsOpenImmersion.lift_fac U.ι (f i) hsub
    have : IsPreimmersion (g ≫ U.ι) := by
      rw [hfac]
      change IsPreimmersion (I i).subschemeι
      infer_instance
    have : IsPreimmersion g := IsPreimmersion.of_comp g U.ι
    have hsurj : Function.Surjective g := by
      intro y
      have hy : U.ι y ∈ Set.range (f i) := by
        rw [hrange]
        exact y.property
      obtain ⟨x, hx⟩ := hy
      refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
      calc
        U.ι (g x) = (g ≫ U.ι) x := (Scheme.Hom.comp_apply g U.ι x).symm
        _ = (f i) x := congrArg (fun k : Y i ⟶ X => k x) hfac
        _ = U.ι y := hx
    have : Surjective g := ⟨hsurj⟩
    have : IsClosedImmersion g := IsClosedImmersion.of_isPreimmersion g (by
      rw [Set.range_eq_univ.mpr hsurj]
      exact isClosed_univ)
    have : AlgebraicGeometry.IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
    have : IsIso g := isIso_of_isClosedImmersion_of_surjective g
    rw [← hfac]
    infer_instance
  let : ∀ i, IsOpenImmersion (f i) := hopen
  have hdisjoint : Pairwise (fun i j : ι => Disjoint i.1 j.1) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hsub : i.1 ⊆ j.1 := by
      have hdense := subset_closure_inter_of_isPreirreducible_of_isOpen
        i.2.1.2 (hcomponent j).1 ⟨x, hxi, hxj⟩
      exact hdense.trans
        ((isClosed_of_mem_irreducibleComponents j.1 j.2).closure_subset_iff.mpr
          Set.inter_subset_right)
    exact hij (Subtype.ext (i.2.eq_of_le j.2.1 hsub))
  have hcover : (⋃ i : ι, Set.range (f i)) = Set.univ := by
    simp only [hrange]
    rw [← Set.sUnion_eq_iUnion, sUnion_irreducibleComponents]
  refine ⟨ι, Y, f, ?_, ?_, hcover, ?_⟩
  · intro i
    refine ⟨(hcomponent i).2.1, (hcomponent i).2.2, hopen i, ?_⟩
    rw [hrange]
    exact ⟨isClosed_of_mem_irreducibleComponents i.1 i.2, (hcomponent i).1⟩
  · simpa only [hrange] using hdisjoint
  · apply AlgebraicGeometry.nonempty_isColimit_cofanMk_of f
    · apply TopologicalSpace.Opens.ext
      simpa only [TopologicalSpace.Opens.coe_iSup, Scheme.Hom.coe_opensRange,
        TopologicalSpace.Opens.coe_top] using hcover
    · intro i j hij
      apply disjoint_iff.mpr
      apply TopologicalSpace.Opens.ext
      simpa only [TopologicalSpace.Opens.coe_inf, Scheme.Hom.coe_opensRange,
        TopologicalSpace.Opens.coe_bot, hrange] using
        Set.disjoint_iff_inter_eq_empty.mp (hdisjoint hij)
