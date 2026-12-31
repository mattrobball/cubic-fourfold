module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjUniversal
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.Conic
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveEmbedding
import StacksFrontier.AlgebraicGeometry.Spaces.C1764Prereq.SchemeGlobalGeneration
import StacksFrontier.AlgebraicGeometry.Blowup.Colength.ModelTransportVanishing
import Mathlib.GroupTheory.CosetCover
import Mathlib.Order.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.nonvanishing_bridge

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MonoidalCategory
open TauCeti.AlgebraicGeometry
open Stacks.GradedSections Stacks.AmpleFiniteAvoidance

universe u

namespace HodgeAtoms

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- Over an affine base, a line bundle whose pullback-pushforward counit is an epimorphism is
globally generated. -/
theorem isGloballyGenerated_of_epi_counit {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (L : InvertibleSheaf X) [QuasiCompact f] [QuasiSeparated f]
    [Epi ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app L.obj)] :
    L.IsGloballyGenerated := by
  rw [InvertibleSheaf.isGloballyGenerated_iff_nonempty_generatingSections]
  obtain ⟨σ⟩ := Stacks.AlgebraicGeometry.C1764Prereq.isGeneratedByGlobalSections_of_isQuasicoherent_spec
    ((Scheme.Modules.pushforward f).obj L.obj)
  obtain ⟨τ⟩ := Stacks.AlgebraicGeometry.Scheme.Modules.nonempty_generatingSections_pullback f _ σ
  let p : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward f).obj L.obj) ⟶ L.obj :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app L.obj
  have hp : Epi p :=
    inferInstanceAs (Epi ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app L.obj))
  exact ⟨@SheafOfModules.GeneratingSections.ofEpi _ _ _ _ _ _ _ _ τ p hp⟩

/-- In a noetherian sober space of dimension at most one, a closed set containing no irreducible
component is finite. -/
theorem finite_of_isClosed_of_forall_not_subset {α : Type*} [TopologicalSpace α]
    [NoetherianSpace α] [QuasiSober α] [T0Space α] (hdim : topologicalKrullDim α ≤ 1)
    {Z : Set α} (hZ : IsClosed Z) (h : ∀ v ∈ irreducibleComponents α, ¬ v ⊆ Z) : Z.Finite := by
  obtain ⟨S, hS, hSirr, hSsup⟩ :=
    NoetherianSpace.exists_finite_set_closeds_irreducible (⟨Z, hZ⟩ : Closeds α)
  have hZeq : Z = ⋃ t ∈ S, (t : Set α) := by
    have h1 : (⟨Z, hZ⟩ : Closeds α) = hS.toFinset.sup id := by
      rw [hSsup, Finset.sup_id_eq_sSup, hS.coe_toFinset]
    have h2 := congrArg (fun c : Closeds α => (c : Set α)) h1
    simpa [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion] using h2
  rw [hZeq]
  refine hS.biUnion fun t ht => ?_
  have htZ : (t : Set α) ⊆ Z := by
    rw [hZeq]
    exact Set.subset_biUnion_of_mem (u := fun t : Closeds α => (t : Set α)) ht
  let T : IrreducibleCloseds α := ⟨t, hSirr t ht, t.isClosed⟩
  have hmin : IsMin T := by
    refine ((Order.krullDim_le_one_iff.1 hdim) T).resolve_right fun hmax => ?_
    obtain ⟨v, hv, htv⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ (hSirr t ht)
    let V : IrreducibleCloseds α := ⟨v, hv.1, isClosed_of_mem_irreducibleComponents v hv⟩
    have hVT : (V : Set α) ⊆ t := hmax (show T ≤ V from htv)
    exact h v hv (hVT.trans htZ)
  have hsub : (t : Set α).Subsingleton := by
    have key : ∀ x ∈ (t : Set α), closure {x} = (t : Set α) := by
      intro x hx
      let C : IrreducibleCloseds α := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
      have hCT : C ≤ T := closure_minimal (Set.singleton_subset_iff.2 hx) t.isClosed
      exact Set.Subset.antisymm hCT (hmin hCT)
    intro x hx y hy
    exact (inseparable_iff_closure_eq.2 ((key x hx).trans (key y hy).symm)).eq
  exact hsub.finite

/-- A globally generated line bundle on a prestable curve over an algebraically closed field has
two sections of its first tensor power whose nonvanishing opens cover the curve. -/
theorem exists_powSections_nvOpen_sup_eq_top {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [PrestableFamily f] (L : InvertibleSheaf X)
    [Stacks.Ample.IsInvertibleModule X L.obj] (hgen : L.IsGloballyGenerated) :
    ∃ s0 s1 : powSections L.obj 1, nvOpen L.obj s0 ⊔ nvOpen L.obj s1 = ⊤ := by
  have hdim : topologicalKrullDim X ≤ 1 :=
    ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field f).mp inferInstance).2
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  letI : Module K Γ(L.obj, ⊤) :=
    Module.compHom _ (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom)
  -- the sections not generating at `p`
  have hW : ∀ p : X, ∃ W : Subspace K Γ(L.obj, ⊤), W ≠ ⊤ ∧
      ∀ s, s ∉ W → p ∈ Stacks.ProjectiveFromSections.nvOpen L.obj s := by
    intro p
    let W : Subspace K Γ(L.obj, ⊤) :=
      { carrier := {s | p ∉ Stacks.ProjectiveFromSections.nvOpen L.obj s}
        zero_mem' := by
          intro hp
          have h0 := Stacks.AlgebraicGeometry.nvOpen_sum_smul_le L.obj (ι := Fin 0)
            (fun i => i.elim0) (fun i => i.elim0)
          rw [Finset.univ_eq_empty, Finset.sum_empty] at h0
          have h1 := h0 hp
          rw [iSup_of_empty] at h1
          exact h1
        add_mem' := by
          intro a b ha hb hp
          have h0 := Stacks.AlgebraicGeometry.nvOpen_sum_smul_le L.obj (ι := Fin 2)
            ![1, 1] ![a, b]
          rw [Fin.sum_univ_two] at h0
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            one_smul] at h0
          obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (h0 hp)
          fin_cases i
          · exact ha hi
          · exact hb hi
        smul_mem' := by
          intro c a ha hp
          exact ha (Stacks.AlgebraicGeometry.nvOpen_smul_le L.obj
            ((((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom) c) a hp) }
    refine ⟨W, fun htop => ?_, fun s hs => not_not.1 hs⟩
    obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.1 hgen p
    have : s ∈ W := htop ▸ Submodule.mem_top
    apply this
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
    show p ∈ Stacks.NonvanishingOpen.nonvanishingOpen X L.obj s
    rw [HodgeAtoms.nonvanishingOpen_eq_nonvanishingLocus]
    exact hs
  choose W hWtop hWmem using hW
  have avoid : ∀ P : Set X, P.Finite → ∃ s : Γ(L.obj, ⊤),
      ∀ p ∈ P, p ∈ Stacks.ProjectiveFromSections.nvOpen L.obj s := by
    intro P hP
    classical
    have htop : ⊤ ∉ hP.toFinset.image W := by
      rw [Finset.mem_image]
      rintro ⟨p, -, hp⟩
      exact hWtop p hp
    have hne := Subspace.biUnion_ne_univ_of_top_notMem htop
    obtain ⟨s, hs⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
    refine ⟨s, fun p hp => hWmem p s fun hsW => hs ?_⟩
    exact Set.mem_biUnion (Finset.mem_image_of_mem W (hP.mem_toFinset.2 hp)) hsW
  have hcomp : (irreducibleComponents X).Finite :=
    NoetherianSpace.finite_irreducibleComponents
  have := hcomp.to_subtype
  obtain ⟨t0, ht0⟩ := avoid (Set.range fun v : irreducibleComponents X => v.2.1.genericPoint)
    (Set.finite_range _)
  have hZfin : ((Stacks.ProjectiveFromSections.nvOpen L.obj t0 : Set X)ᶜ).Finite := by
    refine finite_of_isClosed_of_forall_not_subset hdim
      (Stacks.ProjectiveFromSections.nvOpen L.obj t0).isOpen.isClosed_compl fun v hv hsub => ?_
    have h1 : hv.1.genericPoint ∈ v := by
      have := hv.1.isGenericPoint_genericPoint
        (isClosed_of_mem_irreducibleComponents v hv)
      exact this.mem
    exact hsub h1 (ht0 _ ⟨⟨v, hv⟩, rfl⟩)
  obtain ⟨t1, ht1⟩ := avoid _ hZfin
  have hsec : ∀ t : Γ(L.obj, ⊤), ∃ s : powSections L.obj 1,
      nvOpen L.obj s = Stacks.ProjectiveFromSections.nvOpen L.obj t := by
    intro t
    let e := Stacks.AlgebraicGeometry.MorphismToProjUniversal.unitorPow L.obj
    refine ⟨(Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _).symm
      (e.inv.app ⊤ t), ?_⟩
    have hg : Stacks.SectionProduct.globalSection X (Stacks.TensorPowers.natTensorPow L.obj 1)
        ((Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _).symm (e.inv.app ⊤ t)) =
        e.inv.app ⊤ t :=
      AddEquiv.apply_symm_apply _ _
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
        (Stacks.TensorPowers.natTensorPow L.obj 1) :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso e.symm L.property
    unfold Stacks.AmpleFiniteAvoidance.nvOpen
    rw [hg, HodgeAtoms.nonvanishingOpen_eq_nonvanishingLocus]
    exact (Scheme.Modules.nonvanishingLocus_hom_app e.symm t).trans
      (HodgeAtoms.nonvanishingOpen_eq_nonvanishingLocus L.obj t).symm
  obtain ⟨s0, hs0⟩ := hsec t0
  obtain ⟨s1, hs1⟩ := hsec t1
  refine ⟨s0, s1, ?_⟩
  rw [hs0, hs1, eq_top_iff]
  intro x _
  by_cases hx : x ∈ Stacks.ProjectiveFromSections.nvOpen L.obj t0
  · exact Or.inl hx
  · exact Or.inr (ht1 x hx)

end HodgeAtoms
