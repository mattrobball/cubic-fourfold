module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.component_smooth_opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contract_component
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Outside the exceptional component, a contraction between pointed prestable curves over an
algebraically closed field is injective on points, without requiring equal marking counts. -/
theorem raw_injective_of_notMem_of_contraction {K : Type u} [Field K] [IsAlgClosed K]
    {n m : ℕ} {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    (d : P.total ⟶ Q.total)
    {Z : Set P.total} (_hZ : Z ∈ irreducibleComponents P.total)
    {p : Q.total} (hp : IsClosed ({p} : Set Q.total)) (hpre : d ⁻¹' {p} = Z)
    (_hsurj : Function.Surjective d)
    (hiso : IsIso (d ∣_ (⟨{p}ᶜ, hp.isOpen_compl⟩ : Q.total.Opens)))
    {x y : P.total} (hxy : d x = d y) (hxZ : x ∉ Z) : x = y := by
  let U : Q.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
  have hxU : d x ∈ U := by
    show d x ∈ ({p}ᶜ : Set Q.total)
    rw [Set.mem_compl_singleton_iff]
    intro hxp
    apply hxZ
    have hmem : x ∈ d ⁻¹' ({p} : Set Q.total) := by
      show d x = p
      exact hxp
    rwa [hpre] at hmem
  have hyU : d y ∈ U := by
    rw [← hxy]
    exact hxU
  have hxU' : x ∈ (d ⁻¹ᵁ U : Set P.total) := by
    change d x ∈ (U : Set Q.total)
    exact hxU
  have hyU' : y ∈ (d ⁻¹ᵁ U : Set P.total) := by
    change d y ∈ (U : Set Q.total)
    exact hyU
  have hinj : Function.Injective (⇑(d ∣_ U)) := by
    have : IsIso (d ∣_ U) := hiso
    intro a b hab
    have ha : (CategoryTheory.inv (d ∣_ U)) ((d ∣_ U) a) = a := by
      have h := congrArg (fun φ : (d ⁻¹ᵁ U).toScheme ⟶ (d ⁻¹ᵁ U).toScheme => φ a)
        (CategoryTheory.IsIso.hom_inv_id (d ∣_ U))
      rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
      simpa using h
    have hb : (CategoryTheory.inv (d ∣_ U)) ((d ∣_ U) b) = b := by
      have h := congrArg (fun φ : (d ⁻¹ᵁ U).toScheme ⟶ (d ⁻¹ᵁ U).toScheme => φ b)
        (CategoryTheory.IsIso.hom_inv_id (d ∣_ U))
      rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
      simpa using h
    exact ha.symm.trans ((congrArg (fun z => (CategoryTheory.inv (d ∣_ U)) z) hab).trans hb)
  let a : ↥((d ⁻¹ᵁ U : Set P.total)) := ⟨x, hxU'⟩
  let b : ↥((d ⁻¹ᵁ U : Set P.total)) := ⟨y, hyU'⟩
  have himg : (d ∣_ U) a = (d ∣_ U) b := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe d U a).trans
      (hxy.trans (morphismRestrict_base_coe d U b).symm)
  have hsub : a = b := hinj himg
  exact congrArg Subtype.val hsub

/-- Every irreducible component of the target of a contraction between pointed prestable curves
over an algebraically closed field comes from an irreducible component of the source different
from the exceptional one, without requiring equal marking counts. -/
theorem raw_component_image_of_contraction {K : Type u} [Field K] [IsAlgClosed K]
    {n m : ℕ} {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    (d : P.total ⟶ Q.total) (hd : d ≫ Q.toBase = P.toBase)
    {Z : Set P.total} (hZ : Z ∈ irreducibleComponents P.total)
    {p : Q.total} (hp : IsClosed ({p} : Set Q.total)) (hpre : d ⁻¹' {p} = Z)
    (hsurj : Function.Surjective d)
    (hiso : IsIso (d ∣_ (⟨{p}ᶜ, hp.isOpen_compl⟩ : Q.total.Opens)))
    {C' : Set Q.total} (hC' : C' ∈ irreducibleComponents Q.total) :
    ∃ C ∈ irreducibleComponents P.total, C ≠ Z ∧ d '' C = C' := by
  classical
  obtain ⟨U, hUopen, hUinf, -, hUC', -⟩ :=
    HodgeAtoms.Stack.exists_infinite_open_subset_irreducibleComponent Q.toBase hC'
      (T := (∅ : Set Q.total)) isClosed_empty Set.finite_empty
  have hC'inf : C'.Infinite := hUinf.mono hUC'
  have hC'closed : IsClosed C' := isClosed_of_mem_irreducibleComponents C' hC'
  have hC'closure : closure ({hC'.1.genericPoint} : Set Q.total) = C' :=
    hC'.1.closure_genericPoint hC'closed
  have hη'ne : hC'.1.genericPoint ≠ p := by
    intro hEq
    have hC'eq : C' = {p} := by
      rw [← hC'closure, hEq]
      exact hp.closure_eq
    have hfin : C'.Finite := by
      rw [hC'eq]
      exact Set.finite_singleton p
    exact hC'inf hfin
  obtain ⟨η, hη⟩ := hsurj hC'.1.genericPoint
  have hηZ : η ∉ Z := by
    intro hηmem
    have hηp : η ∈ d ⁻¹' ({p} : Set Q.total) := by rwa [hpre]
    have hdη : d η = p := hηp
    exact hη'ne (hη.symm.trans hdη)
  let C : Set P.total := irreducibleComponent η
  have hC : C ∈ irreducibleComponents P.total := irreducibleComponent_mem_irreducibleComponents η
  have hηC : η ∈ C := mem_irreducibleComponent
  have hCclosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  have hCclosure : closure ({hC.1.genericPoint} : Set P.total) = C :=
    hC.1.closure_genericPoint hCclosed
  let ζ : P.total := hC.1.genericPoint
  have hζC : ζ ∈ C := by
    rw [← hCclosure]
    exact subset_closure (Set.mem_singleton ζ)
  have hspecζη : ζ ⤳ η := (hC.1.isGenericPoint_genericPoint hCclosed).specializes hηC
  have hspecmap : d ζ ⤳ hC'.1.genericPoint := by
    have h := hspecζη.map d.continuous
    rw [hη] at h
    exact h
  haveI : IsProper d := by
    haveI : IsProper (d ≫ Q.toBase) := by
      rw [hd]
      infer_instance
    exact IsProper.of_comp d Q.toBase
  have hclosed : IsClosedMap (⇑d) := Scheme.Hom.isClosedMap d
  have hη'mem : hC'.1.genericPoint ∈ closure ({d ζ} : Set Q.total) := by
    rw [← specializes_iff_mem_closure]
    exact hspecmap
  have hC'sub : C' ⊆ closure ({d ζ} : Set Q.total) := by
    rw [← hC'closure]
    exact closure_minimal (Set.singleton_subset_iff.mpr hη'mem) isClosed_closure
  have hcl_irr : IsIrreducible (closure ({d ζ} : Set Q.total)) :=
    isIrreducible_singleton.closure
  obtain ⟨D, hD, hcl_sub_D⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure ({d ζ} : Set Q.total)) hcl_irr
  have hDclosed : IsClosed D := isClosed_of_mem_irreducibleComponents D hD
  have hη'D : hC'.1.genericPoint ∈ D := by
    exact hcl_sub_D hη'mem
  have hC'subD : C' ⊆ D := by
    rw [← hC'closure]
    exact closure_minimal (Set.singleton_subset_iff.mpr hη'D) hDclosed
  have hDC : D = C' := Set.Subset.antisymm (hC'.2 hD.1 hC'subD) hC'subD
  have hcl_sub : closure ({d ζ} : Set Q.total) ⊆ C' := by
    rw [hDC] at hcl_sub_D
    exact hcl_sub_D
  have hcl_eq : closure ({d ζ} : Set Q.total) = C' :=
    Set.Subset.antisymm hcl_sub hC'sub
  have hdζmem : d ζ ∈ C' := by
    rw [← hcl_eq]
    exact subset_closure (Set.mem_singleton (d ζ))
  have hgen : IsGenericPoint hC'.1.genericPoint C' :=
    hC'.1.isGenericPoint_genericPoint hC'closed
  have hspecback : hC'.1.genericPoint ⤳ d ζ := hgen.specializes hdζmem
  have hT0 : T0Space Q.total := inferInstance
  have hdζ : d ζ = hC'.1.genericPoint :=
    (Specializes.antisymm hspecmap hspecback).eq
  have hCZ : C ≠ Z := by
    intro hCeq
    exact hηZ (hCeq ▸ hηC)
  refine ⟨C, hC, hCZ, ?_⟩
  calc d '' C = d '' closure ({ζ} : Set P.total) := by rw [hCclosure]
    _ = closure (d '' ({ζ} : Set P.total)) :=
        (IsClosedMap.closure_image_eq_of_continuous hclosed d.continuous _).symm
    _ = closure ({d ζ} : Set Q.total) := by rw [Set.image_singleton]
    _ = C' := hcl_eq

/-- On every component different from the exceptional one, a contraction between pointed
prestable curves over an algebraically closed field is injective on points. -/
theorem raw_injectiveOn_component_of_contraction {K : Type u} [Field K] [IsAlgClosed K]
    {n m : ℕ} {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    (hG : HodgeAtoms.Stack.GenusZero P.toBase)
    (d : P.total ⟶ Q.total)
    {Z : Set P.total} (hZ : Z ∈ irreducibleComponents P.total)
    {p : Q.total} (hp : IsClosed ({p} : Set Q.total)) (hpre : d ⁻¹' {p} = Z)
    (hsurj : Function.Surjective d)
    (hiso : IsIso (d ∣_ (⟨{p}ᶜ, hp.isOpen_compl⟩ : Q.total.Opens)))
    {E : Set P.total} (hE : E ∈ irreducibleComponents P.total) (hEZ : E ≠ Z) :
    Set.InjOn d E := by
  intro x hxE y hyE hxy
  by_cases hxZ : x ∈ Z
  · have hxp : d x = p := by
      have hmem : x ∈ d ⁻¹' ({p} : Set Q.total) := by rw [hpre]; exact hxZ
      exact hmem
    have hyp : d y = p := hxy ▸ hxp
    have hyZ : y ∈ Z := by
      have hmem : y ∈ d ⁻¹' ({p} : Set Q.total) := hyp
      rwa [hpre] at hmem
    exact HodgeAtoms.Stack.A1_inter_irreducibleComponents_subsingleton hG hZ hE (Ne.symm hEZ)
      ⟨hxZ, hxE⟩ ⟨hyZ, hyE⟩
  · exact raw_injective_of_notMem_of_contraction d hZ hp hpre hsurj hiso hxy hxZ

/-- The image of an irreducible component different from the exceptional one under a contraction
between pointed prestable curves over an algebraically closed field is an irreducible component. -/
theorem raw_image_component_of_contraction {K : Type u} [Field K] [IsAlgClosed K]
    {n m : ℕ} {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    (d : P.total ⟶ Q.total) (hd : d ≫ Q.toBase = P.toBase)
    {Z : Set P.total} (hZ : Z ∈ irreducibleComponents P.total)
    {p : Q.total} (hp : IsClosed ({p} : Set Q.total)) (hpre : d ⁻¹' {p} = Z)
    (hsurj : Function.Surjective d)
    (hiso : IsIso (d ∣_ (⟨{p}ᶜ, hp.isOpen_compl⟩ : Q.total.Opens)))
    {T : Set P.total} (hT : T ∈ irreducibleComponents P.total) (hTZ : T ≠ Z) :
    d '' T ∈ irreducibleComponents Q.total := by
  classical
  have hirr : IsIrreducible (d '' T) :=
    hT.1.image d d.continuous.continuousOn
  obtain ⟨C', hC', hsub⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (d '' T) hirr
  obtain ⟨C, hC, hCZ, hCeq⟩ :=
    raw_component_image_of_contraction d hd hZ hp hpre hsurj hiso hC'
  have hTclosed : IsClosed T := isClosed_of_mem_irreducibleComponents T hT
  let x : P.total := hT.1.genericPoint
  have hxT : x ∈ T := by
    rw [← hT.1.closure_genericPoint hTclosed]
    exact subset_closure (Set.mem_singleton x)
  have hxZ : x ∉ Z := by
    intro hxZ
    have hTsubZ : T ⊆ Z := by
      rw [← hT.1.closure_genericPoint hTclosed]
      exact closure_minimal (Set.singleton_subset_iff.mpr hxZ)
        (isClosed_of_mem_irreducibleComponents Z hZ)
    exact hTZ (Set.Subset.antisymm hTsubZ (hT.2 hZ.1 hTsubZ))
  have hρx_ne : d x ≠ p := by
    intro hxp
    have hxpre : x ∈ d ⁻¹' ({p} : Set Q.total) := hxp
    rw [hpre] at hxpre
    exact hxZ hxpre
  have hmemC' : d x ∈ C' := hsub ⟨x, hxT, rfl⟩
  have hmemC : d x ∈ d '' C := by
    rw [hCeq]
    exact hmemC'
  obtain ⟨c, hcC, hdc⟩ := hmemC
  have hcZ : c ∉ Z := by
    intro hcZ
    have hcp : d c = p := by
      have hmem : c ∈ d ⁻¹' ({p} : Set Q.total) := by rw [hpre]; exact hcZ
      exact hmem
    exact hρx_ne (hdc.symm.trans hcp)
  have hxc : x = c :=
    raw_injective_of_notMem_of_contraction d hZ hp hpre hsurj hiso
      (hdc.symm.trans rfl) hxZ
  have hTsubC : T ⊆ C := by
    rw [← hT.1.closure_genericPoint hTclosed]
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
      (isClosed_of_mem_irreducibleComponents C hC)
    have hx_eq_c : hT.1.genericPoint = c := hxc
    rw [hx_eq_c]
    exact hcC
  have hTC : T = C := Set.Subset.antisymm hTsubC (hT.2 hC.1 hTsubC)
  rw [hTC, hCeq]
  exact hC'

end HodgeAtoms.Stack

end
