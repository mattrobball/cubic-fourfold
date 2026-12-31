module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeAtoms.Nodes.def.stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import StacksFrontier.AlgebraicGeometry.Blowup.StructureSheafPushforward
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCoherentImage.Basic
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.FibreDimensionOneCohomologyVanishing
import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.SpecialFibreIso.FibreCohomology
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness.component_smooth_interior
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization_seminormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_fibre_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contract_component

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- On a geometric fibre over an algebraically closed field `K`, if a morphism `r : X ⟶ Y`
between prestable curves over `Spec K` is an isomorphism on sections over every open and is an
isomorphism away from one closed point `p₀` of `Y`, and if `H¹(X, O_X) = 0`, then
`H¹(Y, O_Y) = 0`. -/
theorem subsingleton_cohomology_one_of_contraction_fibre
    (K : Type u) [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (q : X ⟶ Spec (.of K)) [PrestableFamily q]
    (p : Y ⟶ Spec (.of K)) [PrestableFamily p]
    (r : X ⟶ Y) (hr : r ≫ p = q)
    (hrapp : ∀ W : Y.Opens, IsIso (r.app W))
    {p₀ : Y} (hp₀ : IsClosed ({p₀} : Set Y))
    (hisoU : IsIso (r ∣_ (⟨{p₀}ᶜ, hp₀.isOpen_compl⟩ : Y.Opens)))
    (hH1_X : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit X.ringCatSheaf) 1)) :
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit Y.ringCatSheaf) 1) := by
  have : ∀ W : Y.Opensᵒᵖ, IsIso (r.c.app W) := fun W => hrapp W.unop
  have : IsIso r.c := NatIso.isIso_of_isIso_app r.c
  have hO : IsIso (SheafOfModules.unitToPushforwardObjUnit r.toRingCatSheafHom) :=
    Stacks.AlgebraicGeometry.isIso_unitToPushforwardObjUnit_of_isIso_c r inferInstance
  have : IsProper (r ≫ p) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r p
  have : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 q := by
    have hnd := PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := q)
    have : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 q := hnd.syntomic
    infer_instance
  have hdimX : topologicalKrullDim X ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field q).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian X :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K q
  have : TopologicalSpace.NoetherianSpace X := IsNoetherian.noetherianSpace
  have hdimr : ∀ z : Y, topologicalKrullDim (r.fiber z) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    fun z => (Topology.IsInducing.topologicalKrullDim_le
      (r.fiberι z).isEmbedding.isInducing).trans hdimX
  let U : Y.Opens := ⟨{p₀}ᶜ, hp₀.isOpen_compl⟩
  have hR1' : IsZero (Stacks.AlgebraicGeometry.TopDegreeBaseChange.firstDirectImageStructureSheaf r) := by
    refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_firstDirectImageStructureSheaf_of_isProper
      r hdimr fun z => ?_
    by_cases hzp : z = p₀
    · subst hzp
      have : IsClosedImmersion (Y.fromSpecResidueField z) :=
        AlgebraicGeometry.isClosed_singleton_iff_isClosedImmersion.mp hp₀
      have : IsClosedImmersion (r.fiberι z) := by
        change IsClosedImmersion (pullback.fst r (Y.fromSpecResidueField z))
        infer_instance
      set ι := r.fiberι z with hιdef
      set φ : Stacks.AlgebraicGeometry.Scheme.unitModule X ⟶
          Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardUnit ι :=
        Stacks.AlgebraicGeometry.ClosedImmersionCoherentImage.unitToPushforwardUnit ι with hφdef
      have : Epi φ := by
        rw [hφdef]
        exact Stacks.AlgebraicGeometry.ClosedImmersionCoherentImage.epi_unitToPushforwardUnit ι
      set Sι := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ) with hSιdef
      have hS : Sι.ShortExact :=
        { exact := ShortComplex.exact_of_f_is_kernel Sι (kernelIsKernel φ)
          mono_f := equalizer.ι_mono
          epi_g := inferInstanceAs (Epi φ) }
      have hH2 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (kernel φ) 2) :=
        Stacks.CohomologyVanishing.subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le
          (d := 1) hdimX (by norm_num) ((SheafOfModules.toSheaf X.ringCatSheaf).obj (kernel φ))
      have hX3 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Sι.X₃ 1) :=
        TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₃ hS 1 2 rfl hH1_X hH2
      have hZ : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (SheafOfModules.unit (r.fiber z).ringCatSheaf) 1) := by
        have e := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso ι
          (SheafOfModules.unit (r.fiber z).ringCatSheaf) 1
        refine ⟨fun a b => ?_⟩
        obtain ⟨a', ha'⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective a
        obtain ⟨b', hb'⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective b
        rw [← ha', ← hb']
        congr 1
        exact Subsingleton.elim a' b'
      exact (Stacks.Cohomology.AffineBase.isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup
        (r.fiber z) (SheafOfModules.unit (r.fiber z).ringCatSheaf) 1).mpr
        ((Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
          (r.fiber z) 1 (SheafOfModules.unit (r.fiber z).ringCatSheaf)).mpr hZ)
    · have : IsIso (r ∣_ U) := hisoU
      have hsub_fib : Subsingleton (r.fiber z) := ⟨fun z₁ z₂ => by
        have h1 : r (r.fiberι z z₁) = z := (r.fiberHomeo z z₁).property
        have h2 : r (r.fiberι z z₂) = z := (r.fiberHomeo z z₂).property
        have h1U : r (r.fiberι z z₁) ∈ U := h1.symm ▸ hzp
        have h2U : r (r.fiberι z z₂) ∈ U := h2.symm ▸ hzp
        let a₁ : (r ⁻¹ᵁ U).toScheme := ⟨r.fiberι z z₁, h1U⟩
        let a₂ : (r ⁻¹ᵁ U).toScheme := ⟨r.fiberι z z₂, h2U⟩
        have himg : (r ∣_ U) a₁ = (r ∣_ U) a₂ := Subtype.ext (by
          simpa [morphismRestrict_base_coe] using h1.trans h2.symm)
        exact (r.fiberι z).isEmbedding.injective
          (congrArg Subtype.val ((Scheme.homeoOfIso (asIso (r ∣_ U))).injective himg))⟩
      have hdim0 : topologicalKrullDim (r.fiber z) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
        have : DiscreteTopology (r.fiber z) := inferInstance
        exact_mod_cast topologicalKrullDim_zero_of_discreteTopology _
      exact Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_rightDerivedPlus_moduleGlobalSections_of_topologicalKrullDim_le
        (r.fiber z) (SheafOfModules.unit (r.fiber z).ringCatSheaf) (d := 0) (i := 1) hdim0
        (by norm_num)
  have hR : ∀ m : ℕ, 0 < m → IsZero (((Scheme.Modules.pushforward r).rightDerived m).obj
      (SheafOfModules.unit X.ringCatSheaf)) := by
    intro m hm
    by_cases hm1 : m = 1
    · subst m
      exact (Stacks.Models.SpecialFibreIso.isZero_firstDirectImageStructureSheaf_iff r).mp hR1'
    · exact Stacks.Models.SpecialFibreIso.isZero_rightDerived_unit_of_fiber_dim_le_one
        r hdimr m (by omega)
  exact Stack.subsingleton_cohomology_one_of_isIso_unitToPushforwardObjUnit r hO hR hH1_X

/-- **The markings descend along the contraction.** Let `F` be a genus-zero prestable map with
`n + 1` markings and `(Y, p, c)` a contraction of its source curve over `S` (proper, flat, locally
finitely presented, surjective, an isomorphism on sections after every base change), whose
contracted components on each geometric fibre are precisely the contracted ones containing the last
marking and having three special points (and never the entire fibre). Then the `n` sections
`F.curve.marking i.castSucc ≫ c` of `p : Y ⟶ S` have pairwise disjoint ranges and land inside the
smooth locus of `p`. -/
theorem contraction_markings_descend {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (hgenus : Stack.GenusZero F.curve.toBase)
    {Y : Scheme.{u}} (p : Y ⟶ S) (c : F.curve.total ⟶ Y) (hc : c ≫ p = F.curve.toBase)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] [Surjective c]
    (hcapp : ∀ {T : Scheme.{u}} (g : T ⟶ S) (W : (pullback p g).Opens),
      IsIso ((pullback.map F.curve.toBase g p g c (𝟙 _) (𝟙 _)
        (by simpa using hc.symm) (by simp)).app W))
    (hchar : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (v : Set ↥(F.pullback t).curve.total)
      (hv : v ∈ irreducibleComponents ↥(F.pullback t).curve.total),
      ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
          (by simpa using hc.symm) (by simp)) '' v).Subsingleton ↔
        ((F.pullback t).IsContractedComponent v ∧
          {(F.pullback t).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v ∧
          specialPointCount (F.pullback t).curve hv.1.genericPoint = 3))
    (hnotall : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (v : Set ↥(F.pullback t).curve.total),
      v ∈ irreducibleComponents ↥(F.pullback t).curve.total →
      ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
          (by simpa using hc.symm) (by simp)) '' v).Subsingleton →
        ∃ w ∈ irreducibleComponents ↥(F.pullback t).curve.total, w ≠ v) :
    _root_.Pairwise (Function.onFun Disjoint fun i : Fin n => Set.range (F.curve.marking i.castSucc ≫ c)) ∧
      ∀ i : Fin n, Set.range (F.curve.marking i.castSucc ≫ c) ⊆ (p.smoothLocus : Set Y) := by
  have hprop := contraction_forgotten_mark_fibre_properties F hgenus p c hc hcapp hchar hnotall
  have : PrestableFamily p := hprop.1
  have hdich := hprop.2
  -- Two sections of `p` agreeing at a point `s : S` agree after composition with
  -- `S.fromSpecResidueField s`.
  have hsection_eq : ∀ {σ₁ σ₂ : S ⟶ Y} (h₁ : σ₁ ≫ p = 𝟙 S) (h₂ : σ₂ ≫ p = 𝟙 S)
      {s : S} (hs : σ₁ s = σ₂ s),
      S.fromSpecResidueField s ≫ σ₁ = S.fromSpecResidueField s ≫ σ₂ := by
    intro σ₁ σ₂ h₁ h₂ s hs
    have hp1 : p (σ₁ s) = s := by
      have h := congrArg (fun φ : S ⟶ S => φ s) h₁
      rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
      exact h
    let φ₁ : Y.residueField (σ₁ s) ⟶ S.residueField s := σ₁.residueFieldMap s
    let φ₂ : Y.residueField (σ₁ s) ⟶ S.residueField s :=
      (Y.residueFieldCongr hs).hom ≫ σ₂.residueFieldMap s
    let ψ : S.residueField (p (σ₁ s)) ⟶ Y.residueField (σ₁ s) := p.residueFieldMap (σ₁ s)
    have hψφ1 : ψ ≫ φ₁ = (S.residueFieldCongr hp1).hom := by
      have hc1 : (σ₁ ≫ p).residueFieldMap s = ψ ≫ φ₁ :=
        Scheme.residueFieldMap_comp σ₁ p s
      rw [← hc1]
      have hcongr := Scheme.Hom.residueFieldMap_congr h₁ s
      simpa [Scheme.residueFieldMap_id] using hcongr
    have hψφ2 : ψ ≫ φ₂ = (S.residueFieldCongr hp1).hom := by
      dsimp only [ψ, φ₂]
      rw [← Category.assoc, Scheme.Hom.residueFieldMap_congr' hs, Category.assoc]
      have hc2 : (σ₂ ≫ p).residueFieldMap s = p.residueFieldMap (σ₂ s) ≫ σ₂.residueFieldMap s :=
        Scheme.residueFieldMap_comp σ₂ p s
      rw [← hc2]
      have hcongr := Scheme.Hom.residueFieldMap_congr h₂ s
      rw [hcongr, Scheme.residueFieldMap_id]
      simp only [Scheme.residueFieldCongr, eqToIso.hom]
      have heq_trans : ∀ {A B C : CommRingCat.{u}} (e₁ : A = B) (e₂ : B = C) (e₃ : A = C),
          eqToHom e₁ ≫ eqToHom e₂ ≫ 𝟙 C = eqToHom e₃ := fun e₁ e₂ _ => by
        subst e₁; subst e₂; simp
      apply heq_trans
    have hIso_comp : IsIso (ψ ≫ φ₁) := by
      rw [hψφ1]; infer_instance
    have hsurj : Function.Surjective φ₁.hom := by
      have hbij : Function.Bijective (ψ ≫ φ₁).hom := ConcreteCategory.bijective_of_isIso (ψ ≫ φ₁)
      have hcomp : Function.Surjective (φ₁.hom ∘ ψ.hom) := hbij.2
      exact hcomp.of_comp
    have hbij1 : Function.Bijective φ₁.hom := ⟨RingHom.injective φ₁.hom, hsurj⟩
    have : IsIso φ₁ := (ConcreteCategory.isIso_iff_bijective φ₁).mpr hbij1
    have : IsIso ψ := IsIso.of_isIso_comp_right ψ φ₁
    have hφ : φ₁ = φ₂ := (cancel_epi ψ).mp (hψφ1.trans hψφ2.symm)
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField σ₁ s,
      ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField σ₂ s]
    have hcongrY : Spec.map (Y.residueFieldCongr hs).hom ≫ Y.fromSpecResidueField (σ₁ s) =
        Y.fromSpecResidueField (σ₂ s) :=
      Y.residueFieldCongr_fromSpecResidueField hs
    rw [← hcongrY, ← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map f ≫ Y.fromSpecResidueField (σ₁ s)) hφ
  -- Helper: on any geometric fibre `Fₜ`, any contracted component `E` with `hchar` has at least one
  -- nonsmooth point (since `E` is not the whole connected curve).
  have hhas_node : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (E : Set ↥(F.pullback t).curve.total)
      (hE : E ∈ irreducibleComponents ↥(F.pullback t).curve.total),
      ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
          (by simpa using hc.symm) (by simp)) '' E).Subsingleton →
      ∃ x ∈ E, x ∉ (F.pullback t).curve.toBase.smoothLocus := by
    intro K _ _ t E hE hEsub
    by_contra hno
    push Not at hno
    obtain ⟨w, hw, hwne⟩ := hnotall K t E hE hEsub
    have hI : ConnectedSpace ↥(F.pullback t).curve.total :=
      GeometricallyConnected.connectedSpace_of_subsingleton (F.pullback t).curve.toBase
    have : AlgebraicGeometry.IsNoetherian (F.pullback t).curve.total :=
      Stacks.AlgebraicGeometry.isNoetherian_of_isProper K (F.pullback t).curve.toBase
    have : TopologicalSpace.NoetherianSpace ↥(F.pullback t).curve.total :=
      IsNoetherian.noetherianSpace
    set T' : Set ↥(F.pullback t).curve.total :=
      ⋃₀ (irreducibleComponents ↥(F.pullback t).curve.total \ {E}) with hT'_def
    have hT'cl : IsClosed T' :=
      ((TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset
        Set.sdiff_subset).isClosed_sUnion
        fun D hD => isClosed_of_mem_irreducibleComponents D hD.1
    have hEcl : IsClosed E := isClosed_of_mem_irreducibleComponents E hE
    have hdisj : E ∩ T' = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxE, hxT⟩
      obtain ⟨D, ⟨hD, hDE⟩, hxD⟩ := Set.mem_sUnion.mp hxT
      have hsm : x ∈ (F.pullback t).curve.toBase.smoothLocus := hno x hxE
      exact hDE (Set.mem_singleton_iff.mpr
        (Stack.eq_of_mem_smoothLocus_irreducibleComponents _ hsm hD hE hxD hxE))
    have hcov : E ∪ T' = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨D, hD, hxD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
        isIrreducible_singleton
      by_cases hDE : D = E
      · exact Or.inl (hDE ▸ hxD (Set.mem_singleton x))
      · exact Or.inr (Set.mem_sUnion.mpr ⟨D, ⟨hD, hDE⟩, hxD (Set.mem_singleton x)⟩)
    have hT'ne : T'.Nonempty := by
      obtain ⟨y, hy⟩ := hw.1.nonempty
      exact ⟨y, Set.mem_sUnion.mpr ⟨w, ⟨hw, hwne⟩, hy⟩⟩
    have hclopen := isPreconnected_univ (α := ↥(F.pullback t).curve.total)
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hclopen) E T' hEcl hT'cl
        (by rw [hcov]) (by simpa using hdisj) with h1 | h2
    · obtain ⟨y, hy⟩ := hT'ne
      have : y ∈ E ∩ T' := ⟨h1 trivial, hy⟩
      rw [hdisj] at this; exact this
    · obtain ⟨y, hy⟩ := hE.1.nonempty
      have : y ∈ E ∩ T' := ⟨hy, h2 trivial⟩
      rw [hdisj] at this; exact this
  -- Helper: on a nodal curve over an algebraically closed field `K`, no point lies on three
  -- pairwise distinct irreducible components.
  have hnot_three_comp : ∀ (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
      (f : X ⟶ Spec (.of K)) [PrestableFamily f] {x : X} (hns : x ∉ f.smoothLocus)
      {C₁ C₂ C₃ : Set X},
      C₁ ∈ irreducibleComponents X → C₂ ∈ irreducibleComponents X → C₃ ∈ irreducibleComponents X →
      C₁ ≠ C₂ → C₁ ≠ C₃ → C₂ ≠ C₃ → x ∈ C₁ → x ∈ C₂ → x ∈ C₃ → False := by
    intro K _ _ X f _ x hns C₁ C₂ C₃ hC₁ hC₂ hC₃ h12 h13 h23 hx1 hx2 hx3
    let : X.Over (Spec (.of K)) := ⟨f⟩
    have : PrestableFamily (X ↘ Spec (.of K)) := inferInstanceAs (PrestableFamily f)
    have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
      PrestableFamily.atWorstNodalOfRelativeDimensionOne
    let ν := (X.singularLocus K).blowupToBase
    have : IsFinite ν := X.isFinite_blowupToBase_singularLocus hnodal
    have : Surjective ν := X.surjective_blowupToBase_singularLocus hnodal
    have hlift : ∀ {D : Set X}, D ∈ irreducibleComponents X → x ∈ D →
        ∃ b : (X.singularLocus K).blowup, ν b = x ∧
          ν '' (TauCeti.irreducibleComponentOf b : Set (X.singularLocus K).blowup) = D := by
      intro D hD hxD
      have hDcl : IsClosed D := isClosed_of_mem_irreducibleComponents D hD
      let η : X := hD.1.genericPoint
      obtain ⟨b₀, hb₀⟩ := ν.surjective η
      let u : irreducibleComponents (X.singularLocus K).blowup := TauCeti.irreducibleComponentOf b₀
      have hu_img_irr : IsIrreducible (ν '' (u : Set (X.singularLocus K).blowup)) :=
        u.property.1.image ν ν.continuous.continuousOn
      have hu_img_cl : IsClosed (ν '' (u : Set (X.singularLocus K).blowup)) :=
        ν.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ u.property)
      have hη_in : η ∈ ν '' (u : Set (X.singularLocus K).blowup) :=
        ⟨b₀, TauCeti.mem_irreducibleComponentOf b₀, hb₀⟩
      have hD_sub : D ⊆ ν '' (u : Set (X.singularLocus K).blowup) := by
        rw [← hD.1.closure_genericPoint hDcl]
        exact closure_minimal (Set.singleton_subset_iff.mpr hη_in) hu_img_cl
      have hEq : ν '' (u : Set (X.singularLocus K).blowup) = D :=
        (hD.2 hu_img_irr hD_sub).antisymm hD_sub
      obtain ⟨b, hb_u, hb_eq⟩ := hEq.symm ▸ hxD
      have hbu : TauCeti.irreducibleComponentOf b = u :=
        (TauCeti.AlgebraicGeometry.irreducibleComponentOf_eq_iff).mpr hb_u
      exact ⟨b, hb_eq, hbu.symm ▸ hEq⟩
    obtain ⟨b₁, hb₁x, hb₁D⟩ := hlift hC₁ hx1
    obtain ⟨b₂, hb₂x, hb₂D⟩ := hlift hC₂ hx2
    obtain ⟨b₃, hb₃x, hb₃D⟩ := hlift hC₃ hx3
    have hne12 : b₁ ≠ b₂ := fun h => h12 (hb₁D.symm.trans (h ▸ hb₂D))
    have hne13 : b₁ ≠ b₃ := fun h => h13 (hb₁D.symm.trans (h ▸ hb₃D))
    have hne23 : b₂ ≠ b₃ := fun h => h23 (hb₂D.symm.trans (h ▸ hb₃D))
    let e := X.branchPointEquiv ⟨x, hns⟩
    let i₁ : Fin 2 := e.symm ⟨b₁, hb₁x⟩
    let i₂ : Fin 2 := e.symm ⟨b₂, hb₂x⟩
    let i₃ : Fin 2 := e.symm ⟨b₃, hb₃x⟩
    have hi12 : i₁ ≠ i₂ := fun h =>
      hne12 (congrArg Subtype.val (e.symm.injective h))
    have hi13 : i₁ ≠ i₃ := fun h =>
      hne13 (congrArg Subtype.val (e.symm.injective h))
    have hi23 : i₂ ≠ i₃ := fun h =>
      hne23 (congrArg Subtype.val (e.symm.injective h))
    have hfin2 : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b ≠ c → False := by decide
    exact hfin2 i₁ i₂ i₃ hi12 hi13 hi23
  -- Part 1: Pairwise disjointness of the descended markings.
  refine ⟨?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    have hsec : ∀ k : Fin n, (F.curve.marking k.castSucc ≫ c) ≫ p = 𝟙 S := fun k => by
      rw [Category.assoc, hc, F.curve.marking_comp_toBase]
    have hs_eq : s₁ = s₂ := by
      have e1 : p y = s₁ := by
        rw [← hs₁, ← Scheme.Hom.comp_apply, hsec i]; rfl
      have e2 : p y = s₂ := by
        rw [← hs₂, ← Scheme.Hom.comp_apply, hsec j]; rfl
      exact e1.symm.trans e2
    subst hs_eq
    set K := AlgebraicClosure (S.residueField s₁) with hKdef
    set t : Spec (.of K) ⟶ S := S.fromSpecAlgebraicClosure s₁ with htdef
    have hbase_eq : t ≫ F.curve.marking i.castSucc ≫ c = t ≫ F.curve.marking j.castSucc ≫ c := by
      rw [htdef, Scheme.fromSpecAlgebraicClosure_def, Category.assoc, Category.assoc]
      exact congrArg (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s₁) K)) ≫ ·)
        (hsection_eq (hsec i) (hsec j) (hs₁.trans hs₂.symm))
    set Fₜ := F.pullback t with hFₜdef
    set rₜ : Fₜ.curve.total ⟶ pullback p t :=
      pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)
      with hrₜdef
    have hfst_r : rₜ ≫ pullback.fst p t = pullback.fst F.curve.toBase t ≫ c :=
      Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
    have hsnd_r : rₜ ≫ pullback.snd p t = pullback.snd F.curve.toBase t :=
      (Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _).trans (Category.comp_id _)
    have hmk_fst : ∀ k, Fₜ.curve.marking k ≫ pullback.fst F.curve.toBase t = t ≫ F.curve.marking k :=
      fun k => PointedPrestableFamily.pullback_marking_fst F.curve t k
    have hmk_snd : ∀ k, Fₜ.curve.marking k ≫ pullback.snd F.curve.toBase t = 𝟙 _ :=
      fun k => PointedPrestableFamily.pullback_marking_snd F.curve t k
    have hmr_fst : ∀ k : Fin (n + 1),
        (Fₜ.curve.marking k ≫ rₜ) ≫ pullback.fst p t = t ≫ F.curve.marking k ≫ c := fun k =>
      calc (Fₜ.curve.marking k ≫ rₜ) ≫ pullback.fst p t
          = Fₜ.curve.marking k ≫ (rₜ ≫ pullback.fst p t) := Category.assoc _ _ _
        _ = Fₜ.curve.marking k ≫ (pullback.fst F.curve.toBase t ≫ c) :=
            congrArg (Fₜ.curve.marking k ≫ ·) hfst_r
        _ = (Fₜ.curve.marking k ≫ pullback.fst F.curve.toBase t) ≫ c :=
            (Category.assoc _ _ _).symm
        _ = (t ≫ F.curve.marking k) ≫ c := congrArg (· ≫ c) (hmk_fst k)
        _ = t ≫ F.curve.marking k ≫ c := Category.assoc _ _ _
    have hmr_snd : ∀ k : Fin (n + 1), (Fₜ.curve.marking k ≫ rₜ) ≫ pullback.snd p t = 𝟙 _ := fun k =>
      calc (Fₜ.curve.marking k ≫ rₜ) ≫ pullback.snd p t
          = Fₜ.curve.marking k ≫ (rₜ ≫ pullback.snd p t) := Category.assoc _ _ _
        _ = Fₜ.curve.marking k ≫ pullback.snd F.curve.toBase t :=
            congrArg (Fₜ.curve.marking k ≫ ·) hsnd_r
        _ = 𝟙 _ := hmk_snd k
    have hmr_eq : Fₜ.curve.marking i.castSucc ≫ rₜ = Fₜ.curve.marking j.castSucc ≫ rₜ :=
      pullback.hom_ext ((hmr_fst i.castSucc).trans (hbase_eq.trans (hmr_fst j.castSucc).symm))
        ((hmr_snd i.castSucc).trans (hmr_snd j.castSucc).symm)
    let xi : Fₜ.curve.total := Fₜ.curve.marking i.castSucc (IsLocalRing.closedPoint K)
    let xj : Fₜ.curve.total := Fₜ.curve.marking j.castSucc (IsLocalRing.closedPoint K)
    let xn : Fₜ.curve.total := Fₜ.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)
    have hrxij : rₜ xi = rₜ xj := by
      have h := congrArg (fun φ : Spec (.of K) ⟶ pullback p t => φ (IsLocalRing.closedPoint K))
        hmr_eq
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h.trans (Scheme.Hom.comp_apply _ _ _))
    have hxij_ne : xi ≠ xj := by
      intro h
      exact Set.disjoint_left.mp
        (Fₜ.curve.pairwise_disjoint_range (Fin.castSucc_injective n |>.ne hij))
        ⟨IsLocalRing.closedPoint K, rfl⟩ ⟨IsLocalRing.closedPoint K, h.symm⟩
    have hxin_ne : xi ≠ xn := by
      intro h
      exact Set.disjoint_left.mp
        (Fₜ.curve.pairwise_disjoint_range (Fin.castSucc_lt_last i).ne)
        ⟨IsLocalRing.closedPoint K, rfl⟩ ⟨IsLocalRing.closedPoint K, h.symm⟩
    have hxjn_ne : xj ≠ xn := by
      intro h
      exact Set.disjoint_left.mp
        (Fₜ.curve.pairwise_disjoint_range (Fin.castSucc_lt_last j).ne)
        ⟨IsLocalRing.closedPoint K, rfl⟩ ⟨IsLocalRing.closedPoint K, h.symm⟩
    obtain ⟨hcases, -, hthird⟩ := hdich K t
    rcases hcases with hiso | ⟨E, hE, hEmark, hEspec⟩
    · have : IsIso rₜ := hiso
      exact hxij_ne ((Scheme.homeoOfIso (asIso rₜ)).injective hrxij)
    · obtain ⟨p₀, hp₀, hpre, hsub, hisoU⟩ := hthird E hE hEmark hEspec
      have hpre' : ⇑rₜ ⁻¹' {p₀} = E := hpre
      by_cases hxi_p0 : rₜ xi = p₀
      · have hxiE : xi ∈ E := hpre' ▸ (show rₜ xi = p₀ from hxi_p0)
        have hxjE : xj ∈ E := hpre' ▸ (show rₜ xj = p₀ from hrxij.symm.trans hxi_p0)
        have hxnE : xn ∈ E := hEmark (Set.mem_singleton _)
        obtain ⟨q₀, hq₀E, hq₀ns⟩ := hhas_node K t E hE.mem_irreducibleComponents hsub
        -- Four distinct special points on `E`: `xi, xj, xn, q₀`.
        set Sp : Set Fₜ.curve.total :=
          {z | z ∈ E ∧ (z ∉ Fₜ.curve.toBase.smoothLocus ∨
            ∃ k, z ∈ Set.range (Fₜ.curve.marking k))} with hSp_def
        have : AlgebraicGeometry.IsNoetherian Fₜ.curve.total :=
          Stacks.AlgebraicGeometry.isNoetherian_of_isProper K Fₜ.curve.toBase
        have hSp_card : Sp.ncard = 3 := by
          have h := Stack.specialPointCount_eq_ncard_of_component
            (Stack.A0 Fₜ.curve.toBase
              (Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback F.curve.toBase t) hgenus))
            hE.mem_irreducibleComponents
          exact h.symm.trans hEspec
        have hSp_fin : Sp.Finite := Set.finite_of_ncard_ne_zero (by omega)
        have hq₀_ne_xi : q₀ ≠ xi := fun h => hq₀ns (h ▸
          Fₜ.curve.range_marking_subset_smoothLocus i.castSucc ⟨IsLocalRing.closedPoint K, rfl⟩)
        have hq₀_ne_xj : q₀ ≠ xj := fun h => hq₀ns (h ▸
          Fₜ.curve.range_marking_subset_smoothLocus j.castSucc ⟨IsLocalRing.closedPoint K, rfl⟩)
        have hq₀_ne_xn : q₀ ≠ xn := fun h => hq₀ns (h ▸
          Fₜ.curve.range_marking_subset_smoothLocus (Fin.last n) ⟨IsLocalRing.closedPoint K, rfl⟩)
        have h4 : ({xi, xj, xn, q₀} : Set Fₜ.curve.total) ⊆ Sp := by
          rintro z (rfl | rfl | rfl | rfl)
          · exact ⟨hxiE, Or.inr ⟨i.castSucc, ⟨IsLocalRing.closedPoint K, rfl⟩⟩⟩
          · exact ⟨hxjE, Or.inr ⟨j.castSucc, ⟨IsLocalRing.closedPoint K, rfl⟩⟩⟩
          · exact ⟨hxnE, Or.inr ⟨Fin.last n, ⟨IsLocalRing.closedPoint K, rfl⟩⟩⟩
          · exact ⟨hq₀E, Or.inl hq₀ns⟩
        have hle := Set.ncard_le_ncard h4 hSp_fin
        have hcard4 : ({xi, xj, xn, q₀} : Set Fₜ.curve.total).ncard = 4 := by
          rw [Set.ncard_insert_of_notMem (by simp [hxij_ne, hxin_ne, hq₀_ne_xi.symm]),
            Set.ncard_insert_of_notMem (by simp [hxjn_ne, hq₀_ne_xj.symm]),
            Set.ncard_insert_of_notMem (by simp [hq₀_ne_xn.symm]), Set.ncard_singleton]
        omega
      · -- Both `rₜ xi` and `rₜ xj` avoid `{p₀}`, where `rₜ` is an isomorphism.
        let U : (pullback p t).Opens := ⟨{p₀}ᶜ, hp₀.isOpen_compl⟩
        have : IsIso (pullback.snd rₜ U.ι) := hisoU
        have hfac : rₜ ∣_ U = (pullbackRestrictIsoRestrict rₜ U).inv ≫ pullback.snd rₜ U.ι := by
          rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict rₜ U, ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp]
        have : IsIso (rₜ ∣_ U) := by rw [hfac]; infer_instance
        have h1U : rₜ xi ∈ U := hxi_p0
        have h2U : rₜ xj ∈ U := hrxij ▸ h1U
        let a₁ : (rₜ ⁻¹ᵁ U).toScheme := ⟨xi, h1U⟩
        let a₂ : (rₜ ⁻¹ᵁ U).toScheme := ⟨xj, h2U⟩
        have himg12 : (rₜ ∣_ U) a₁ = (rₜ ∣_ U) a₂ := Subtype.ext (by
          simpa [morphismRestrict_base_coe] using hrxij)
        exact hxij_ne (congrArg Subtype.val ((Scheme.homeoOfIso (asIso (rₜ ∣_ U))).injective himg12))
  -- Part 2: Each descended marking lands in the smooth locus of `p`.
  · intro i y hy
    obtain ⟨s, rfl⟩ := hy
    set K := AlgebraicClosure (S.residueField s) with hKdef
    set t : Spec (.of K) ⟶ S := S.fromSpecAlgebraicClosure s with htdef
    set Fₜ := F.pullback t with hFₜdef
    set rₜ : Fₜ.curve.total ⟶ pullback p t :=
      pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)
      with hrₜdef
    have hrₜ_snd : rₜ ≫ pullback.snd p t = Fₜ.curve.toBase := by
      rw [hrₜdef]
      exact (Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _).trans
        (Category.comp_id _)
    let xi : Fₜ.curve.total := Fₜ.curve.marking i.castSucc (IsLocalRing.closedPoint K)
    let xn : Fₜ.curve.total := Fₜ.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)
    have hxi_sm : xi ∈ Fₜ.curve.toBase.smoothLocus :=
      Fₜ.curve.range_marking_subset_smoothLocus i.castSucc ⟨IsLocalRing.closedPoint K, rfl⟩
    -- Lift `y = (F.curve.marking i.castSucc ≫ c) s` to `rₜ xi` on the geometric fibre.
    have hfst_rxi : pullback.fst p t (rₜ xi) = (F.curve.marking i.castSucc ≫ c) s := by
      have hfst_r : rₜ ≫ pullback.fst p t = pullback.fst F.curve.toBase t ≫ c :=
        Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
      have hmk_fst : Fₜ.curve.marking i.castSucc ≫ pullback.fst F.curve.toBase t =
          t ≫ F.curve.marking i.castSucc :=
        PointedPrestableFamily.pullback_marking_fst F.curve t i.castSucc
      have h1 : (Fₜ.curve.marking i.castSucc ≫ rₜ) ≫ pullback.fst p t =
          t ≫ (F.curve.marking i.castSucc ≫ c) :=
        calc (Fₜ.curve.marking i.castSucc ≫ rₜ) ≫ pullback.fst p t
            = Fₜ.curve.marking i.castSucc ≫ (rₜ ≫ pullback.fst p t) := Category.assoc _ _ _
          _ = Fₜ.curve.marking i.castSucc ≫ (pullback.fst F.curve.toBase t ≫ c) :=
              congrArg (Fₜ.curve.marking i.castSucc ≫ ·) hfst_r
          _ = (Fₜ.curve.marking i.castSucc ≫ pullback.fst F.curve.toBase t) ≫ c :=
              (Category.assoc _ _ _).symm
          _ = (t ≫ F.curve.marking i.castSucc) ≫ c := congrArg (· ≫ c) hmk_fst
          _ = t ≫ (F.curve.marking i.castSucc ≫ c) := Category.assoc _ _ _
      have h2 := congrArg (fun φ : Spec (.of K) ⟶ Y => φ (IsLocalRing.closedPoint K)) h1
      have ht_pt : t (IsLocalRing.closedPoint K) = s := Scheme.fromSpecAlgebraicClosure_apply S s _
      exact (congrArg (⇑(pullback.fst p t))
        (Scheme.Hom.comp_apply (Fₜ.curve.marking i.castSucc) rₜ (IsLocalRing.closedPoint K)).symm).trans
        ((Scheme.Hom.comp_apply (Fₜ.curve.marking i.castSucc ≫ rₜ) (pullback.fst p t)
          (IsLocalRing.closedPoint K)).symm.trans
          (h2.trans ((Scheme.Hom.comp_apply t (F.curve.marking i.castSucc ≫ c)
            (IsLocalRing.closedPoint K)).trans
            (congrArg (⇑(F.curve.marking i.castSucc ≫ c)) ht_pt))))
    -- Reduce smoothness of `p` at `y` to smoothness of the geometric fibre `pullback.snd p t` at `rₜ xi`.
    have hsm_pb := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback p t) (Or.inl inferInstance)
    have hiff_sm : rₜ xi ∈ (pullback.snd p t).smoothLocus ↔
        (F.curve.marking i.castSucc ≫ c) s ∈ p.smoothLocus := by
      have h := congrArg (fun W : (pullback p t).Opens => rₜ xi ∈ W) hsm_pb
      simpa [hfst_rxi] using h
    refine hiff_sm.mp ?_
    obtain ⟨hcases, -, hthird⟩ := hdich K t
    rcases hcases with hiso | ⟨E, hE, hEmark, hEspec⟩
    · have : IsIso rₜ := hiso
      have hsm_iso := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso
        (asIso rₜ) (Iso.refl (Spec (.of K))) Fₜ.curve.toBase (pullback.snd p t)
        (by simpa using hrₜ_snd)
      have h := congrArg (fun W : Fₜ.curve.total.Opens => xi ∈ W) hsm_iso
      exact h.mp hxi_sm
    · obtain ⟨p₀, hp₀, hpre, hsub, hisoU⟩ := hthird E hE hEmark hEspec
      have hpre' : ⇑rₜ ⁻¹' {p₀} = E := hpre
      let U : (pullback p t).Opens := ⟨{p₀}ᶜ, hp₀.isOpen_compl⟩
      have : IsIso (pullback.snd rₜ U.ι) := hisoU
      have hfac : rₜ ∣_ U = (pullbackRestrictIsoRestrict rₜ U).inv ≫ pullback.snd rₜ U.ι := by
        rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict rₜ U, ← Category.assoc,
          Iso.inv_hom_id, Category.id_comp]
      have hisoU_res : IsIso (rₜ ∣_ U) := by rw [hfac]; infer_instance
      by_cases hxi_p0 : rₜ xi = p₀
      · -- `xi ∈ E`: `E` has two distinct smooth marks `xi, xn` and `Sp(E).ncard = 3`, so at most
        -- one node. If `p₀` were not smooth on `Yₜ`, `H¹(Yₜ, O) = 0` gives two distinct
        -- components through `p₀`, whose lifts by `B3` give two distinct components of `Xₜ`
        -- (both ≠ `E`) meeting `E` at that single node, giving three components through one node.
        rw [hxi_p0]
        by_contra hp₀_ns
        have hxiE : xi ∈ E := hpre' ▸ (show rₜ xi = p₀ from hxi_p0)
        have hxnE : xn ∈ E := hEmark (Set.mem_singleton _)
        have hxin_ne : xi ≠ xn := by
          intro h
          exact Set.disjoint_left.mp
            (Fₜ.curve.pairwise_disjoint_range (Fin.castSucc_lt_last i).ne)
            ⟨IsLocalRing.closedPoint K, rfl⟩ ⟨IsLocalRing.closedPoint K, h.symm⟩
        have hgFt : Stack.GenusZero Fₜ.curve.toBase :=
          Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback F.curve.toBase t) hgenus
        have hH1_X : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (SheafOfModules.unit Fₜ.curve.total.ringCatSheaf) 1) :=
          Stack.A0 Fₜ.curve.toBase hgFt
        have hH1_Y : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (SheafOfModules.unit (pullback p t).ringCatSheaf) 1) :=
          subsingleton_cohomology_one_of_contraction_fibre K Fₜ.curve.toBase (pullback.snd p t)
            rₜ hrₜ_snd (hcapp t) hp₀ hisoU_res hH1_X
        have : AlgebraicGeometry.IsNoetherian (pullback p t) :=
          Stacks.AlgebraicGeometry.isNoetherian_of_isProper K (pullback.snd p t)
        have : TopologicalSpace.NoetherianSpace ↥(pullback p t) := IsNoetherian.noetherianSpace
        let D₁ : Set ↥(pullback p t) := irreducibleComponent p₀
        have hD₁ : D₁ ∈ irreducibleComponents ↥(pullback p t) :=
          irreducibleComponent_mem_irreducibleComponents p₀
        have hp₀_D₁ : p₀ ∈ D₁ := mem_irreducibleComponent
        have hD₂_ex : ∃ D₂ ∈ irreducibleComponents ↥(pullback p t), D₂ ≠ D₁ ∧ p₀ ∈ D₂ := by
          by_contra hno
          push Not at hno
          have hfinY : (irreducibleComponents ↥(pullback p t)).Finite :=
            TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
          set T' : Set ↥(pullback p t) :=
            ⋃₀ (irreducibleComponents ↥(pullback p t) \ {D₁}) with hT'
          have hT'cl : IsClosed T' :=
            (hfinY.subset Set.sdiff_subset).isClosed_sUnion
              fun D hD => isClosed_of_mem_irreducibleComponents D hD.1
          have hp₀T' : p₀ ∉ T' := by
            intro hmem
            obtain ⟨D, ⟨hD, hDD₁⟩, hp₀D⟩ := Set.mem_sUnion.mp hmem
            exact hno D hD (fun h => hDD₁ (Set.mem_singleton_iff.mpr h)) hp₀D
          have hclY : closure (T'ᶜ : Set ↥(pullback p t)) = D₁ := by
            rw [hT']
            exact closure_sUnion_irreducibleComponents_sdiff_singleton hfinY D₁ hD₁
          have hcompl : T'ᶜ ⊆ D₁ := hclY ▸ (subset_closure : T'ᶜ ⊆ closure T'ᶜ)
          have hp₀_int : p₀ ∈ interior D₁ := interior_maximal hcompl hT'cl.isOpen_compl hp₀T'
          exact hp₀_ns (Stack.interior_subset_smoothLocus_of_mem_irreducibleComponents K
            (pullback.snd p t) hH1_Y hD₁ hp₀_int)
        obtain ⟨D₂, hD₂, hD₂ne, hp₀_D₂⟩ := hD₂_ex
        -- Lift `D₁, D₂` to two distinct irreducible components `C₁, C₂` of `Fₜ` (both ≠ `E`)
        -- using `B3` on 0-pointed families.
        let A₀ : PointedPrestableFamily (Spec (.of K)) 0 :=
          { total := Fₜ.curve.total
            toBase := Fₜ.curve.toBase
            marking := Fin.elim0
            marking_comp_toBase := fun a => Fin.elim0 a
            pairwise_disjoint_range := fun a => Fin.elim0 a
            range_marking_subset_smoothLocus := fun a => Fin.elim0 a }
        let B₀ : PointedPrestableFamily (Spec (.of K)) 0 :=
          { total := pullback p t
            toBase := pullback.snd p t
            marking := Fin.elim0
            marking_comp_toBase := fun a => Fin.elim0 a
            pairwise_disjoint_range := fun a => Fin.elim0 a
            range_marking_subset_smoothLocus := fun a => Fin.elim0 a }
        let d₀ : A₀ ⟶ B₀ :=
          { hom := rₜ
            hom_comp_toBase := hrₜ_snd
            marking_comp_hom := fun a => Fin.elim0 a }
        have hpb_rₜ : IsPullback (pullback.fst F.curve.toBase t) rₜ c (pullback.fst p t) := by
          have hsq : ∀ {f₁ f₂ : pullback F.curve.toBase t ⟶ Spec (.of K)}
              {g₁ g₂ : F.curve.total ⟶ S} (hf : f₁ = f₂) (hg : g₁ = g₂),
              IsPullback (pullback.fst F.curve.toBase t) f₂ g₂ t →
              IsPullback (pullback.fst F.curve.toBase t) f₁ g₁ t := by
            intro f₁ f₂ g₁ g₂ hf hg h
            subst hf; subst hg; exact h
          exact IsPullback.of_bot
            (hsq hrₜ_snd hc (IsPullback.of_hasPullback F.curve.toBase t))
            (by rw [hrₜdef]; exact (Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _).symm)
            (IsPullback.of_hasPullback p t)
        have : Surjective rₜ := MorphismProperty.of_isPullback hpb_rₜ (inferInstance : Surjective c)
        have hsurj_rₜ : Function.Surjective rₜ := rₜ.surjective
        obtain ⟨C₁, hC₁, hC₁ne, hC₁img⟩ :=
          Stack.B3 d₀ hE.mem_irreducibleComponents hp₀ hpre' hsurj_rₜ hisoU_res hD₁
        obtain ⟨C₂, hC₂, hC₂ne, hC₂img⟩ :=
          Stack.B3 d₀ hE.mem_irreducibleComponents hp₀ hpre' hsurj_rₜ hisoU_res hD₂
        have hC₁C₂ : C₁ ≠ C₂ := fun h => hD₂ne ((hC₂img.symm.trans (h ▸ hC₁img)))
        obtain ⟨q₁, hq₁C₁, hq₁r⟩ := hC₁img ▸ hp₀_D₁
        obtain ⟨q₂, hq₂C₂, hq₂r⟩ := hC₂img ▸ hp₀_D₂
        have hq₁E : q₁ ∈ E := hpre' ▸ (show rₜ q₁ = p₀ from hq₁r)
        have hq₂E : q₂ ∈ E := hpre' ▸ (show rₜ q₂ = p₀ from hq₂r)
        have hq₁ns : q₁ ∉ Fₜ.curve.toBase.smoothLocus := fun hsm =>
          hC₁ne (Stack.eq_of_mem_smoothLocus_irreducibleComponents Fₜ.curve.toBase hsm
            hC₁ hE.mem_irreducibleComponents hq₁C₁ hq₁E)
        have hq₂ns : q₂ ∉ Fₜ.curve.toBase.smoothLocus := fun hsm =>
          hC₂ne (Stack.eq_of_mem_smoothLocus_irreducibleComponents Fₜ.curve.toBase hsm
            hC₂ hE.mem_irreducibleComponents hq₂C₂ hq₂E)
        have : AlgebraicGeometry.IsNoetherian Fₜ.curve.total :=
          Stacks.AlgebraicGeometry.isNoetherian_of_isProper K Fₜ.curve.toBase
        have hq₁₂ : q₁ = q₂ := by
          by_contra hne
          set Sp : Set Fₜ.curve.total :=
            {z | z ∈ E ∧ (z ∉ Fₜ.curve.toBase.smoothLocus ∨
              ∃ k, z ∈ Set.range (Fₜ.curve.marking k))} with hSp_def
          have hSp_card : Sp.ncard = 3 := by
            have h := Stack.specialPointCount_eq_ncard_of_component hH1_X
              hE.mem_irreducibleComponents
            exact h.symm.trans hEspec
          have hSp_fin : Sp.Finite := Set.finite_of_ncard_ne_zero (by omega)
          have hq₁_ne_xi : q₁ ≠ xi := fun h => hq₁ns (h ▸ hxi_sm)
          have hq₁_ne_xn : q₁ ≠ xn := fun h => hq₁ns (h ▸
            Fₜ.curve.range_marking_subset_smoothLocus (Fin.last n) ⟨IsLocalRing.closedPoint K, rfl⟩)
          have hq₂_ne_xi : q₂ ≠ xi := fun h => hq₂ns (h ▸ hxi_sm)
          have hq₂_ne_xn : q₂ ≠ xn := fun h => hq₂ns (h ▸
            Fₜ.curve.range_marking_subset_smoothLocus (Fin.last n) ⟨IsLocalRing.closedPoint K, rfl⟩)
          have h4 : ({xi, xn, q₁, q₂} : Set Fₜ.curve.total) ⊆ Sp := by
            rintro z (rfl | rfl | rfl | rfl)
            · exact ⟨hxiE, Or.inr ⟨i.castSucc, ⟨IsLocalRing.closedPoint K, rfl⟩⟩⟩
            · exact ⟨hxnE, Or.inr ⟨Fin.last n, ⟨IsLocalRing.closedPoint K, rfl⟩⟩⟩
            · exact ⟨hq₁E, Or.inl hq₁ns⟩
            · exact ⟨hq₂E, Or.inl hq₂ns⟩
          have hle := Set.ncard_le_ncard h4 hSp_fin
          have hcard4 : ({xi, xn, q₁, q₂} : Set Fₜ.curve.total).ncard = 4 := by
            rw [Set.ncard_insert_of_notMem (by simp [hxin_ne, hq₁_ne_xi.symm, hq₂_ne_xi.symm]),
              Set.ncard_insert_of_notMem (by simp [hq₁_ne_xn.symm, hq₂_ne_xn.symm]),
              Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]
          omega
        exact hnot_three_comp K Fₜ.curve.toBase hq₁ns hE.mem_irreducibleComponents hC₁ hC₂
          hC₁ne.symm hC₂ne.symm hC₁C₂ hq₁E hq₁C₁ (hq₁₂ ▸ hq₂C₂)
      · -- `rₜ xi ≠ p₀`: `rₜ` is an isomorphism over `U = {p₀}ᶜ`, so `B1` transfers smoothness.
        have : IsIso (rₜ ∣_ U) := hisoU_res
        exact (Stack.B1 rₜ Fₜ.curve.toBase (pullback.snd p t) hrₜ_snd U hxi_p0).mp hxi_sm

end HodgeAtoms
