module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Full
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.BaseDegreeSheafNaturality
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import StacksFrontier.AlgebraicGeometry.Perfect.VanishingHigherDirectImagesBaseChange
import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.SpecialFibreIso.BaseChangeSquares
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import StacksFrontier.AlgebraicGeometry.CurveDegreeInvariance.Morphism
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.StructureSheafMono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.cohomology_long_exact_sequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExamplesSheaves.AdditiveGroupSheafCohomology

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A section of modules over an open disjoint from a set containing the support is zero. -/
theorem eq_zero_section_of_supp_disjoint {X : Scheme.{u}} (F : X.Modules)
    {Z : Set X} (hsupp : Stacks.SheafOfModules.supp F ⊆ Z) {U : X.Opens}
    (hU : ∀ y ∈ U, y ∉ Z) (s : Γ(F, U)) : s = 0 := by
  refine TopCat.Presheaf.section_ext (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) U s 0 ?_
  intro y hy
  haveI : Subsingleton (F.presheaf.stalk y) :=
    Stacks.AlgebraicGeometry.subsingleton_stalk_of_notMem_supp F (fun h => hU y hy (hsupp h))
  exact Subsingleton.elim _ _

/-- The germ map at a point of a finite support set, all of whose points are closed, is
surjective for a module supported in that finite set. -/
theorem germSurjective_of_supp_subset_finite {X : Scheme.{u}} (F : X.Modules)
    {Z : Set X} (hZfin : Z.Finite) (hZclosed : ∀ p ∈ Z, IsClosed ({p} : Set X))
    (hsupp : Stacks.SheafOfModules.supp F ⊆ Z) {p : X} (hpZ : p ∈ Z) :
    Function.Surjective fun s : Γ(F, ⊤) => F.presheaf.germ ⊤ p (Opens.mem_top p) s := by
  have hZp : IsClosed (Z \ {p}) := by
    have heq : Z \ {p} = ⋃ q ∈ Z \ {p}, ({q} : Set X) := by
      ext x
      constructor
      · intro hx
        exact Set.mem_biUnion hx (Set.mem_singleton x)
      · intro hx
        obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
        have : x = q := Set.mem_singleton_iff.mp hxq
        exact this ▸ hq
    rw [heq]
    exact (hZfin.subset Set.diff_subset).isClosed_biUnion
      (fun q hq => hZclosed q (Set.mem_of_mem_diff hq))
  have hzp : IsClosed ({p} : Set X) := hZclosed p hpZ
  intro z
  obtain ⟨V, hpV, s, hs⟩ := F.presheaf.exists_germ_eq z
  set W1 : X.Opens := ⟨(Z \ {p})ᶜ, hZp.isOpen_compl⟩ with hW1def
  set W2 : X.Opens := ⟨({p} : Set X)ᶜ, hzp.isOpen_compl⟩ with hW2def
  set O : Bool → X.Opens := fun c => cond c (V ⊓ W1) W2 with hOdef
  have hOle : ∀ c, O c ≤ ⊤ := fun _ => le_top
  have hpW1 : p ∈ W1 := by
    show p ∈ (Z \ {p})ᶜ
    simp
  have hpO : p ∈ O true := ⟨hpV, hpW1⟩
  set sf : (c : Bool) → Γ(F, O c) := fun c => match c with
    | true => F.presheaf.map (homOfLE inf_le_left).op s
    | false => 0
  have hcover : (⊤ : X.Opens) ≤ ⨆ c, O c := by
    intro y _
    rw [Opens.mem_iSup]
    by_cases hy : y = p
    · exact ⟨true, hy ▸ hpO⟩
    · refine ⟨false, ?_⟩
      show y ∈ ({p} : Set X)ᶜ
      simp [hy]
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf O sf := by
    intro c d
    rcases eq_or_ne c d with rfl | hcd
    · rfl
    · have hsub : ∀ y ∈ O c ⊓ O d, y ∉ Z := by
        intro y hy
        have hc : c = true ∨ c = false := by cases c <;> simp
        have hd : d = true ∨ d = false := by cases d <;> simp
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact absurd rfl hcd
        · intro hyZ
          have h1 : y ∈ V ⊓ W1 := hy.1
          have h2 : y ∈ (W2 : X.Opens) := hy.2
          have hyne : y ≠ p := by
            have : y ∉ ({p} : Set X) := h2
            simpa using this
          have : y ∈ Z \ {p} := ⟨hyZ, by simpa using hyne⟩
          exact h1.2 this
        · intro hyZ
          have h1 : y ∈ (W2 : X.Opens) := hy.1
          have h2 : y ∈ V ⊓ W1 := hy.2
          have hyne : y ≠ p := by
            have : y ∉ ({p} : Set X) := h1
            simpa using this
          have : y ∈ Z \ {p} := ⟨hyZ, by simpa using hyne⟩
          exact h2.2 this
        · exact absurd rfl hcd
      have h0 := eq_zero_section_of_supp_disjoint F hsupp hsub
      exact (h0 _).trans (h0 _).symm
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) O ⊤ (fun c => homOfLE (hOle c))
    hcover sf hcompat
  refine ⟨t, ?_⟩
  have h1 : F.presheaf.map (homOfLE (hOle true)).op t =
      F.presheaf.map (homOfLE inf_le_left).op s := ht true
  have h2 := TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE (hOle true)) p hpO t
  have h3 := TopCat.Presheaf.germ_res_apply F.presheaf
    (homOfLE inf_le_left : O true ⟶ V) p hpO s
  rw [h1] at h2
  exact (h2.symm.trans h3).trans hs

/-- A sheaf of modules whose support lies in a finite set of closed points and whose
global sections are a subsingleton is zero. -/
theorem isZero_of_supp_subset_finite_of_subsingleton_globalSections
    {Y : Scheme.{u}} {Z : Set Y} (hZfin : Z.Finite)
    (hZclosed : ∀ p ∈ Z, IsClosed ({p} : Set Y))
    (F : Y.Modules) (hsupp : Stacks.SheafOfModules.supp F ⊆ Z)
    (hsec : Subsingleton Γ(F, ⊤)) : IsZero F := by
  haveI := hsec
  apply Stacks.SheafOfModules.isZero_of_supp_eq_empty F
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y
  by_cases hyZ : y ∈ Z
  · refine (Stacks.AlgebraicGeometry.Scheme.Modules.notMem_supp_iff_isZero_stalk F y).mpr ?_
    rw [ModuleCat.isZero_iff_subsingleton]
    have hsurj := germSurjective_of_supp_subset_finite F hZfin hZclosed hsupp hyZ
    refine ⟨fun a b => ?_⟩
    obtain ⟨sa, hsa⟩ := hsurj a
    obtain ⟨sb, hsb⟩ := hsurj b
    rw [← hsa, ← hsb, Subsingleton.elim sa sb]
  · exact fun hy => hyZ (hsupp hy)

/-- The structure-sheaf unit of a proper contraction between schemes over an algebraically
closed field, which is an isomorphism over the complement of a finite closed set of closed
points dense in the target, is an isomorphism, provided the target has vanishing `H¹` of
its structure sheaf and global functions on the source are exactly the constants from the
field. The unit is a monomorphism by scheme-theoretic dominance, its cokernel is supported
in the finite exceptional set, and global sections of the cokernel vanish by the long
exact sequence at `H¹` of the target together with constancy of global functions on the
source. -/
theorem isIso_unitToPushforwardUnit_of_isIso_compl_finite
    (K : Type u) [Field K] [IsAlgClosed K]
    {Cp Cs : Scheme.{u}} {πp : Cp ⟶ Spec (.of K)} {πs : Cs ⟶ Spec (.of K)}
    (ρs : Cp ⟶ Cs) (hcomp : ρs ≫ πs = πp)
    [IsProper πp] [IsProper πs] (hredCs : AlgebraicGeometry.IsReduced Cs)
    (hH1Cs : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit Cs.ringCatSheaf) 1))
    (hconstp : Function.Bijective πp.appTop)
    (Z : Set Cs) (hZclosed : IsClosed Z) (hZfin : Z.Finite)
    (hZpts : ∀ p ∈ Z, IsClosed ({p} : Set Cs)) (hdense : Dense (Zᶜ : Set Cs))
    (U0 : Cs.Opens) (hU0 : (U0 : Set Cs) = Zᶜ)
    (hiso : IsIso (pullback.snd ρs U0.ι)) :
    IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ρs) := by
  haveI : IsIso (pullback.snd ρs U0.ι) := hiso
  set U : Cs.Opens := U0 with hUdef
  haveI : IsProper (ρs ≫ πs) := by rw [hcomp]; infer_instance
  haveI : IsProper ρs := IsProper.of_comp ρs πs
  have hclosedmap : IsClosedMap (ρs : Cp → Cs) := ρs.isClosedMap
  have hrange_closed : IsClosed (Set.range ρs) := by
    rw [← Set.image_univ]
    exact hclosedmap _ isClosed_univ
  have hsub : (Zᶜ : Set Cs) ⊆ Set.range ρs := by
    intro y hy
    obtain ⟨w, hw⟩ := (Scheme.homeoOfIso (asIso (pullback.snd ρs U.ι))).surjective
      (⟨y, show y ∈ (U : Set Cs) from hU0.symm ▸ hy⟩ : U)
    have hw' : pullback.snd ρs U.ι w = ⟨y, show y ∈ (U : Set Cs) from hU0.symm ▸ hy⟩ := hw
    refine ⟨pullback.fst ρs U.ι w, ?_⟩
    have h1 : (pullback.fst ρs U.ι ≫ ρs) w = (pullback.snd ρs U.ι ≫ U.ι) w := by
      rw [Limits.pullback.condition]
    simp only [Scheme.Hom.comp_apply] at h1
    rw [hw'] at h1
    exact h1
  have hsurj : Function.Surjective ρs := by
    have huniv : Set.range ρs = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← hdense.closure_eq]
      exact hrange_closed.closure_subset_iff.mpr hsub
    exact fun y => by
      have hy : y ∈ Set.range ρs := huniv ▸ trivial
      exact hy
  haveI : Surjective ρs := ⟨hsurj⟩
  haveI : IsDominant ρs :=
    ⟨by rw [denseRange_iff_closure_range, hsurj.range_eq, closure_univ]⟩
  haveI : AlgebraicGeometry.IsReduced Cs := hredCs
  haveI : IsSchemeTheoreticallyDominant ρs := IsSchemeTheoreticallyDominant.of_isDominant _
  set φ : Stacks.AlgebraicGeometry.Scheme.unitModule Cs ⟶
      Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardUnit ρs :=
    Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ρs with hφdef
  haveI : Mono φ := Stacks.AlgebraicGeometry.Scheme.Hom.mono_unitToPushforwardObjUnit ρs
  have hsupp : Stacks.SheafOfModules.supp (cokernel φ) ⊆ Z := by
    haveI : IsIso (ρs ∣_ U) := by
      show IsIso ((pullbackRestrictIsoRestrict ρs U).inv ≫ pullback.snd ρs U.ι)
      infer_instance
    haveI : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit (ρs ∣_ U)) :=
      Stacks.Models.SpecialFibreIso.isIso_unitToPushforwardUnit_of_isIso _
    have hkey := Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.restrictUnitToPushforwardUnitSquare ρs U
    have hrestrict : IsIso ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι).map φ) := by
      rw [hφdef]
      haveI h1 : IsIso
          ((Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.restrictUnitModuleIso U.ι).hom ≫
            Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit (ρs ∣_ U)) := by
        infer_instance
      rw [← hkey] at h1
      haveI hB : IsIso ((AlgebraicGeometry.Scheme.Modules.pushforward (ρs ∣_ U)).map
          (Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.restrictUnitModuleIso
            (ρs ⁻¹ᵁ U).ι).hom) := by
        infer_instance
      haveI hA : IsIso
          ((Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso ρs U).hom.app
            (Stacks.AlgebraicGeometry.Scheme.unitModule Cp)) := by
        infer_instance
      haveI h2 : IsIso
          ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι).map
              (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ρs) ≫
            (Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso ρs U).hom.app
              (Stacks.AlgebraicGeometry.Scheme.unitModule Cp)) :=
        Stacks.AlgebraicGeometry.VanishingHigherDirectImages.isIso_of_isIso_comp_right _ _ hB h1
      exact Stacks.AlgebraicGeometry.VanishingHigherDirectImages.isIso_of_isIso_comp_right _ _ hA h2
    have hsub := Stacks.AlgebraicGeometry.TopDegree.supp_cokernel_subset_compl φ U hrestrict
    simpa [hU0] using hsub
  have hsec : Subsingleton Γ(cokernel φ, ⊤) := by
    set Sφ := ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ) with hSφdef
    have hS : Sφ.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel φ)
      mono_f := inferInstanceAs (Mono φ)
      epi_g := inferInstanceAs (Epi (cokernel.π φ)) }
    obtain ⟨-, hLES, -⟩ := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomology_long_exact_sequence Sφ hS
    have hexδ := (hLES 0).2.1
    haveI hsub1 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        Sφ.X₁ 1) := hH1Cs
    have hsurjTop : Function.Surjective ρs.appTop := by
      intro s
      obtain ⟨c, hc⟩ := hconstp.2 s
      refine ⟨πs.appTop c, ?_⟩
      have hcomp' : (ρs ≫ πs).appTop c = πp.appTop c := by rw [hcomp]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop] at hcomp'
      exact hcomp'.trans hc
    have htop : (⊤ : Cp.Opens) = ρs ⁻¹ᵁ ⊤ := by simp
    have hinj : Function.Injective ((Stacks.AlgebraicGeometry.Scheme.unitModule
        Cp).presheaf.map (eqToHom htop).op) :=
      (ConcreteCategory.bijective_of_isIso _).injective
    refine ⟨fun a b => ?_⟩
    have hz : ∀ a : Γ(cokernel φ, ⊤), a = 0 := by
      intro a
      set z := (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv
        (cokernel φ)).symm a with hzdef
      have hδ : TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδ hS 0 1 rfl z = 0 :=
        Subsingleton.elim _ _
      obtain ⟨w, hw⟩ := (hexδ z).mp hδ
      set wΓ := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv _ w
        with hwΓdef
      obtain ⟨y, hy⟩ := hsurjTop ((Stacks.AlgebraicGeometry.Scheme.unitModule
        Cp).presheaf.map (eqToHom htop).op wΓ)
      have hwΓ : wΓ = AlgebraicGeometry.Scheme.Modules.Hom.app φ ⊤ y := by
        apply hinj
        rw [hφdef]
        have hlem := Stacks.AlgebraicGeometry.unitToPushforwardUnit_app_top_restrict ρs
          (eqToHom htop) y
        exact hy.symm.trans hlem.symm
      have h1 : AlgebraicGeometry.Scheme.Modules.Hom.app Sφ.g ⊤ wΓ = a := by
        have h2 := congrArg (⇑(TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv
          (cokernel φ))) hw
        simpa [hwΓdef, hzdef] using h2
      rw [hwΓ] at h1
      have h3 : AlgebraicGeometry.Scheme.Modules.Hom.app Sφ.g ⊤
          (AlgebraicGeometry.Scheme.Modules.Hom.app φ ⊤ y) = 0 := by
        have h4 := congrArg (fun ψ : Stacks.AlgebraicGeometry.Scheme.unitModule Cs ⟶ cokernel φ =>
          AlgebraicGeometry.Scheme.Modules.Hom.app ψ ⊤ y) (cokernel.condition φ)
        exact h4.trans (by simp <;> rfl)
      exact h1.symm.trans h3
    exact (hz a).trans (hz b).symm
  have hzero : IsZero (cokernel φ) :=
    isZero_of_supp_subset_finite_of_subsingleton_globalSections hZfin hZpts (cokernel φ)
      hsupp hsec
  haveI : Epi φ := Abelian.epi_of_cokernel_π_eq_zero φ (hzero.eq_of_tgt _ _)
  haveI hφiso : IsIso φ := isIso_of_mono_of_epi φ
  exact hφiso

end HodgeAtoms
