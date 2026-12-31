module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Descent.Contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.ElementaryStepCokernelDim
import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
import StacksFrontier.AlgebraicGeometry.CurveDegreeInvariance.Morphism
import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.SpecialFibreIso.BaseChangeSquares
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.StructureSheafMono
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.BaseDegreeSheafNaturality
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Full
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExamplesSheaves.AdditiveGroupSheafCohomology
import StacksFrontier.AlgebraicGeometry.Perfect.VanishingHigherDirectImagesBaseChange
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.cohomology_long_exact_sequence
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.api
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.FibreDimensionOneCohomologyVanishing
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.StructureSheafIsoNearSpecialFibreReduction
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.StructureSheafIsoNearSpecialFibreTransport
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.SourceDimension
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.SituationProjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCoherentImage.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
import StacksFrontier.AlgebraicGeometry.BlowupTwistUnit.StalkAtCentre
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A forgotten-mark fibre contraction is surjective on points over any base: given a point
`y` of the target curve, lift it to the spectrum of an algebraic closure of its residue
field, use surjectivity of the contraction on that geometric fibre, and push the preimage
forward to the total spaces. -/
theorem isForgottenMarkFiberContraction_surjective {V S : Scheme.{u}} {q : V ⟶ S}
    {n m : ℕ} {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ) :
    Function.Surjective ρ := by
  intro y
  set a : Spec (.of (AlgebraicClosure (G.curve.total.residueField y))) ⟶ G.curve.total :=
    G.curve.total.fromSpecAlgebraicClosure y with hadef
  set t : Spec (.of (AlgebraicClosure (G.curve.total.residueField y))) ⟶ S :=
    a ≫ G.curve.toBase with htdef
  set ρt : pullback F.curve.toBase t ⟶ pullback G.curve.toBase t :=
    pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp) with hρtdef
  have hs : Function.Surjective ρt :=
    IsForgottenMarkFiberContraction.pullback_surjective F G x ρ hρ hfiber
      (AlgebraicClosure (G.curve.total.residueField y)) t
  set liftA : Spec (.of (AlgebraicClosure (G.curve.total.residueField y))) ⟶
      pullback G.curve.toBase t :=
    pullback.lift a (𝟙 _) (by rw [Category.id_comp, htdef]) with hliftdef
  obtain ⟨xf, hxf⟩ := hs (liftA (IsLocalRing.closedPoint _))
  have hay : a (IsLocalRing.closedPoint _) = y := by
    rw [hadef]
    exact Scheme.fromSpecAlgebraicClosure_apply _ _ _
  have hlift : pullback.fst G.curve.toBase t (liftA (IsLocalRing.closedPoint _)) = y := by
    have hpt : (liftA ≫ pullback.fst G.curve.toBase t) (IsLocalRing.closedPoint _) = y := by
      rw [hliftdef, pullback.lift_fst]
      exact hay
    exact hpt
  have hm : ρt ≫ pullback.fst G.curve.toBase t =
      pullback.fst F.curve.toBase t ≫ ρ := by
    rw [hρtdef]
    exact pullback.lift_fst _ _ _
  refine ⟨pullback.fst F.curve.toBase t xf, ?_⟩
  have h2 : (ρt ≫ pullback.fst G.curve.toBase t) xf =
      (pullback.fst F.curve.toBase t ≫ ρ) xf := by rw [hm]
  simp only [Scheme.Hom.comp_apply] at h2
  rw [hxf, hlift] at h2
  exact h2.symm

/-- Two universally closed surjective scheme morphisms from a common source, both isomorphisms
on sections over every open and with the same fibres (each factors through the other on
points), differ by a unique isomorphism of targets. Each morphism is also cancellable on
the left for scheme morphisms. -/
theorem schemeIsoOfMutualFactorsThrough {X Y Z : Scheme.{u}} (c : X ⟶ Y) (d : X ⟶ Z)
    [UniversallyClosed c] [Surjective c] [UniversallyClosed d] [Surjective d]
    (hc : ∀ U, IsIso (c.app U)) (hd : ∀ U, IsIso (d.app U))
    (hdc : Function.FactorsThrough d c) (hcd : Function.FactorsThrough c d) :
    (∃! e : Y ≅ Z, c ≫ e.hom = d) ∧
      (∀ {W : Scheme.{u}} {g₁ g₂ : Y ⟶ W}, c ≫ g₁ = c ≫ g₂ → g₁ = g₂) ∧
      (∀ {W : Scheme.{u}} {g₁ g₂ : Z ⟶ W}, d ≫ g₁ = d ≫ g₂ → g₁ = g₂) := by
  obtain ⟨eh, heh, hehu⟩ :=
    Scheme.Hom.existsUnique_comp_eq_of_universallyClosed c hc d hdc
  obtain ⟨fh, hfh, hfhu⟩ :=
    Scheme.Hom.existsUnique_comp_eq_of_universallyClosed d hd c hcd
  have hcc : Function.FactorsThrough c c := by
    intro a b h
    exact h
  have hdd : Function.FactorsThrough d d := by
    intro a b h
    exact h
  obtain ⟨wc, _hwc, hwcu⟩ :=
    Scheme.Hom.existsUnique_comp_eq_of_universallyClosed c hc c hcc
  obtain ⟨wd, _hwd, hwdu⟩ :=
    Scheme.Hom.existsUnique_comp_eq_of_universallyClosed d hd d hdd
  have hhom : eh ≫ fh = 𝟙 Y :=
    (hwcu _ (by show c ≫ (eh ≫ fh) = c; rw [← Category.assoc, heh, hfh])).trans
      (hwcu _ (by simp)).symm
  have hinv : fh ≫ eh = 𝟙 Z :=
    (hwdu _ (by show d ≫ (fh ≫ eh) = d; rw [← Category.assoc, hfh, heh])).trans
      (hwdu _ (by simp)).symm
  have hepi_c : ∀ {W : Scheme.{u}} {g₁ g₂ : Y ⟶ W}, c ≫ g₁ = c ≫ g₂ → g₁ = g₂ := by
    intro W g₁ g₂ hg
    have hfac : Function.FactorsThrough (c ≫ g₁) c := by
      intro a b hab
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hab]
    obtain ⟨w, _hw, hwu⟩ :=
      Scheme.Hom.existsUnique_comp_eq_of_universallyClosed c hc (c ≫ g₁) hfac
    exact (hwu g₁ rfl).trans (hwu g₂ hg.symm).symm
  have hepi_d : ∀ {W : Scheme.{u}} {g₁ g₂ : Z ⟶ W}, d ≫ g₁ = d ≫ g₂ → g₁ = g₂ := by
    intro W g₁ g₂ hg
    have hfac : Function.FactorsThrough (d ≫ g₁) d := by
      intro a b hab
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hab]
    obtain ⟨w, _hw, hwu⟩ :=
      Scheme.Hom.existsUnique_comp_eq_of_universallyClosed d hd (d ≫ g₁) hfac
    exact (hwu g₁ rfl).trans (hwu g₂ hg.symm).symm
  refine ⟨⟨⟨eh, fh, hhom, hinv⟩, heh, ?_⟩, hepi_c, hepi_d⟩
  intro e' he'
  apply CategoryTheory.Iso.ext
  exact hehu e'.hom he'

/-- On a geometric fibre, two forgotten-mark fibre contractions from the same source are
constant on each other's fibres: if the first is an isomorphism the fibre map is injective;
if it is exceptional, both contract the same exceptional component `E`, the second is constant
on `E`, and away from `E` the first is injective because it is an isomorphism over the
complement of the contracted point. -/
private theorem factorsThrough_pullback_of_isForgottenMarkFiberContraction
    {V S : Scheme.{u}} {q : V ⟶ S}
    {n m m' : ℕ} {F : PrestableMap q n} {G : PrestableMap q m} {G' : PrestableMap q m'}
    {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    {ρ' : F.curve.total ⟶ G'.curve.total} {hρ' : ρ' ≫ G'.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (hfiber' : IsForgottenMarkFiberContraction F G' x ρ' hρ')
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S) :
    ∀ ⦃a b : (F.pullback t).curve.total⦄,
      (pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
          (by simpa using hρ.symm) (by simp) :
        (F.pullback t).curve.total ⟶ (G.pullback t).curve.total) a =
        (pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
          (by simpa using hρ.symm) (by simp) :
          (F.pullback t).curve.total ⟶ (G.pullback t).curve.total) b →
      (pullback.map F.curve.toBase t G'.curve.toBase t ρ' (𝟙 _) (𝟙 _)
          (by simpa using hρ'.symm) (by simp) :
        (F.pullback t).curve.total ⟶ (G'.pullback t).curve.total) a =
        (pullback.map F.curve.toBase t G'.curve.toBase t ρ' (𝟙 _) (𝟙 _)
          (by simpa using hρ'.symm) (by simp) :
          (F.pullback t).curve.total ⟶ (G'.pullback t).curve.total) b := by
  set rt : (F.pullback t).curve.total ⟶ (G.pullback t).curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp) with hrtdef
  set rt' : (F.pullback t).curve.total ⟶ (G'.pullback t).curve.total :=
    pullback.map F.curve.toBase t G'.curve.toBase t ρ' (𝟙 _) (𝟙 _)
      (by simpa using hρ'.symm) (by simp) with hrt'def
  obtain ⟨hcases, -, hthird⟩ := (isForgottenMarkFiberContraction_iff F G x ρ hρ).1 hfiber K t
  obtain ⟨-, -, hthird'⟩ :=
    (isForgottenMarkFiberContraction_iff F G' x ρ' hρ').1 hfiber' K t
  intro a b hab
  rcases hcases with hiso | hexc
  · haveI : IsIso rt := hiso
    have hinv : ∀ y : (F.pullback t).curve.total, (CategoryTheory.inv rt) (rt y) = y := by
      intro y
      rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.hom_inv_id]
      rfl
    have hab_eq : a = b :=
      (hinv a).symm.trans ((congrArg (⇑(CategoryTheory.inv rt)) hab).trans (hinv b))
    exact congrArg (⇑rt') hab_eq
  · obtain ⟨E, hE, hmark, hcount⟩ := hexc
    obtain ⟨p, hp, hpre, -, hisoU⟩ := hthird E hE hmark hcount
    obtain ⟨p', hp', hpre', -, -⟩ := hthird' E hE hmark hcount
    rw [← hrtdef] at hpre
    rw [← hrt'def] at hpre'
    by_cases haE : a ∈ E
    · have hra : rt a = p := by
        have hmem : a ∈ rt ⁻¹' {p} := by
          rw [hpre]; exact haE
        exact Set.mem_singleton_iff.mp hmem
      have hrb : rt b = p := hab.symm.trans hra
      have hbE : b ∈ E := by
        have hmem : b ∈ rt ⁻¹' {p} :=
          Set.mem_singleton_iff.mpr hrb
        rwa [hpre] at hmem
      have hra' : rt' a = p' := by
        have hmem : a ∈ rt' ⁻¹' {p'} := by
          rw [hpre']; exact haE
        exact Set.mem_singleton_iff.mp hmem
      have hrb' : rt' b = p' := by
        have hmem : b ∈ rt' ⁻¹' {p'} := by
          rw [hpre']; exact hbE
        exact Set.mem_singleton_iff.mp hmem
      exact hra'.trans hrb'.symm
    · have hbE : b ∉ E := by
        intro hbmem
        have hrb : rt b = p := by
          have hmem : b ∈ rt ⁻¹' {p} := by
            rw [hpre]; exact hbmem
          exact Set.mem_singleton_iff.mp hmem
        exact haE (by rw [← hpre]; exact Set.mem_singleton_iff.mpr (hab.trans hrb))
      set U : (G.pullback t).curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩ with hUdef
      haveI : IsIso (pullback.snd rt U.ι) := hisoU
      haveI : IsIso (rt ∣_ U) := by
        show IsIso ((pullbackRestrictIsoRestrict rt U).inv ≫ pullback.snd rt U.ι)
        infer_instance
      have hraU : rt a ∈ ({p}ᶜ : Set (↥(G.pullback t).curve.total)) := by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hcontra
        apply haE
        rw [← hpre]
        exact Set.mem_singleton_iff.mpr hcontra
      have hrbU : rt b ∈ ({p}ᶜ : Set (↥(G.pullback t).curve.total)) := by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hcontra
        apply hbE
        rw [← hpre]
        exact Set.mem_singleton_iff.mpr hcontra
      have hinj : Function.Injective (rt ∣_ U) := by
        intro u v huv
        have hinv : ∀ w : (rt ⁻¹ᵁ U).toScheme,
            (CategoryTheory.inv (rt ∣_ U)) ((rt ∣_ U) w) = w := by
          intro w
          rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.hom_inv_id]
          rfl
        exact (hinv u).symm.trans
          ((congrArg (⇑(CategoryTheory.inv (rt ∣_ U))) huv).trans (hinv v))
      have haU' : a ∈ rt ⁻¹ᵁ U := hraU
      have hbU' : b ∈ rt ⁻¹ᵁ U := hrbU
      have heqU : (rt ∣_ U) (⟨a, haU'⟩ : ↥((rt ⁻¹ᵁ U).toScheme)) =
          (rt ∣_ U) (⟨b, hbU'⟩ : ↥((rt ⁻¹ᵁ U).toScheme)) := by
        apply Subtype.ext
        exact (morphismRestrict_base_coe rt U (⟨a, haU'⟩ : ↥((rt ⁻¹ᵁ U).toScheme))).trans
          (hab.trans
            (morphismRestrict_base_coe rt U (⟨b, hbU'⟩ : ↥((rt ⁻¹ᵁ U).toScheme))).symm)
      have hab_eq : (⟨a, haU'⟩ : ↥((rt ⁻¹ᵁ U).toScheme)) =
          (⟨b, hbU'⟩ : ↥((rt ⁻¹ᵁ U).toScheme)) := hinj heqU
      have hab_eq' : a = b := congrArg Subtype.val hab_eq
      exact congrArg (⇑rt') hab_eq'

/-- Two forgotten-mark fibre contractions from the same source are constant on each other's
fibres: two source points with the same image under `ρ` lift, through a common geometric
point of the base obtained from their pair in `F ×_G F`, to points of a geometric fibre with
the same image under the base-changed `ρ`, where the fibrewise statement applies. -/
theorem factorsThrough_of_isForgottenMarkFiberContraction
    {V S : Scheme.{u}} {q : V ⟶ S}
    {n m m' : ℕ} {F : PrestableMap q n} {G : PrestableMap q m} {G' : PrestableMap q m'}
    {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    {ρ' : F.curve.total ⟶ G'.curve.total} {hρ' : ρ' ≫ G'.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (hfiber' : IsForgottenMarkFiberContraction F G' x ρ' hρ') :
    Function.FactorsThrough ρ' ρ := by
  intro a b hab
  obtain ⟨w, hwfst, hwsnd⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback a b hab
  set K := AlgebraicClosure ((Limits.pullback ρ ρ).residueField w) with hKdef
  set u : Spec (.of K) ⟶ Limits.pullback ρ ρ :=
    (Limits.pullback ρ ρ).fromSpecAlgebraicClosure w with hudef
  set ua : Spec (.of K) ⟶ F.curve.total := u ≫ Limits.pullback.fst ρ ρ with huadef
  set ub : Spec (.of K) ⟶ F.curve.total := u ≫ Limits.pullback.snd ρ ρ with hubdef
  have hua : ua (IsLocalRing.closedPoint K) = a := by
    have h2 : u (IsLocalRing.closedPoint K) = w := by
      rw [hudef]
      exact Scheme.fromSpecAlgebraicClosure_apply _ w _
    calc ua (IsLocalRing.closedPoint K)
        = Limits.pullback.fst ρ ρ (u (IsLocalRing.closedPoint K)) := rfl
      _ = Limits.pullback.fst ρ ρ w := congrArg (⇑(Limits.pullback.fst ρ ρ)) h2
      _ = a := hwfst
  have hub : ub (IsLocalRing.closedPoint K) = b := by
    have h2 : u (IsLocalRing.closedPoint K) = w := by
      rw [hudef]
      exact Scheme.fromSpecAlgebraicClosure_apply _ w _
    calc ub (IsLocalRing.closedPoint K)
        = Limits.pullback.snd ρ ρ (u (IsLocalRing.closedPoint K)) := rfl
      _ = Limits.pullback.snd ρ ρ w := congrArg (⇑(Limits.pullback.snd ρ ρ)) h2
      _ = b := hwsnd
  set t : Spec (.of K) ⟶ S := ua ≫ F.curve.toBase with htdef
  have hcond : ua ≫ ρ = ub ≫ ρ := by
    rw [huadef, hubdef, Category.assoc, Category.assoc, Limits.pullback.condition]
  have hubase : ub ≫ F.curve.toBase = t := by
    have h1 : ub ≫ F.curve.toBase = (ub ≫ ρ) ≫ G.curve.toBase :=
      ((CategoryTheory.Category.assoc ub ρ G.curve.toBase).trans
        (congrArg (ub ≫ ·) hρ)).symm
    have h2 : ua ≫ F.curve.toBase = (ua ≫ ρ) ≫ G.curve.toBase :=
      ((CategoryTheory.Category.assoc ua ρ G.curve.toBase).trans
        (congrArg (ua ≫ ·) hρ)).symm
    rw [htdef, h2, hcond]
    exact h1
  set uaT : Spec (.of K) ⟶ Limits.pullback F.curve.toBase t :=
    Limits.pullback.lift ua (𝟙 _) (by rw [Category.id_comp, htdef]) with huaTdef
  set ubT : Spec (.of K) ⟶ Limits.pullback F.curve.toBase t :=
    Limits.pullback.lift ub (𝟙 _) (by rw [Category.id_comp]; exact hubase) with hubTdef
  set aT : ↥(Limits.pullback F.curve.toBase t) := uaT (IsLocalRing.closedPoint K) with haTdef
  set bT : ↥(Limits.pullback F.curve.toBase t) := ubT (IsLocalRing.closedPoint K) with hbTdef
  have haTfst : Limits.pullback.fst F.curve.toBase t aT = a := by
    have h : (uaT ≫ Limits.pullback.fst F.curve.toBase t) (IsLocalRing.closedPoint K) = a := by
      rw [huaTdef, Limits.pullback.lift_fst]
      exact hua
    exact h
  have hbTfst : Limits.pullback.fst F.curve.toBase t bT = b := by
    have h : (ubT ≫ Limits.pullback.fst F.curve.toBase t) (IsLocalRing.closedPoint K) = b := by
      rw [hubTdef, Limits.pullback.lift_fst]
      exact hub
    exact h
  set rt : Limits.pullback F.curve.toBase t ⟶ Limits.pullback G.curve.toBase t :=
    pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp) with hrtdef
  set rt' : Limits.pullback F.curve.toBase t ⟶ Limits.pullback G'.curve.toBase t :=
    pullback.map F.curve.toBase t G'.curve.toBase t ρ' (𝟙 _) (𝟙 _)
      (by simpa using hρ'.symm) (by simp) with hrt'def
  have hga : uaT ≫ rt = ubT ≫ rt := by
    apply Limits.pullback.hom_ext (f := G.curve.toBase) (g := t)
    · have e1 : (uaT ≫ rt) ≫ Limits.pullback.fst G.curve.toBase t = ua ≫ ρ := by
        rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_fst, ← Category.assoc, huaTdef,
          Limits.pullback.lift_fst]
      have e2 : (ubT ≫ rt) ≫ Limits.pullback.fst G.curve.toBase t = ub ≫ ρ := by
        rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_fst, ← Category.assoc, hubTdef,
          Limits.pullback.lift_fst]
      rw [e1, e2]
      exact hcond
    · have e1 : (uaT ≫ rt) ≫ Limits.pullback.snd G.curve.toBase t = 𝟙 _ := by
        rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_snd, ← Category.assoc, huaTdef,
          Limits.pullback.lift_snd]
        simp
      have e2 : (ubT ≫ rt) ≫ Limits.pullback.snd G.curve.toBase t = 𝟙 _ := by
        rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_snd, ← Category.assoc, hubTdef,
          Limits.pullback.lift_snd]
        simp
      rw [e1, e2]
  have hrt : rt aT = rt bT := by
    have h := congrArg (fun φ : Spec (.of K) ⟶ Limits.pullback G.curve.toBase t =>
      φ (IsLocalRing.closedPoint K)) hga
    exact h
  have hfac := factorsThrough_pullback_of_isForgottenMarkFiberContraction
    hfiber hfiber' K t hrt
  have hproj : Limits.pullback.fst G'.curve.toBase t (rt' aT) =
      Limits.pullback.fst G'.curve.toBase t (rt' bT) :=
    congrArg (⇑(Limits.pullback.fst G'.curve.toBase t)) hfac
  have e1 : Limits.pullback.fst G'.curve.toBase t (rt' aT) = ρ' a := by
    have hm : (rt' ≫ Limits.pullback.fst G'.curve.toBase t) aT =
        (Limits.pullback.fst F.curve.toBase t ≫ ρ') aT := by
      rw [hrt'def, Stacks.CategoryTheory.Limits.pullback.map_fst]
    simp only [Scheme.Hom.comp_apply] at hm
    rw [hm, haTfst]
  have e2 : Limits.pullback.fst G'.curve.toBase t (rt' bT) = ρ' b := by
    have hm : (rt' ≫ Limits.pullback.fst G'.curve.toBase t) bT =
        (Limits.pullback.fst F.curve.toBase t ≫ ρ') bT := by
      rw [hrt'def, Stacks.CategoryTheory.Limits.pullback.map_fst]
    simp only [Scheme.Hom.comp_apply] at hm
    rw [hm, hbTfst]
  exact e1.symm.trans (hproj.trans e2)

/-- Assembly of the contraction-target comparison from scheme descent: under the remaining
geometric hypotheses that both contractions are isomorphisms on sections over every open and
constant on each other's fibres, the scheme isomorphism descends to a unique isomorphism of
stable-map slice objects commuting with the contractions. -/
private theorem compatUniqueness_of_app_and_factorsThrough
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (hn : 0 < n)
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (hmarks : ∀ i : Fin (n - 1),
      ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ =
        ζ.obj.of.obj.curve.marking i)
    (hfiber : IsForgottenMarkFiberContraction ξ.obj.of.obj ζ.obj.of.obj ⟨0, hn⟩ ρ hbase)
    (ζ' : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (ρ' : ξ.obj.of.obj.curve.total ⟶ ζ'.obj.of.obj.curve.total)
    (hbase' : ρ' ≫ ζ'.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap' : ρ' ≫ ζ'.obj.of.obj.map = ξ.obj.of.obj.map)
    (hmarks' : ∀ i : Fin (n - 1),
      ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ' =
        ζ'.obj.of.obj.curve.marking i)
    (hfiber' : IsForgottenMarkFiberContraction ξ.obj.of.obj ζ'.obj.of.obj ⟨0, hn⟩ ρ' hbase')
    (happ : ∀ U : ζ.obj.of.obj.curve.total.Opens, IsIso (ρ.app U))
    (happ' : ∀ U : ζ'.obj.of.obj.curve.total.Opens, IsIso (ρ'.app U))
    (hfac : Function.FactorsThrough ρ' ρ)
    (hfac' : Function.FactorsThrough ρ ρ') :
    ∃! e : ζ ≅ ζ', ρ ≫ e.hom.hom.iso.hom.hom.curve.hom = ρ' := by
  haveI : IsProper (ρ ≫ ζ.obj.of.obj.curve.toBase) := by
    rw [hbase]
    infer_instance
  haveI : IsProper ρ := IsProper.of_comp ρ ζ.obj.of.obj.curve.toBase
  haveI : IsProper (ρ' ≫ ζ'.obj.of.obj.curve.toBase) := by
    rw [hbase']
    infer_instance
  haveI : IsProper ρ' := IsProper.of_comp ρ' ζ'.obj.of.obj.curve.toBase
  haveI : Surjective ρ := ⟨isForgottenMarkFiberContraction_surjective hfiber⟩
  haveI : Surjective ρ' := ⟨isForgottenMarkFiberContraction_surjective hfiber'⟩
  obtain ⟨⟨eS, heS, _heSu⟩, hepi, _hepi'⟩ :=
    schemeIsoOfMutualFactorsThrough ρ ρ' happ happ' hfac hfac'
  have hbase_e : eS.hom ≫ ζ'.obj.of.obj.curve.toBase = ζ.obj.of.obj.curve.toBase := by
    apply hepi
    rw [← Category.assoc, heS, hbase', hbase]
  have hmap_e : eS.hom ≫ ζ'.obj.of.obj.map = ζ.obj.of.obj.map := by
    apply hepi
    rw [← Category.assoc, heS, hmap', hmap]
  have hmarks_e : ∀ i : Fin (n - 1),
      ζ.obj.of.obj.curve.marking i ≫ eS.hom = ζ'.obj.of.obj.curve.marking i := by
    intro i
    rw [← hmarks i, Category.assoc, heS, hmarks' i]
  let eSlice : ζ ≅ ζ' := ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _
    (PrestableMap.isoMk (PointedPrestableFamily.isoMk eS hbase_e hmarks_e)
      (by rw [PointedPrestableFamily.isoMk_hom_hom]; exact hmap_e))))
  have hcurve : eSlice.hom.hom.iso.hom.hom.curve.hom = eS.hom := by
    dsimp only [eSlice]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    exact PointedPrestableFamily.isoMk_hom_hom eS hbase_e hmarks_e
  refine ⟨eSlice, by
    show ρ ≫ eSlice.hom.hom.iso.hom.hom.curve.hom = ρ'
    rw [hcurve]; exact heS, ?_⟩
  intro e' he'
  apply CategoryTheory.Iso.ext
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  rw [hcurve]
  apply hepi
  rw [he', heS]

/-- A sheaf of modules on a scheme whose support lies in a single closed point and whose
global sections are subsingleton is zero: away from the point every stalk vanishes, and at
the point the germ map from global sections is bijective, so the stalk there vanishes too. -/
private theorem isZero_of_supp_subset_singleton_of_subsingleton_globalSections
    {Y : Scheme.{u}} {p : Y} (hp : IsClosed ({p} : Set Y))
    (F : Y.Modules) (hsupp : Stacks.SheafOfModules.supp F ⊆ ({p} : Set Y))
    (hsec : Subsingleton Γ(F, ⊤)) : IsZero F := by
  haveI := hsec
  apply Stacks.SheafOfModules.isZero_of_supp_eq_empty F
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y
  by_cases hyp : y = p
  · subst hyp
    refine (Stacks.AlgebraicGeometry.Scheme.Modules.notMem_supp_iff_isZero_stalk F y).mpr ?_
    rw [ModuleCat.isZero_iff_subsingleton]
    have hbij := Stacks.GlueSquishFactor.bijective_germ_of_supp_subset_singleton F
      (W := ⟨{y}ᶜ, hp.isOpen_compl⟩) rfl hsupp
    exact ⟨fun a b => by
      obtain ⟨sa, hsa⟩ := hbij.2 a
      obtain ⟨sb, hsb⟩ := hbij.2 b
      rw [← hsa, ← hsb, Subsingleton.elim sa sb]⟩
  · exact fun hy2 => hyp (Set.mem_singleton_iff.mp (hsupp hy2))

/-- On a geometric fibre, the structure-sheaf unit `O_Y -> r_*O_X` of a forgotten-mark fibre
contraction is an isomorphism, assuming genus zero for the target family: it is a monomorphism by
scheme-theoretic dominance on the fibre, its cokernel is supported at the contracted point and
has no global sections (the long exact sequence at `H^1(Y, O_Y) = 0` together with constancy of
global functions on both fibres), hence the cokernel vanishes. -/
private theorem isIso_unitToPushforwardUnit_pullback_of_isForgottenMarkFiberContraction
    {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (hG : Stack.GenusZero G.curve.toBase)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S) :
    IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit
      (pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp) :
        (F.pullback t).curve.total ⟶ (G.pullback t).curve.total)) := by
  set r : (F.pullback t).curve.total ⟶ (G.pullback t).curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp) with hrdef
  obtain ⟨hcases, -, hthird⟩ := (isForgottenMarkFiberContraction_iff F G x ρ hρ).1 hfiber K t
  rcases hcases with hiso | hexc
  · haveI : IsIso r := hiso
    exact Stacks.Models.SpecialFibreIso.isIso_unitToPushforwardUnit_of_isIso r
  · obtain ⟨E, hE, hmark, hcount⟩ := hexc
    obtain ⟨p, hp, hpre, -, hisoU₀⟩ := hthird E hE hmark hcount
    set U : (G.pullback t).curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩ with hUdef
    haveI : IsIso (pullback.snd r U.ι) := hisoU₀
    have hcomp : r ≫ (G.pullback t).curve.toBase = (F.pullback t).curve.toBase :=
      (Stacks.CategoryTheory.Limits.pullback.map_snd F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp)).trans (Category.comp_id _)
    haveI : IsProper (r ≫ (G.pullback t).curve.toBase) := by
      rw [hcomp]; infer_instance
    haveI : IsProper r := IsProper.of_comp r (G.pullback t).curve.toBase
    haveI : AlgebraicGeometry.IsSchemeTheoreticallyDominant r :=
      IsForgottenMarkFiberContraction.pullback_isSchemeTheoreticallyDominant
        F G x ρ hρ hfiber K t
    set φ : Stacks.AlgebraicGeometry.Scheme.unitModule (G.pullback t).curve.total ⟶
        Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardUnit r :=
      Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit r with hφdef
    haveI : Mono φ := Stacks.AlgebraicGeometry.Scheme.Hom.mono_unitToPushforwardObjUnit r
    -- The cokernel is supported at the contracted point: over the complement of `p`
    -- the contraction is an isomorphism, so the structure-sheaf map restricts to an
    -- isomorphism there.
    have hsupp : Stacks.SheafOfModules.supp (cokernel φ) ⊆ ({p} : Set (G.pullback t).curve.total) := by
      haveI : IsIso (r ∣_ U) := by
        show IsIso ((pullbackRestrictIsoRestrict r U).inv ≫ pullback.snd r U.ι)
        infer_instance
      haveI : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit (r ∣_ U)) :=
        Stacks.Models.SpecialFibreIso.isIso_unitToPushforwardUnit_of_isIso _
      have hkey := Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.restrictUnitToPushforwardUnitSquare r U
      have hrestrict : IsIso
          ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι).map φ) := by
        rw [hφdef]
        haveI h1 : IsIso
            ((Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.restrictUnitModuleIso U.ι).hom ≫
              Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit (r ∣_ U)) := by
          infer_instance
        rw [← hkey] at h1
        haveI hB : IsIso ((AlgebraicGeometry.Scheme.Modules.pushforward (r ∣_ U)).map
            (Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.restrictUnitModuleIso (r ⁻¹ᵁ U).ι).hom) := by
          infer_instance
        haveI hA : IsIso
            ((Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso r U).hom.app
              (Stacks.AlgebraicGeometry.Scheme.unitModule (F.pullback t).curve.total)) := by
          infer_instance
        haveI h2 : IsIso
            ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι).map
                (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit r) ≫
              (Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso r U).hom.app
                (Stacks.AlgebraicGeometry.Scheme.unitModule (F.pullback t).curve.total)) :=
          Stacks.AlgebraicGeometry.VanishingHigherDirectImages.isIso_of_isIso_comp_right _ _ hB h1
        exact Stacks.AlgebraicGeometry.VanishingHigherDirectImages.isIso_of_isIso_comp_right _ _ hA h2
      have hsub := Stacks.AlgebraicGeometry.TopDegree.supp_cokernel_subset_compl φ U hrestrict
      simpa [hUdef] using hsub
    -- Global sections of the cokernel vanish: the long exact sequence at `H^1` of the
    -- target fibre (genus zero) lifts a global section of the cokernel to the source
    -- fibre, where every global function is constant, hence comes from the target.
    have hsec : Subsingleton Γ(cokernel φ, ⊤) := by
      set Sφ := ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ) with hSφdef
      have hS : Sφ.ShortExact := {
        exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel φ)
        mono_f := inferInstanceAs (Mono φ)
        epi_g := inferInstanceAs (Epi (cokernel.π φ)) }
      obtain ⟨-, hLES, -⟩ := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomology_long_exact_sequence Sφ hS
      have hexδ := (hLES 0).2.1
      haveI hsub1 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          Sφ.X₁ 1) :=
        HodgeAtoms.Stack.GenusZero.cohomology_fiber hG K t
      haveI : AlgebraicGeometry.GeometricallyReduced (F.pullback t).curve.toBase :=
        AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
          PrestableFamily.atWorstNodalOfRelativeDimensionOne
      letI : (F.pullback t).curve.total.Over (Spec (.of K)) :=
        ⟨(F.pullback t).curve.toBase⟩
      haveI : AlgebraicGeometry.UniversallyClosed ((F.pullback t).curve.total ↘ Spec (.of K)) :=
        inferInstanceAs (AlgebraicGeometry.UniversallyClosed (F.pullback t).curve.toBase)
      haveI : AlgebraicGeometry.GeometricallyReduced ((F.pullback t).curve.total ↘ Spec (.of K)) :=
        inferInstanceAs (AlgebraicGeometry.GeometricallyReduced (F.pullback t).curve.toBase)
      haveI : AlgebraicGeometry.GeometricallyConnected ((F.pullback t).curve.total ↘ Spec (.of K)) :=
        inferInstanceAs (AlgebraicGeometry.GeometricallyConnected (F.pullback t).curve.toBase)
      have hconstX : Function.Bijective ((F.pullback t).curve.toBase).appTop :=
        AlgebraicGeometry.Scheme.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected
          ((F.pullback t).curve.total) K
      have hsurj : Function.Surjective r.appTop := by
        intro s
        obtain ⟨c, hc⟩ := hconstX.2 s
        refine ⟨(G.pullback t).curve.toBase.appTop c, ?_⟩
        have hcomp' : (r ≫ (G.pullback t).curve.toBase).appTop c =
            ((F.pullback t).curve.toBase).appTop c := by rw [hcomp]
        rw [AlgebraicGeometry.Scheme.Hom.comp_appTop] at hcomp'
        exact hcomp'.trans hc
      have htop : (⊤ : (F.pullback t).curve.total.Opens) = r ⁻¹ᵁ ⊤ := by simp
      have hinj : Function.Injective ((Stacks.AlgebraicGeometry.Scheme.unitModule
          (F.pullback t).curve.total).presheaf.map (eqToHom htop).op) :=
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
        obtain ⟨y, hy⟩ := hsurj ((Stacks.AlgebraicGeometry.Scheme.unitModule
          (F.pullback t).curve.total).presheaf.map (eqToHom htop).op wΓ)
        have hwΓ : wΓ = AlgebraicGeometry.Scheme.Modules.Hom.app φ ⊤ y := by
          apply hinj
          rw [hφdef]
          have hlem := Stacks.AlgebraicGeometry.unitToPushforwardUnit_app_top_restrict r
            (eqToHom htop) y
          exact hy.symm.trans hlem.symm
        have h1 : AlgebraicGeometry.Scheme.Modules.Hom.app Sφ.g ⊤ wΓ = a := by
          have h2 := congrArg (⇑(TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv (cokernel φ))) hw
          simpa [hwΓdef, hzdef] using h2
        rw [hwΓ] at h1
        have h3 : AlgebraicGeometry.Scheme.Modules.Hom.app Sφ.g ⊤
            (AlgebraicGeometry.Scheme.Modules.Hom.app φ ⊤ y) = 0 := by
          have h4 := congrArg (fun ψ : Stacks.AlgebraicGeometry.Scheme.unitModule
              (G.pullback t).curve.total ⟶ cokernel φ =>
            AlgebraicGeometry.Scheme.Modules.Hom.app ψ ⊤ y) (cokernel.condition φ)
          exact h4.trans (by simp <;> rfl)
        exact h1.symm.trans h3
      exact (hz a).trans (hz b).symm
    have hzero : IsZero (cokernel φ) :=
      isZero_of_supp_subset_singleton_of_subsingleton_globalSections hp (cokernel φ)
        hsupp hsec
    haveI : Epi φ := Abelian.epi_of_cokernel_π_eq_zero φ (hzero.eq_of_tgt _ _)
    haveI hφiso : IsIso φ := isIso_of_mono_of_epi φ
    exact hφiso
attribute [local instance] HasDerivedCategory.standard

/-- On a geometric fibre, the first higher direct image of the structure sheaf along a
forgotten-mark fibre contraction vanishes, assuming genus zero for the source family: the
fibres of the contraction have dimension at most one (they lie in the source curve) and
vanishing `H^1` (a point off the contracted point, where the contraction is an isomorphism,
and at the contracted point by the ideal sequence of the fibre as a closed subscheme of the
genus-zero source curve, using `H^1` of the source and dimension-one vanishing of `H^2`). -/
private theorem isZero_firstDirectImage_pullback_of_isForgottenMarkFiberContraction
    {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (hF : Stack.GenusZero F.curve.toBase)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S) :
    IsZero (Stacks.AlgebraicGeometry.TopDegreeBaseChange.firstDirectImageStructureSheaf
      (pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp) :
        (F.pullback t).curve.total ⟶ (G.pullback t).curve.total)) := by
  set r : (F.pullback t).curve.total ⟶ (G.pullback t).curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp) with hrdef
  have hcomp : r ≫ (G.pullback t).curve.toBase = (F.pullback t).curve.toBase :=
    (Stacks.CategoryTheory.Limits.pullback.map_snd F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp)).trans (Category.comp_id _)
  haveI : IsProper r := by
    haveI : IsProper (r ≫ (G.pullback t).curve.toBase) := by
      rw [hcomp]; infer_instance
    exact IsProper.of_comp r (G.pullback t).curve.toBase
  haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (F.pullback t).curve.toBase := by
    have hnd := PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := (F.pullback t).curve.toBase)
    haveI : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 (F.pullback t).curve.toBase := hnd.syntomic
    infer_instance
  have hdimX : topologicalKrullDim (F.pullback t).curve.total ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field
      (F.pullback t).curve.toBase).mp inferInstance
  haveI : TopologicalSpace.NoetherianSpace (F.pullback t).curve.total := by
    haveI : AlgebraicGeometry.IsNoetherian (F.pullback t).curve.total := by
      change AlgebraicGeometry.IsNoetherian (pullback F.curve.toBase t : Scheme.{u})
      haveI : CompactSpace (pullback F.curve.toBase t : Scheme.{u}) :=
        QuasiCompact.compactSpace_of_compactSpace (pullback.snd F.curve.toBase t)
      exact {}
    infer_instance
  have hfiberι_apply : ∀ (y : (G.pullback t).curve.total) (z : r.fiber y),
      r (r.fiberι y z) = y := fun y z => (r.fiberHomeo y z).property
  refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_firstDirectImageStructureSheaf_of_isProper
    r (fun y => ?_) (fun y => ?_)
  · exact (Topology.IsInducing.topologicalKrullDim_le
      (r.fiberι y).isEmbedding.isInducing).trans hdimX
  · obtain ⟨hcases, -, hthird⟩ := (isForgottenMarkFiberContraction_iff F G x ρ hρ).1 hfiber K t
    rcases hcases with hiso | hexc
    · haveI : IsIso r := hiso
      have hinj : Function.Injective r := by
        intro a b hab
        have hinv : ∀ w : (F.pullback t).curve.total,
            (CategoryTheory.inv r) (r w) = w := by
          intro w
          rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.hom_inv_id]
          rfl
        exact (hinv a).symm.trans ((congrArg (⇑(CategoryTheory.inv r)) hab).trans (hinv b))
      have hsub : Subsingleton (r.fiber y) := ⟨fun z₁ z₂ => by
        apply (r.fiberι y).isEmbedding.injective
        apply hinj
        rw [hfiberι_apply, hfiberι_apply]⟩
      haveI := hsub
      have hdim0 : topologicalKrullDim (r.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
        haveI : DiscreteTopology (r.fiber y) := inferInstance
        exact_mod_cast topologicalKrullDim_zero_of_discreteTopology _
      exact Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_rightDerivedPlus_moduleGlobalSections_of_topologicalKrullDim_le
        (r.fiber y) _ hdim0 (by norm_num)
    · obtain ⟨E, hE, hmark, hcount⟩ := hexc
      obtain ⟨p, hp, hpre, -, hisoU₀⟩ := hthird E hE hmark hcount
      by_cases hyp : y = p
      · subst hyp
        haveI : IsClosedImmersion (r.fiberι y) := by
          change IsClosedImmersion
            (pullback.fst r ((G.pullback t).curve.total.fromSpecResidueField y))
          haveI : IsClosedImmersion
              ((G.pullback t).curve.total.fromSpecResidueField y) :=
            AlgebraicGeometry.isClosed_singleton_iff_isClosedImmersion.mp hp
          infer_instance
        set ι := r.fiberι y with hιdef
        set φ : Stacks.AlgebraicGeometry.Scheme.unitModule (F.pullback t).curve.total ⟶
            Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardUnit ι :=
          Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ι with hφdef
        haveI : Epi φ := by
          rw [hφdef]
          exact Stacks.AlgebraicGeometry.ClosedImmersionCoherentImage.epi_unitToPushforwardUnit ι
        set Sι := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ) with hSιdef
        have hS : Sι.ShortExact := {
          exact := ShortComplex.exact_of_f_is_kernel Sι (kernelIsKernel φ)
          mono_f := inferInstanceAs (Mono (kernel.ι φ))
          epi_g := inferInstanceAs (Epi φ) }
        have hz2 : CategoryTheory.Limits.IsZero
            ((Stacks.CategoryTheory.Functor.rightDerivedPlus (Stacks.Cohomology.AffineBase.moduleGlobalSections
              (F.pullback t).curve.total) ((2 : ℕ) : ℤ)).obj
              (kernel φ)) :=
          Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_rightDerivedPlus_moduleGlobalSections_of_topologicalKrullDim_le
            (F.pullback t).curve.total _ hdimX (by norm_num)
        have hH2 : Subsingleton
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (kernel φ) 2) := by
          rw [Stacks.Cohomology.AffineBase.isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup] at hz2
          exact (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
            (F.pullback t).curve.total 2 (kernel φ)).mp hz2
        have hH1 : Subsingleton
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Sι.X₂ 1) :=
          HodgeAtoms.Stack.GenusZero.cohomology_fiber hF K t
        have hX3 : Subsingleton
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Sι.X₃ 1) :=
          TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₃ hS 1 2 rfl hH1 hH2
        have hZ : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (SheafOfModules.unit (r.fiber y).ringCatSheaf) 1) := by
          haveI := hX3
          have e := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso ι
            (SheafOfModules.unit (r.fiber y).ringCatSheaf) 1
          refine ⟨fun a b => ?_⟩
          obtain ⟨a', ha'⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective a
          obtain ⟨b', hb'⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective b
          rw [← ha', ← hb']
          congr 1
          exact Subsingleton.elim a' b'
        show CategoryTheory.Limits.IsZero
          (((Stacks.CategoryTheory.Functor.rightDerivedPlus (Stacks.Cohomology.AffineBase.moduleGlobalSections (r.fiber y)))
            ((1 : ℕ) : ℤ)).obj (SheafOfModules.unit (r.fiber y).ringCatSheaf))
        exact (Stacks.Cohomology.AffineBase.isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup
          (r.fiber y) (SheafOfModules.unit (r.fiber y).ringCatSheaf) 1).mpr
          ((Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
            (r.fiber y) 1 (SheafOfModules.unit (r.fiber y).ringCatSheaf)).mpr hZ)
      · set U : (G.pullback t).curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩ with hUdef
        haveI : IsIso (pullback.snd r U.ι) := hisoU₀
        haveI : IsIso (r ∣_ U) := by
          show IsIso ((pullbackRestrictIsoRestrict r U).inv ≫ pullback.snd r U.ι)
          infer_instance
        have hinjU : Function.Injective (r ∣_ U) := by
          intro u v huv
          have hinv : ∀ w : (r ⁻¹ᵁ U).toScheme,
              (CategoryTheory.inv (r ∣_ U)) ((r ∣_ U) w) = w := by
            intro w
            rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.hom_inv_id]
            rfl
          exact (hinv u).symm.trans
            ((congrArg (⇑(CategoryTheory.inv (r ∣_ U))) huv).trans (hinv v))
        have hsub : Subsingleton (r.fiber y) := ⟨fun z₁ z₂ => by
          have h1 : r (r.fiberι y z₁) = y := hfiberι_apply y z₁
          have h2 : r (r.fiberι y z₂) = y := hfiberι_apply y z₂
          have hx₁U : r.fiberι y z₁ ∈ r ⁻¹ᵁ U := by
            show r (r.fiberι y z₁) ∈ U
            rw [h1]
            exact Set.mem_compl_singleton_iff.mpr hyp
          have hx₂U : r.fiberι y z₂ ∈ r ⁻¹ᵁ U := by
            show r (r.fiberι y z₂) ∈ U
            rw [h2]
            exact Set.mem_compl_singleton_iff.mpr hyp
          have heqU : (r ∣_ U) (⟨r.fiberι y z₁, hx₁U⟩ : ↥((r ⁻¹ᵁ U).toScheme)) =
              (r ∣_ U) (⟨r.fiberι y z₂, hx₂U⟩ : ↥((r ⁻¹ᵁ U).toScheme)) := by
            apply Subtype.ext
            exact (morphismRestrict_base_coe r U
              (⟨r.fiberι y z₁, hx₁U⟩ : ↥((r ⁻¹ᵁ U).toScheme))).trans
              ((h1.trans h2.symm).trans
                (morphismRestrict_base_coe r U
                  (⟨r.fiberι y z₂, hx₂U⟩ : ↥((r ⁻¹ᵁ U).toScheme))).symm)
          have hx : r.fiberι y z₁ = r.fiberι y z₂ :=
            congrArg Subtype.val (hinjU heqU)
          exact (r.fiberι y).isEmbedding.injective hx⟩
        haveI := hsub
        have hdim0 : topologicalKrullDim (r.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
          haveI : DiscreteTopology (r.fiber y) := inferInstance
          exact_mod_cast topologicalKrullDim_zero_of_discreteTopology _
        exact Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_rightDerivedPlus_moduleGlobalSections_of_topologicalKrullDim_le
          (r.fiber y) _ hdim0 (by norm_num)

/-- Lifting the geometric-fibre conclusions to the total families: both contractions' unit
maps are isomorphisms. On the fibre over each base point, the geometric-fibre unit iso and
`R^1` vanishing descend from an algebraic closure of the residue field along the faithfully
flat base change; `exists_isOpen_isIso_unitToPushforwardUnit_of_specialFibre` then gives an
open neighbourhood of the whole fibre over that point on which the unit is an isomorphism.
These opens cover the target, so the unit is an isomorphism everywhere. -/
theorem isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction
    {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (hF : Stack.GenusZero F.curve.toBase)
    (hG : Stack.GenusZero G.curve.toBase) :
    IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ρ) := by
  have hcomp : ρ ≫ G.curve.toBase = F.curve.toBase := hρ
  haveI : IsProper ρ := by
    haveI : IsProper (ρ ≫ G.curve.toBase) := by rw [hcomp]; infer_instance
    exact IsProper.of_comp ρ G.curve.toBase
  haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 F.curve.toBase := by
    have hnd := PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := F.curve.toBase)
    haveI : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 F.curve.toBase := hnd.syntomic
    infer_instance
  haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (ρ ≫ G.curve.toBase) := by
    rw [hcomp]; infer_instance
  have hdimρ : ∀ y : G.curve.total,
      topologicalKrullDim (ρ.fiber y) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    intro y
    have hle : topologicalKrullDim (F.curve.toBase ⁻¹' {G.curve.toBase y}) ≤
        ((1 : ℕ) : WithBot ℕ∞) :=
      TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_preimage_le _ _
    have hsub : ρ ⁻¹' ({y} : Set G.curve.total) ⊆
        F.curve.toBase ⁻¹' {G.curve.toBase y} := by
      intro a ha
      have hay : ρ a = y := ha
      show F.curve.toBase a ∈ ({G.curve.toBase y} : Set S)
      rw [Set.mem_singleton_iff, ← hcomp]
      simp [Scheme.Hom.comp_apply, hay]
    rw [(ρ.fiberHomeo y).isHomeomorph.topologicalKrullDim_eq]
    exact (Stacks.topologicalKrullDim_le_of_subset hsub).trans hle
  have key : ∀ s : S, ∃ V : G.curve.total.Opens,
      (∀ y : G.curve.total, G.curve.toBase y = s → y ∈ V) ∧
      IsIso ((AlgebraicGeometry.Scheme.Modules.restrictFunctor V.ι).map
        (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ρ)) := by
    intro s
    set Kbar := AlgebraicClosure (S.residueField s) with hKdef
    set t : Spec (.of Kbar) ⟶ S := S.fromSpecAlgebraicClosure s with htdef
    set φsp : Spec (.of Kbar) ⟶ Spec (.of (S.residueField s)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) Kbar)) with hφdef
    have htφ : t = φsp ≫ S.fromSpecResidueField s :=
      AlgebraicGeometry.Scheme.fromSpecAlgebraicClosure_def S s
    set fs := Stacks.Flatness.fiberHom ρ G.curve.toBase s with hfsdef
    set rt : (F.pullback t).curve.total ⟶ (G.pullback t).curve.total :=
      pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp) with hrtdef
    set gmap : (G.pullback t).curve.total ⟶ G.curve.toBase.fiber s :=
      pullback.map G.curve.toBase t G.curve.toBase (S.fromSpecResidueField s)
        (𝟙 _) φsp (𝟙 _) (by simp) (by simp [htφ]) with hgdef
    set g'map : (F.pullback t).curve.total ⟶ (ρ ≫ G.curve.toBase).fiber s :=
      pullback.lift (pullback.fst F.curve.toBase t)
        (pullback.snd F.curve.toBase t ≫ φsp) (by
          show pullback.fst F.curve.toBase t ≫ (ρ ≫ G.curve.toBase) =
            (pullback.snd F.curve.toBase t ≫ φsp) ≫ S.fromSpecResidueField s
          rw [hρ, pullback.condition, htφ, Category.assoc]) with hg'def
    have hgmap_fst : gmap ≫ pullback.fst G.curve.toBase (S.fromSpecResidueField s) =
        pullback.fst G.curve.toBase t := by
      rw [hgdef]
      exact (Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _).trans (Category.comp_id _)
    have hgmap_snd : gmap ≫ G.curve.toBase.fiberToSpecResidueField s =
        pullback.snd G.curve.toBase t ≫ φsp := by
      rw [hgdef]
      exact Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _
    have hs' : IsPullback gmap (pullback.snd G.curve.toBase t)
        (G.curve.toBase.fiberToSpecResidueField s) φsp := by
      refine IsPullback.of_right ?_ hgmap_snd
        (IsPullback.of_hasPullback G.curve.toBase (S.fromSpecResidueField s))
      rw [hgmap_fst, ← htφ]
      exact IsPullback.of_hasPullback _ _
    have hg'_fst : g'map ≫ pullback.fst (ρ ≫ G.curve.toBase) (S.fromSpecResidueField s) =
        pullback.fst F.curve.toBase t := by
      rw [hg'def]
      exact pullback.lift_fst _ _ _
    have hg'_snd : g'map ≫ (ρ ≫ G.curve.toBase).fiberToSpecResidueField s =
        pullback.snd F.curve.toBase t ≫ φsp := by
      rw [hg'def]
      exact pullback.lift_snd _ _ _
    have hcomp2 : IsPullback g'map (pullback.snd F.curve.toBase t)
        ((ρ ≫ G.curve.toBase).fiberToSpecResidueField s) φsp := by
      refine IsPullback.of_right ?_ hg'_snd
        (IsPullback.of_hasPullback (ρ ≫ G.curve.toBase) (S.fromSpecResidueField s))
      rw [hg'_fst, ← htφ, hρ]
      exact IsPullback.of_hasPullback _ _
    have hsq : IsPullback g'map rt fs gmap := by
      have hrt_fst : rt ≫ pullback.fst G.curve.toBase t =
          pullback.fst F.curve.toBase t ≫ ρ := by
        rw [hrtdef]
        exact Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
      have hrt_snd : rt ≫ pullback.snd G.curve.toBase t =
          pullback.snd F.curve.toBase t := by
        rw [hrtdef]
        exact (Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _).trans (Category.comp_id _)
      have hg'_fiberι : g'map ≫ (ρ ≫ G.curve.toBase).fiberι s =
          pullback.fst F.curve.toBase t := hg'_fst
      have hgmap_fiberι : gmap ≫ G.curve.toBase.fiberι s =
          pullback.fst G.curve.toBase t := hgmap_fst
      have e : g'map ≫ fs = rt ≫ gmap := by
        apply pullback.hom_ext
        · change (g'map ≫ fs) ≫ G.curve.toBase.fiberι s =
            (rt ≫ gmap) ≫ G.curve.toBase.fiberι s
          exact (by rw [Category.assoc, Stacks.Flatness.fiberHom_fiberι, ← Category.assoc,
              hg'_fiberι]; rfl :
            (g'map ≫ fs) ≫ G.curve.toBase.fiberι s =
              pullback.fst F.curve.toBase t ≫ ρ).trans
            (hrt_fst.symm.trans (by rw [Category.assoc, hgmap_fiberι] :
              rt ≫ pullback.fst G.curve.toBase t =
                (rt ≫ gmap) ≫ G.curve.toBase.fiberι s))
        · change (g'map ≫ fs) ≫ G.curve.toBase.fiberToSpecResidueField s =
            (rt ≫ gmap) ≫ G.curve.toBase.fiberToSpecResidueField s
          exact (by rw [Category.assoc, Stacks.Flatness.fiberHom_fiberToSpecResidueField,
              hg'_snd] :
            (g'map ≫ fs) ≫ G.curve.toBase.fiberToSpecResidueField s =
              pullback.snd F.curve.toBase t ≫ φsp).trans
            ((congrArg (· ≫ φsp) hrt_snd.symm).trans
              ((Category.assoc rt (pullback.snd G.curve.toBase t) φsp).trans
                ((congrArg (rt ≫ ·) hgmap_snd.symm).trans
                  (Category.assoc rt gmap (G.curve.toBase.fiberToSpecResidueField s)).symm)))
      refine (IsPullback.paste_vert_iff hs' e).mp ?_
      have h1 : rt ≫ pullback.snd G.curve.toBase t = pullback.snd F.curve.toBase t :=
        hrt_snd
      have h2 : fs ≫ G.curve.toBase.fiberToSpecResidueField s =
          (ρ ≫ G.curve.toBase).fiberToSpecResidueField s :=
        Stacks.Flatness.fiberHom_fiberToSpecResidueField ρ G.curve.toBase s
      rw [h1, h2]
      exact hcomp2
    haveI : Flat φsp := by rw [hφdef]; infer_instance
    haveI : Surjective φsp := by rw [hφdef]; infer_instance
    haveI : Flat gmap :=
      CategoryTheory.MorphismProperty.of_isPullback hs'.flip inferInstance
    haveI : Surjective gmap :=
      CategoryTheory.MorphismProperty.of_isPullback hs'.flip inferInstance
    haveI : IsProper fs :=
      CategoryTheory.MorphismProperty.of_isPullback
        (Stacks.Flatness.isPullback_fiberHom ρ G.curve.toBase s).flip inferInstance
    have hdimfs : ∀ y : G.curve.toBase.fiber s,
        topologicalKrullDim (fs.fiber y) ≤ ((1 : ℕ) : WithBot ℕ∞) := fun y =>
      (Topology.IsInducing.topologicalKrullDim_le
        (fs.fiberι y).isEmbedding.isInducing).trans
        (TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_fiber_le s)
    obtain ⟨hRfs, hUfs⟩ :=
      Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_and_isIso_of_isPullback_of_surjective
        hsq hdimfs
        (isZero_firstDirectImage_pullback_of_isForgottenMarkFiberContraction hfiber hF Kbar t)
        (isIso_unitToPushforwardUnit_pullback_of_isForgottenMarkFiberContraction hfiber hG Kbar t)
    set e := (Stacks.Flatness.isPullback_fiberHom ρ G.curve.toBase s).isoPullback.trans
      (pullbackSymmetry (G.curve.toBase.fiberι s) ρ) with hedef
    have he : e.hom ≫ pullback.snd ρ (G.curve.toBase.fiberι s) = fs := by
      have h1 := (Stacks.Flatness.isPullback_fiberHom ρ G.curve.toBase s).isoPullback_hom_fst
      rw [hfsdef, hedef]
      simp only [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd]
      exact h1
    have hR : CategoryTheory.Limits.IsZero
        (Stacks.AlgebraicGeometry.TopDegreeBaseChange.firstDirectImageStructureSheaf
          (pullback.snd ρ (G.curve.toBase.fiberι s))) := by
      have hsq2 : IsPullback e.hom fs
          (pullback.snd ρ (G.curve.toBase.fiberι s)) (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
      have hdimsnd : ∀ y : G.curve.toBase.fiber s,
          topologicalKrullDim ((pullback.snd ρ (G.curve.toBase.fiberι s)).fiber y) ≤
            ((1 : ℕ) : WithBot ℕ∞) := by
        intro y
        have hind : Topology.IsInducing
            ((pullback.snd ρ (G.curve.toBase.fiberι s)).fiberι y ≫ e.inv).base := by
          rw [Scheme.Hom.comp_base]
          exact ((Scheme.homeoOfIso (asIso e.inv)).isInducing).comp
            (((pullback.snd ρ (G.curve.toBase.fiberι s)).fiberι y).isEmbedding.isInducing)
        exact hind.topologicalKrullDim_le.trans
          (TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_fiber_le s)
      exact (Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_and_isIso_of_isPullback_of_surjective
        hsq2 hdimsnd hRfs hUfs).1
    have hU : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit
        (pullback.snd ρ (G.curve.toBase.fiberι s))) := by
      have h1 : pullback.snd ρ (G.curve.toBase.fiberι s) = e.inv ≫ fs := by
        rw [← he]
        simp [Category.assoc]
      haveI : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit fs) := hUfs
      haveI : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit e.inv) :=
        Stacks.Models.SpecialFibreIso.isIso_unitToPushforwardUnit_of_isIso _
      rw [h1, ← Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit_comp]
      infer_instance
    haveI : LocallyOfFinitePresentation (ρ ≫ G.curve.toBase) := by
      rw [hcomp]; infer_instance
    obtain ⟨V, hVcov, -, -, -, -, hVrestr, -⟩ :=
      Stacks.AlgebraicGeometry.TopDegreeBaseChange.exists_isOpen_isIso_unitToPushforwardUnit_of_specialFibre
        ρ G.curve.toBase s (by
          intro x _
          rw [hcomp]
          exact (Stacks.AlgebraicGeometry.flat_iff_forall_isFlatAt F.curve.toBase).mp inferInstance x)
        hdimfs hR hU
    exact ⟨V, hVcov, hVrestr⟩
  apply Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_stalk
  intro y
  obtain ⟨V, hVcov, hVrestr⟩ := key (G.curve.toBase y)
  exact Stacks.BlowupTwistUnit.isIso_stalk_of_isIso_restrict _ V hVrestr y (hVcov y rfl)

@[blueprint "qstab2_part1_compat_uniqueness"]
theorem qstab2Part1CompatUniqueness
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk V.structureMap)))
    (hn : 0 < n)
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (hζ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap (n - 1) S ζ.obj β)
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (hmarks : ∀ i : Fin (n - 1),
      ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ =
        ζ.obj.of.obj.curve.marking i)
    (hfiber : IsForgottenMarkFiberContraction ξ.obj.of.obj ζ.obj.of.obj ⟨0, hn⟩ ρ hbase) :
    (∀ (ζ' : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
      (_hβ' : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
        V.scheme V.structureMap (n - 1) S ζ'.obj β)
      (ρ' : ξ.obj.of.obj.curve.total ⟶ ζ'.obj.of.obj.curve.total)
      (hbase' : ρ' ≫ ζ'.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase),
      (ρ' ≫ ζ'.obj.of.obj.map = ξ.obj.of.obj.map) →
      (∀ i : Fin (n - 1),
        ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ' =
          ζ'.obj.of.obj.curve.marking i) →
      IsForgottenMarkFiberContraction ξ.obj.of.obj ζ'.obj.of.obj ⟨0, hn⟩ ρ' hbase' →
      ∃! e : ζ ≅ ζ', ρ ≫ e.hom.hom.iso.hom.hom.curve.hom = ρ') := by
  intro ζ' _hβ' ρ' hbase' hmap' hmarks' hfiber'
  have hF : Stack.GenusZero ξ.obj.of.obj.curve.toBase := ξ.obj.of.property
  have hG : Stack.GenusZero ζ.obj.of.obj.curve.toBase := ζ.obj.of.property
  have hG' : Stack.GenusZero ζ'.obj.of.obj.curve.toBase := ζ'.obj.of.property
  have hIso : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ρ) :=
    isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfiber hF hG
  have hIso' : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ρ') :=
    isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfiber' hF hG'
  exact compatUniqueness_of_app_and_factorsThrough V n S ξ hn ζ ρ hbase hmap hmarks hfiber
    ζ' ρ' hbase' hmap' hmarks' hfiber'
    (fun U => Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit ρ hIso U)
    (fun U => Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit ρ' hIso' U)
    (factorsThrough_of_isForgottenMarkFiberContraction hfiber hfiber')
    (factorsThrough_of_isForgottenMarkFiberContraction hfiber' hfiber)

end HodgeAtoms
