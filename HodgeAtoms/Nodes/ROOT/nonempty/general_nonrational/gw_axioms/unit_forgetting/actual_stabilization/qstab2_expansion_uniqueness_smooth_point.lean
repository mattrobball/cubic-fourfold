module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_branch
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_off_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_two_nodes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import StacksFrontier.AlgebraicGeometry.Curves.NodeStalkCharacterization
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SubcurveFieldExtension
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.RingTheory.RegularLocalRing.Basic

public section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A point of a prestable curve over a field which lies in the smooth locus and is not its only
generization has a discrete valuation ring as local ring. -/
private theorem exists_isDiscreteValuationRing_stalk_of_mem_smoothLocus {K : Type u} [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [PrestableFamily p] (x : X)
    (hx : x ∈ p.smoothLocus) (z : X) (hz : z ⤳ x) (hzx : z ≠ x) :
    ∃ _ : IsDomain (X.presheaf.stalk x), IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : Smooth (p.smoothLocus.ι ≫ p) := p.smooth_smoothLocus_ι_comp
  have hreg : IsRegularLocalRing (X.presheaf.stalk x) := by
    have h := Stacks.Root.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field
      (p.smoothLocus.ι ≫ p) ⟨x, hx⟩
    exact IsRegularLocalRing.of_ringEquiv
      (p.smoothLocus.stalkIso ⟨x, hx⟩).commRingCatIsoToRingEquiv
  have hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1 := by
    have : PureRelativeDimension 1 p := inferInstance
    refine (Stacks.AlgebraicGeometry.ringKrullDim_stalk_le_topologicalKrullDim x).trans ?_
    refine (topologicalKrullDim_le_add_of_relativeDimensionLE (d := 1) p).trans ?_
    have h0 : topologicalKrullDim (Spec (CommRingCat.of K)) = 0 :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (CommRingCat.of K)).trans
        (ringKrullDim_eq_zero_of_field K)
    rw [h0, zero_add]
    exact le_of_eq Nat.cast_one
  have hdim0 : ¬ ringKrullDim (X.presheaf.stalk x) ≤ 0 := by
    intro h
    have : Ring.KrullDimLE 0 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr (by simpa using h)
    have hfield : IsField (X.presheaf.stalk x) := Ring.KrullDimLE.isField_of_isDomain
    have hmem : z ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hz
    obtain ⟨q, hq⟩ := hmem
    have hm : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield
    have hcl : q = IsLocalRing.closedPoint (X.presheaf.stalk x) := by
      refine PrimeSpectrum.ext ?_
      change q.asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x)
      rw [hm, eq_bot_iff, ← hm]
      exact IsLocalRing.le_maximalIdeal q.isPrime.ne_top
    exact hzx (by rw [← hq, hcl, Scheme.fromSpecStalk_closedPoint])
  have h1 : ∀ d : WithBot ℕ∞, d ≤ 1 → ¬ d ≤ 0 → d = 1 := by
    intro d h1 h0
    induction d with
    | bot => exact absurd bot_le h0
    | coe e =>
      induction e with
      | top => exact absurd (WithBot.coe_le_coe.mp (show ((⊤ : ℕ∞) : WithBot ℕ∞) ≤
          ((1 : ℕ∞) : WithBot ℕ∞) from h1)) (by simp)
      | coe k =>
        have hk1 : k ≤ 1 := by exact_mod_cast h1
        have hk0 : ¬ k ≤ 0 := fun h => h0 (by exact_mod_cast h)
        have : k = 1 := by omega
        subst this
        rfl
  exact ⟨inferInstance, (TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one
    (R := X.presheaf.stalk x)).mpr (h1 _ hdim hdim0)⟩

/-- **No contracted component over a smooth unmarked geometric point.** Let `r` be a morphism
over an algebraically closed field from a genus-zero `(n+1)`-marked curve `C` to an `n`-marked
curve `D` carrying the marking `i+1` to the marking `i`, and let `E` be a component of `C` with
three special points, through the first marking, which is the whole fibre of `r` over `p` and off
which `r` is an isomorphism. Then `p` is not a smooth unmarked point of `D`, provided the interior
of every component of `C` is smooth. -/
private theorem false_of_contracted_over_smooth_unmarked {K : Type u} [Field K] [IsAlgClosed K]
    {n : ℕ} (C : PointedPrestableFamily (Spec (.of K)) (n + 1))
    (D : PointedPrestableFamily (Spec (.of K)) n) (r : C.total ⟶ D.total)
    (hr : r ≫ D.toBase = C.toBase) (hmarks : ∀ i : Fin n, C.marking i.succ ≫ r = D.marking i)
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C.total.ringCatSheaf) 1))
    (hint : ∀ E ∈ irreducibleComponents C.total, interior E ⊆ C.toBase.smoothLocus)
    {E : Set C.total} (hE : E ∈ irreducibleComponents C.total)
    (h0 : C.marking 0 (IsLocalRing.closedPoint K) ∈ E)
    (h3 : specialPointCount C hE.1.genericPoint = 3)
    (p : D.total) (hp : IsClosed ({p} : Set D.total)) (hpre : r ⁻¹' {p} = E)
    (hiso : IsIso (pullback.snd r
      (Scheme.Opens.ι (⟨{p}ᶜ, hp.isOpen_compl⟩ : D.total.Opens))))
    (hsm : p ∈ D.toBase.smoothLocus) (hun : ∀ i : Fin n, p ∉ Set.range (D.marking i)) :
    False := by
  have : PrestableFamily C.toBase := C.prestableFamily
  have : IsProper C.toBase := C.prestableFamily.toIsProper
  have : PrestableFamily D.toBase := D.prestableFamily
  have : IsProper D.toBase := D.prestableFamily.toIsProper
  have : AlgebraicGeometry.IsNoetherian C.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K C.toBase
  have : IsProper (r ≫ D.toBase) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r D.toBase
  have hfib : ∀ z, z ∈ E ↔ r z = p := fun z => by
    rw [← hpre, Set.mem_preimage, Set.mem_singleton_iff]
  have hm : ∀ i : Fin (n + 1), i ≠ 0 → ∀ s, C.marking i s ∉ E := by
    intro i hi s hs
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    refine hun j ⟨s, ?_⟩
    rw [← hmarks j, Scheme.Hom.comp_apply]
    exact (hfib _).mp hs
  obtain ⟨a, b, haE, hbE, hab, ha, hb⟩ :=
    exists_two_notMem_smoothLocus_of_specialPointCount_eq_three C hX hE 0 h3 hm
  -- a non-smooth point of `E` has a generization off `E`
  have hgen : ∀ a : C.total, a ∈ E → a ∉ C.toBase.smoothLocus → ∃ a' : C.total, a' ⤳ a ∧ a' ∉ E := by
    intro a haE ha
    have hfin : (irreducibleComponents C.total \ {E}).Finite :=
      (NoetherianSpace.finite_irreducibleComponents (α := C.total)).subset Set.sdiff_subset
    have hclosed : IsClosed (⋃ Z ∈ irreducibleComponents C.total \ {E}, Z) :=
      hfin.isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
    have hacl : a ∈ closure Eᶜ := by
      rw [closure_compl]
      exact fun h => ha (hint E hE h)
    have hsub : Eᶜ ⊆ ⋃ Z ∈ irreducibleComponents C.total \ {E}, Z := by
      intro z hz
      refine Set.mem_biUnion (x := irreducibleComponent z)
        ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩ mem_irreducibleComponent
      intro h
      rw [Set.mem_singleton_iff] at h
      exact hz (h ▸ mem_irreducibleComponent)
    have haU := closure_minimal hsub hclosed hacl
    rw [Set.mem_iUnion₂] at haU
    obtain ⟨Z, ⟨hZ, hZE⟩, haZ⟩ := haU
    have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    refine ⟨hZ.1.genericPoint, ?_, ?_⟩
    · exact (hZ.1.isGenericPoint_genericPoint hZc).specializes haZ
    · intro h
      have hEc : IsClosed E := isClosed_of_mem_irreducibleComponents E hE
      have hZsub : Z ⊆ E := by
        rw [← (hZ.1.isGenericPoint_genericPoint hZc).def]
        exact hEc.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h)
      exact hZE (Set.Subset.antisymm hZsub (hZ.2 hE.1 hZsub))
  obtain ⟨a', haa, ha'⟩ := hgen a haE ha
  obtain ⟨b', hbb, hb'⟩ := hgen b hbE hb
  have hra : r a = p := (hfib _).mp haE
  have hrb : r b = p := (hfib _).mp hbE
  have hra' : r a' ≠ p := fun h => ha' ((hfib _).mpr h)
  have hrb' : r b' ≠ p := fun h => hb' ((hfib _).mpr h)
  obtain ⟨hdom, hdvr⟩ := exists_isDiscreteValuationRing_stalk_of_mem_smoothLocus D.toBase p hsm
    (r a') (hra ▸ haa.map r.continuous) hra'
  have : IsIso (r ∣_ (⟨{p}ᶜ, hp.isOpen_compl⟩ : D.total.Opens)) := by
    have := hiso
    rw [← (isPullback_morphismRestrict r _).flip.isoPullback_hom_snd]
    infer_instance
  exact hab (eq_of_specializes_of_isIso_morphismRestrict_compl r p
    (⟨{p}ᶜ, hp.isOpen_compl⟩ : D.total.Opens) rfl hra hrb haa hbb hra' hrb')

/-- **Smooth unmarked points.** A forgotten-first-mark fibre contraction of genus-zero prestable
maps which carries the remaining markings to the markings of the target is an isomorphism over a
neighbourhood of every smooth unmarked point of the target, provided that on every geometric fibre
of the source the interior of each irreducible component lies in the smooth locus. -/
theorem exists_isIso_morphismRestrict_of_mem_smoothLocus_of_unmarked {V S : Scheme.{u}}
    {q : V ⟶ S} {n : ℕ} {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hmarks : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (hint : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
      ∀ E ∈ irreducibleComponents (F.pullback t).curve.total,
        interior E ⊆ (F.pullback t).curve.toBase.smoothLocus)
    (y : G.curve.total) (hsm : y ∈ G.curve.toBase.smoothLocus)
    (hun : ∀ i : Fin n, y ∉ Set.range (G.curve.marking i)) :
    ∃ W : G.curve.total.Opens, y ∈ W ∧ IsIso (r ∣_ W) := by
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r G.curve.toBase
  have : PrestableFamily G.curve.toBase := G.curve.prestableFamily
  refine exists_isIso_morphismRestrict_of_finite_preimage r
    (Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)) y
    (finite_preimage_of_isForgottenMarkFiberContraction_of_exists_ne hfib y ?_)
  intro K _ _ t E hE hxE hcount
  by_contra hcon
  push Not at hcon
  obtain ⟨rt, hrtdef⟩ : ∃ rt : pullback F.curve.toBase t ⟶ pullback G.curve.toBase t,
      rt = pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
        (by simpa using hr.symm) (by simp) := ⟨_, rfl⟩
  have hm : rt ≫ pullback.fst G.curve.toBase t = pullback.fst F.curve.toBase t ≫ r := by
    rw [hrtdef]
    exact pullback.lift_fst _ _ _
  have hms : rt ≫ pullback.snd G.curve.toBase t = pullback.snd F.curve.toBase t := by
    rw [hrtdef]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have h := (isForgottenMarkFiberContraction_iff F G 0 r hr).mp hfib K t
  dsimp only at h
  rw [← hrtdef] at h
  change (IsIso rt ∨ _) ∧ _ at h
  obtain ⟨-, -, hex⟩ := h
  obtain ⟨p, hp, hpre, -, hsnd⟩ := hex E hE hxE hcount
  have h0 : (F.pullback t).curve.marking 0 (IsLocalRing.closedPoint K) ∈ E := hxE rfl
  have hpy : pullback.fst G.curve.toBase t p = y := by
    have hz : rt ((F.pullback t).curve.marking 0 (IsLocalRing.closedPoint K)) = p :=
      (Set.ext_iff.mp hpre _).mpr h0
    rw [← hz]
    change (rt ≫ pullback.fst G.curve.toBase t) _ = y
    rw [hm]
    exact hcon _ h0
  have hmarkst : ∀ i : Fin n, (F.pullback t).curve.marking i.succ ≫ rt =
      (G.pullback t).curve.marking i := by
    intro i
    refine pullback.hom_ext ?_ ?_
    · have h1 := F.curve.pullback_marking_fst t i.succ
      have h2 := G.curve.pullback_marking_fst t i
      refine (Category.assoc _ _ _).trans
        ((congrArg ((F.pullback t).curve.marking i.succ ≫ ·) hm).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) h1).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (hmarks i)).trans h2.symm)
    · refine (Category.assoc _ _ _).trans
        ((congrArg ((F.pullback t).curve.marking i.succ ≫ ·) hms).trans ?_)
      exact ((F.curve.pullback t).marking_comp_toBase i.succ).trans
        ((G.curve.pullback t).marking_comp_toBase i).symm
  have hsmt : p ∈ (G.pullback t).curve.toBase.smoothLocus := by
    refine G.curve.toBase.preimage_smoothLocus_le_smoothLocus_pullback_snd t
      (?_ : p ∈ pullback.fst G.curve.toBase t ⁻¹ᵁ G.curve.toBase.smoothLocus)
    change pullback.fst G.curve.toBase t p ∈ G.curve.toBase.smoothLocus
    rw [hpy]
    exact hsm
  have hunt : ∀ i : Fin n, p ∉ Set.range ((G.pullback t).curve.marking i) := by
    rintro i ⟨s, hs⟩
    refine hun i ⟨t s, ?_⟩
    rw [← hpy, ← hs]
    exact congrArg (fun f => f s) (G.curve.pullback_marking_fst t i).symm
  have hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (F.pullback t).curve.total.ringCatSheaf) 1) := hF K t
  exact false_of_contracted_over_smooth_unmarked (F.pullback t).curve (G.pullback t).curve rt
    hms hmarkst hX (hint K t) hE.mem_irreducibleComponents h0 hcount p hp hpre hsnd hsmt hunt

end HodgeAtoms
