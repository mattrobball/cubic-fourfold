module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.Topology.WedgeSum
public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace HodgeAtoms

/-- A finite wedge of contractible open pieces of `P`, identified by `p` only at their
centres, is contractible: it is the wedge sum of the pieces, and each piece deformation
retracts onto its centre relative to that centre. -/
theorem contractibleSpace_subtype_image_iUnion_of_homotopyRel {P X ι : Type}
    [TopologicalSpace P] [TopologicalSpace X] {p : P → X} (hpcont : Continuous p)
    (hpclosed : IsClosedMap p) [Finite ι] [Nonempty ι] (V : ι → Set P) (c : ι → P) (f0 : X)
    (hc : ∀ i, c i ∈ V i) (hVopen : ∀ i, IsOpen (V i))
    (hVdisj : Pairwise (Function.onFun Disjoint V))
    (hcp : ∀ i, p (c i) = f0)
    (hcap : ∀ i, V i ∩ Set.range c = {c i})
    (hsat : p ⁻¹' (p '' ⋃ i, V i) = ⋃ i, V i)
    (hinj : ∀ a ∈ ⋃ i, V i, ∀ b ∈ ⋃ i, V i, p a = p b →
      a = b ∨ (a ∈ Set.range c ∧ b ∈ Set.range c))
    (hhom : ∀ i, Nonempty ((ContinuousMap.id ↥(V i)).HomotopyRel
      (ContinuousMap.const ↥(V i) ⟨c i, hc i⟩) {⟨c i, hc i⟩})) :
    ContractibleSpace ↥(p '' ⋃ i, V i) := by
  obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
  have hf0U : f0 ∈ p '' ⋃ i, V i :=
    ⟨c i0, Set.mem_iUnion.2 ⟨i0, hc i0⟩, hcp i0⟩
  -- The branch maps into the image, and the induced wedge map.
  let br : ∀ i, C(↥(V i), ↥(p '' ⋃ i, V i)) := fun i =>
    ⟨fun v => ⟨p v.1, ⟨v.1, Set.mem_iUnion.2 ⟨i, v.2⟩, rfl⟩⟩,
      (hpcont.comp continuous_subtypeVal).subtype_mk _⟩
  let Fmap : C(TauCeti.WedgeSum (fun i => (⟨c i, hc i⟩ : ↥(V i))), ↥(p '' ⋃ i, V i)) :=
    TauCeti.WedgeSum.lift br ⟨f0, hf0U⟩ (fun i => Subtype.ext (hcp i))
  have hFbase : Fmap (TauCeti.WedgeSum.base _) = ⟨f0, hf0U⟩ :=
    TauCeti.WedgeSum.lift_base _ _ _
  have hFincl : ∀ (i) (v : ↥(V i)), Fmap (TauCeti.WedgeSum.incl _ i v) =
      ⟨p v.1, ⟨v.1, Set.mem_iUnion.2 ⟨i, v.2⟩, rfl⟩⟩ :=
    fun i v => TauCeti.WedgeSum.lift_incl _ _ _ _ _
  have hcenter : ∀ (i) (v : ↥(V i)), p v.1 = f0 -> v = ⟨c i, hc i⟩ := by
    intro i v hv
    rcases hinj v.1 (Set.mem_iUnion.2 ⟨i, v.2⟩) (c i) (Set.mem_iUnion.2 ⟨i, hc i⟩)
        (by rw [hv, hcp i]) with h | h
    · exact Subtype.ext h
    · have hmem : v.1 ∈ V i ∩ Set.range c := ⟨v.2, h.1⟩
      rw [hcap i] at hmem
      exact Subtype.ext (Set.mem_singleton_iff.1 hmem)
  have hFbij : Function.Bijective Fmap := by
    constructor
    · intro w1 w2 h
      induction w1 using TauCeti.WedgeSum.ind with
      | base =>
        induction w2 using TauCeti.WedgeSum.ind with
        | base => rfl
        | incl j b =>
          rw [hFbase, hFincl] at h
          have hb : p b.1 = f0 := (congrArg Subtype.val h).symm
          rw [hcenter j b hb]
          exact (TauCeti.WedgeSum.incl_apply_self j).symm
      | incl i a =>
        induction w2 using TauCeti.WedgeSum.ind with
        | base =>
          rw [hFbase, hFincl] at h
          have ha : p a.1 = f0 := congrArg Subtype.val h
          rw [hcenter i a ha]
          exact TauCeti.WedgeSum.incl_apply_self i
        | incl j b =>
          rw [hFincl, hFincl] at h
          have hpab : p a.1 = p b.1 := congrArg Subtype.val h
          rcases hinj a.1 (Set.mem_iUnion.2 ⟨i, a.2⟩) b.1 (Set.mem_iUnion.2 ⟨j, b.2⟩)
              hpab with heq | ⟨ha, hb⟩
          · by_cases hij : i = j
            · subst hij
              have hab : a = b := Subtype.ext heq
              rw [hab]
            · exfalso
              exact Set.disjoint_left.1 (hVdisj hij) a.2 (by rw [heq]; exact b.2)
          · have ha' : a.1 = c i := by
              have hmem : a.1 ∈ V i ∩ Set.range c := ⟨a.2, ha⟩
              rw [hcap i] at hmem
              exact Set.mem_singleton_iff.1 hmem
            have hb' : b.1 = c j := by
              have hmem : b.1 ∈ V j ∩ Set.range c := ⟨b.2, hb⟩
              rw [hcap j] at hmem
              exact Set.mem_singleton_iff.1 hmem
            rw [show a = ⟨c i, hc i⟩ from Subtype.ext ha',
              show b = ⟨c j, hc j⟩ from Subtype.ext hb']
            exact (TauCeti.WedgeSum.incl_apply_self i).trans
              (TauCeti.WedgeSum.incl_apply_self j).symm
    · intro u
      obtain ⟨v, hv, hpv⟩ := u.2
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
      exact ⟨TauCeti.WedgeSum.incl _ i ⟨v, hi⟩, by
        rw [hFincl]; exact Subtype.ext hpv⟩
  -- The map from the sigma type onto the image is a closed quotient map.
  have hΦquot : Topology.IsQuotientMap
      (fun q : Σ i, ↥(V i) => (⟨p q.2.1, ⟨q.2.1, Set.mem_iUnion.2 ⟨q.1, q.2.2⟩, rfl⟩⟩ :
        ↥(p '' ⋃ i, V i))) := by
    have hΦcont : Continuous (fun q : Σ i, ↥(V i) =>
        (⟨p q.2.1, ⟨q.2.1, Set.mem_iUnion.2 ⟨q.1, q.2.2⟩, rfl⟩⟩ : ↥(p '' ⋃ i, V i))) :=
      continuous_sigma_iff.2 fun i =>
        (hpcont.comp continuous_subtypeVal).subtype_mk _
    have hΦsurj : Function.Surjective (fun q : Σ i, ↥(V i) =>
        (⟨p q.2.1, ⟨q.2.1, Set.mem_iUnion.2 ⟨q.1, q.2.2⟩, rfl⟩⟩ : ↥(p '' ⋃ i, V i))) := by
      intro u
      obtain ⟨v, hv, hpv⟩ := u.2
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
      exact ⟨⟨i, ⟨v, hi⟩⟩, Subtype.ext hpv⟩
    have hΦclosed : IsClosedMap (fun q : Σ i, ↥(V i) =>
        (⟨p q.2.1, ⟨q.2.1, Set.mem_iUnion.2 ⟨q.1, q.2.2⟩, rfl⟩⟩ : ↥(p '' ⋃ i, V i))) := by
      intro C hC
      have himg : (fun q : Σ i, ↥(V i) =>
            (⟨p q.2.1, ⟨q.2.1, Set.mem_iUnion.2 ⟨q.1, q.2.2⟩, rfl⟩⟩ :
              ↥(p '' ⋃ i, V i))) '' C =
          ⋃ i, br i '' (@Sigma.mk ι (fun i => ↥(V i)) i ⁻¹' C) := by
        ext u
        constructor
        · rintro ⟨q, hqC, rfl⟩
          exact Set.mem_iUnion.2 ⟨q.1, ⟨q.2, hqC, rfl⟩⟩
        · intro hu
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu
          obtain ⟨v, hvC, rfl⟩ := hi
          exact ⟨⟨i, v⟩, hvC, rfl⟩
      rw [himg]
      apply isClosed_iUnion_of_finite
      intro i
      have hD : IsClosed (Sigma.mk i ⁻¹' C) := (isClosed_sigma_iff.1 hC) i
      have hVi_closed : IsClosed (Subtype.val ⁻¹' (V i) : Set ↥(⋃ j, V j)) := by
        have hopen : IsOpen (Subtype.val ⁻¹' (⋃ j ∈ {j | j ≠ i}, V j) :
            Set ↥(⋃ j, V j)) :=
          (isOpen_iUnion fun j => isOpen_iUnion fun _ => hVopen j).preimage
            continuous_subtypeVal
        have heq : (Subtype.val ⁻¹' (V i) : Set ↥(⋃ j, V j)) =
            (Subtype.val ⁻¹' (⋃ j ∈ {j | j ≠ i}, V j))ᶜ := by
          ext ⟨v, hvS⟩
          simp only [Set.mem_preimage, Set.mem_compl_iff]
          constructor
          · intro hvi hvmem
            obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hvmem
            obtain ⟨hj', hjv⟩ := Set.mem_iUnion.1 hj
            exact Set.disjoint_left.1 (hVdisj hj') hjv hvi
          · intro hnot
            obtain ⟨j, hjv⟩ := Set.mem_iUnion.1 hvS
            by_cases hji : j = i
            · subst hji; exact hjv
            · exact absurd (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hji, hjv⟩⟩) hnot
        rw [heq]
        exact hopen.isClosed_compl
      have hE' : IsClosed ((fun v : ↥(V i) =>
            (⟨v.1, Set.mem_iUnion.2 ⟨i, v.2⟩⟩ : ↥(⋃ j, V j))) ''
          (@Sigma.mk ι (fun i => ↥(V i)) i ⁻¹' C)) := by
        obtain ⟨F, hFclosed, hFeq⟩ := isClosed_induced_iff.1 hD
        have heq2 : (fun v : ↥(V i) =>
              (⟨v.1, Set.mem_iUnion.2 ⟨i, v.2⟩⟩ : ↥(⋃ j, V j))) ''
            (@Sigma.mk ι (fun i => ↥(V i)) i ⁻¹' C) =
            Subtype.val ⁻¹' F ∩ Subtype.val ⁻¹' (V i) := by
          ext ⟨v, hvS⟩
          simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
          constructor
          · rintro ⟨w, hw, hw2⟩
            have hv1 : v = w.1 := (congrArg Subtype.val hw2).symm
            subst hv1
            have hwF : w ∈ Subtype.val ⁻¹' F := by
              rw [hFeq]; exact hw
            exact ⟨hwF, w.2⟩
          · rintro ⟨hvF, hvVi⟩
            have hvF' : (⟨v, hvVi⟩ : ↥(V i)) ∈ Subtype.val ⁻¹' F := hvF
            rw [hFeq] at hvF'
            exact ⟨⟨v, hvVi⟩, hvF', Subtype.ext rfl⟩
        rw [heq2]
        exact (hFclosed.preimage continuous_subtypeVal).inter hVi_closed
      obtain ⟨F, hFclosed, hFeq⟩ := isClosed_induced_iff.1 hE'
      have hfin : br i '' (@Sigma.mk ι (fun i => ↥(V i)) i ⁻¹' C) =
          Subtype.val ⁻¹' (p '' F) := by
        ext u
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨w.1, ?_, rfl⟩
          have hwE : (⟨w.1, Set.mem_iUnion.2 ⟨i, w.2⟩⟩ : ↥(⋃ j, V j)) ∈
              Subtype.val ⁻¹' F := by
            rw [hFeq]; exact ⟨w, hw, rfl⟩
          exact hwE
        · rintro ⟨v, hvF, hpv⟩
          have hvS : v ∈ ⋃ j, V j := by
            have hvmem1 : p v ∈ p '' ⋃ j, V j := hpv.symm ▸ u.2
            have hvmem : v ∈ p ⁻¹' (p '' ⋃ j, V j) := hvmem1
            rwa [hsat] at hvmem
          have hvE : (⟨v, hvS⟩ : ↥(⋃ j, V j)) ∈ (fun w : ↥(V i) =>
              (⟨w.1, Set.mem_iUnion.2 ⟨i, w.2⟩⟩ : ↥(⋃ j, V j))) ''
              (@Sigma.mk ι (fun i => ↥(V i)) i ⁻¹' C) := by
            rw [← hFeq]; exact hvF
          obtain ⟨w, hwD, hwv⟩ := hvE
          refine ⟨w, hwD, ?_⟩
          apply Subtype.ext
          have hw1 : w.1 = v := congrArg Subtype.val hwv
          show p w.1 = u.1
          rw [hw1]; exact hpv
      rw [hfin]
      exact (hpclosed F hFclosed).preimage continuous_subtypeVal
    exact hΦclosed.isQuotientMap hΦcont hΦsurj
  have hGcont : Continuous (Equiv.ofBijective Fmap hFbij).symm := by
    rw [hΦquot.continuous_iff]
    have hcomp : (Equiv.ofBijective Fmap hFbij).symm ∘
        (fun q : Σ i, ↥(V i) => (⟨p q.2.1, ⟨q.2.1, Set.mem_iUnion.2 ⟨q.1, q.2.2⟩, rfl⟩⟩ :
          ↥(p '' ⋃ i, V i))) =
        fun q => TauCeti.WedgeSum.incl _ q.1 q.2 := by
      funext ⟨i, v⟩
      apply hFbij.1
      simp only [Function.comp_apply]
      change (Equiv.ofBijective Fmap hFbij)
          ((Equiv.ofBijective Fmap hFbij).symm _) = _
      rw [Equiv.apply_symm_apply, hFincl]
    rw [hcomp]
    exact continuous_sigma_iff.2 fun i =>
      (TauCeti.WedgeSum.incl (fun i => (⟨c i, hc i⟩ : ↥(V i))) i).continuous
  let e : TauCeti.WedgeSum (fun i => (⟨c i, hc i⟩ : ↥(V i))) ≃ₜ ↥(p '' ⋃ i, V i) :=
    ⟨Equiv.ofBijective Fmap hFbij, Fmap.continuous, hGcont⟩
  exact (e.contractibleSpace_iff).1 (TauCeti.WedgeSum.contractibleSpace hhom)

/-- **Homology of a finite identification is surjective in degree two.** For a surjection
`p : P → X` of compact Hausdorff spaces which is injective off the finite set `p ⁻¹' F`,
where every point of `p ⁻¹' F` has arbitrarily small open neighbourhoods deformation
retracting onto it relative to itself, the induced map `H₂(P; ℤ) → H₂(X; ℤ)` is onto. -/
theorem normalizationHomologyTwo_surjective {X P : Type} [TopologicalSpace X]
    [TopologicalSpace P] [CompactSpace X] [T2Space X] [CompactSpace P] [T2Space P]
    {p : P → X} (hp : Continuous p) (hsurj : Function.Surjective p) {F : Set X}
    (hFfin : F.Finite) (hF'fin : (p ⁻¹' F).Finite)
    (hinj : Set.InjOn p (p ⁻¹' F)ᶜ)
    (hD : ∀ y ∈ p ⁻¹' F, ∀ U : Set P, IsOpen U → y ∈ U →
      ∃ V : Set P, IsOpen V ∧ ∃ hy : y ∈ V, V ⊆ U ∧
        Nonempty ((ContinuousMap.id ↥V).HomotopyRel
          (ContinuousMap.const ↥V ⟨y, hy⟩) {⟨y, hy⟩})) :
    Function.Surjective
      (HodgeAtoms.IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom ⟨p, hp⟩)) := by
  have hpclosed : IsClosedMap p := hp.isClosedMap
  have hpquot : Topology.IsQuotientMap p := hpclosed.isQuotientMap hp hsurj
  haveI : Fintype ↥(p ⁻¹' F) := hF'fin.fintype
  haveI : Fintype ↥F := hFfin.fintype
  obtain ⟨W, hW, hWdisj⟩ := hF'fin.t2_separation
  obtain ⟨A, hA, hAdisj⟩ := hFfin.t2_separation
  have hex : ∀ i : ↥(p ⁻¹' F), ∃ V : Set P, IsOpen V ∧ ∃ hy : i.1 ∈ V,
      V ⊆ W i.1 ∩ p ⁻¹' (A (p i.1)) ∧
        Nonempty ((ContinuousMap.id ↥V).HomotopyRel
          (ContinuousMap.const ↥V ⟨i.1, hy⟩) {⟨i.1, hy⟩}) := by
    intro i
    exact hD i.1 i.2 _ ((hW i.1).2.inter ((hA (p i.1)).2.preimage hp))
      ⟨(hW i.1).1, (hA (p i.1)).1⟩
  choose V hVopen hyV hVsub hVhom using hex
  have hVdisj : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    exact Disjoint.mono ((hVsub i).trans Set.inter_subset_left)
      ((hVsub j).trans Set.inter_subset_left)
      (hWdisj i.2 j.2 (fun h => hij (Subtype.ext h)))
  have hVcap : ∀ i : ↥(p ⁻¹' F), V i ∩ (p ⁻¹' F) = {i.1} := by
    intro i
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzV, hzF'⟩
      by_contra hne
      exact Set.disjoint_left.1 (hWdisj i.2 hzF' (fun h => hne h.symm))
        ((hVsub i hzV).1) ((hW z).1)
    · rintro rfl
      exact ⟨hyV i, i.2⟩
  have hAcap : ∀ f : ↥F, A f.1 ∩ F = {f.1} := by
    intro f
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzA, hzF⟩
      by_contra hne
      exact Set.disjoint_left.1 (hAdisj f.2 hzF (fun h => hne h.symm)) hzA
        ((hA z).1)
    · rintro rfl
      exact ⟨(hA f.1).1, f.2⟩
  have hVsubA : ∀ i : ↥(p ⁻¹' F), V i ⊆ p ⁻¹' (A (p i.1)) :=
    fun i => (hVsub i).trans Set.inter_subset_right
  -- Saturation of the union `S` and of each fibre piece.
  have hsatS : p ⁻¹' (p '' ⋃ i, V i) = ⋃ i, V i := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, hpv⟩
      obtain ⟨i, hi⟩ := hv
      by_cases hz : z ∈ p ⁻¹' F
      · exact ⟨⟨z, hz⟩, hyV ⟨z, hz⟩⟩
      · have hvF' : v ∉ p ⁻¹' F := by
          intro hvF'
          apply hz
          show p z ∈ F
          rw [← hpv]; exact hvF'
        have hzv : z = v := hinj hz hvF' hpv.symm
        rw [hzv]
        exact ⟨i, hi⟩
    · intro hz
      exact ⟨z, hz, rfl⟩
  have hsatf : ∀ f : ↥F, p ⁻¹' (p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) =
      ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1 := by
    intro f
    ext z
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, hpv⟩
      obtain ⟨i, hi⟩ := hv
      by_cases hz : z ∈ p ⁻¹' F
      · have hpzA : p z ∈ A f.1 := hpv.symm ▸ (i.2 ▸ hVsubA i.1 hi)
        have hpz : p z = f.1 := by
          have hmem : p z ∈ A f.1 ∩ F := ⟨hpzA, hz⟩
          rw [hAcap f] at hmem
          exact Set.mem_singleton_iff.1 hmem
        exact ⟨⟨⟨z, hz⟩, hpz⟩, hyV ⟨z, hz⟩⟩
      · have hvF' : v ∉ p ⁻¹' F := by
          intro hvF'
          apply hz
          show p z ∈ F
          rw [← hpv]; exact hvF'
        have hzv : z = v := hinj hz hvF' hpv.symm
        rw [hzv]
        exact ⟨i, hi⟩
    · intro hz
      exact ⟨z, hz, rfl⟩
  -- The fibre pieces are open, pairwise disjoint, and contractible.
  have hUopen : ∀ f : ↥F, IsOpen (p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) := by
    intro f
    have h1 : IsOpen (p ⁻¹' (p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1)) := by
      rw [hsatf f]
      exact isOpen_iUnion fun i => hVopen i.1
    have h3 : @IsOpen X (TopologicalSpace.coinduced p (inferInstance : TopologicalSpace P))
        (p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) :=
      isOpen_coinduced.2 h1
    rwa [← hpquot.isCoinducing.eq_coinduced] at h3
  have hUsubA : ∀ f : ↥F, (p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) ⊆ A f.1 := by
    intro f
    rw [Set.image_subset_iff]
    apply Set.iUnion_subset
    intro i
    have hsub : V i.1 ⊆ p ⁻¹' (A (p i.1)) := hVsubA i.1
    rwa [i.2] at hsub
  have hUcontr : ∀ f : ↥F, ContractibleSpace
      ↥(p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) := by
    intro f
    haveI : Nonempty {i : ↥(p ⁻¹' F) // p i.1 = f.1} := by
      obtain ⟨y, hy⟩ := hsurj f.1
      exact ⟨⟨⟨y, show y ∈ p ⁻¹' F from by rw [Set.mem_preimage, hy]; exact f.2⟩, hy⟩⟩
    exact contractibleSpace_subtype_image_iUnion_of_homotopyRel hp hpclosed
      (fun i => V i.1) (fun i => i.1.1) f.1
      (fun i => hyV i.1) (fun i => hVopen i.1)
      (fun i j hij => hVdisj (fun h => hij (Subtype.ext h)))
      (fun i => i.2)
      (fun i => by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hzV, ⟨j, rfl⟩⟩
          have hmem : j.1.1 ∈ V i.1 ∩ (p ⁻¹' F) := ⟨hzV, j.1.2⟩
          rw [hVcap i.1] at hmem
          exact Set.mem_singleton_iff.1 hmem
        · rintro rfl
          exact ⟨hyV i.1, ⟨i, rfl⟩⟩)
      (hsatf f)
      (by
        intro a ha b hb hab
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hb
        by_cases haF' : a ∈ p ⁻¹' F
        · have haeq : a = i.1.1 := by
            have hmem : a ∈ V i.1 ∩ (p ⁻¹' F) := ⟨hi, haF'⟩
            rw [hVcap i.1] at hmem
            exact Set.mem_singleton_iff.1 hmem
          have hbF' : b ∈ p ⁻¹' F := by
            show p b ∈ F
            rw [← hab]
            exact haF'
          have hbeq : b = j.1.1 := by
            have hmem : b ∈ V j.1 ∩ (p ⁻¹' F) := ⟨hj, hbF'⟩
            rw [hVcap j.1] at hmem
            exact Set.mem_singleton_iff.1 hmem
          exact Or.inr ⟨⟨i, haeq.symm⟩, ⟨j, hbeq.symm⟩⟩
        · have hbF' : b ∉ p ⁻¹' F := by
            intro hbF'
            apply haF'
            show p a ∈ F
            rw [hab]
            exact hbF'
          exact Or.inl (hinj haF' hbF' hab))
      (fun i => hVhom i.1)
  -- Vanishing of `H₁` of `S` and of `H₂` of `N`.
  have hzS : Limits.IsZero ((TopCat.toSSet.obj (TopCat.of ↥(⋃ i, V i))).homology
      (AddCommGrpCat.of ℤ) 1) := by
    set Vo : ↥(p ⁻¹' F) → TopologicalSpace.Opens P :=
      fun i => ⟨V i, hVopen i⟩ with hVodef
    have hset : (⋃ i, V i) = ↑(⨆ i, Vo i) :=
      (TopologicalSpace.Opens.coe_iSup Vo).symm
    rw [hset]
    have hcol := TauCeti.isColimitCofanSingularHomologyOpens (C := AddCommGrpCat) Vo
      (AddCommGrpCat.of ℤ) 1
      (fun i j hij => disjoint_iff_inf_le.2 (Set.disjoint_iff.1 (hVdisj hij)))
    apply (Limits.IsZero.iff_id_eq_zero _).2
    apply hcol.hom_ext
    intro i
    haveI : ContractibleSpace ↥(Vo i.as) :=
      (contractible_iff_id_nullhomotopic _).2
        ⟨⟨i.as.1, hyV i.as⟩, ⟨(hVhom i.as).some.toHomotopy⟩⟩
    have hz : Limits.IsZero ((TopCat.toSSet.obj (TopCat.of ↥(Vo i.as))).homology
        (AddCommGrpCat.of ℤ) 1) :=
      TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (AddCommGrpCat.of ℤ)
        (TopCat.of ↥(Vo i.as)) one_ne_zero
    simp only [CategoryTheory.Category.comp_id, CategoryTheory.Limits.comp_zero]
    exact hz.eq_zero_of_src _
  have hzN : Limits.IsZero ((TopCat.toSSet.obj (TopCat.of
      ↥(⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1))).homology
      (AddCommGrpCat.of ℤ) 2) := by
    set Uo : ↥F → TopologicalSpace.Opens X :=
      fun f => ⟨p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1, hUopen f⟩ with hUodef
    have hset : (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) =
        ↑(⨆ f, Uo f) :=
      (TopologicalSpace.Opens.coe_iSup Uo).symm
    rw [hset]
    have hcol := TauCeti.isColimitCofanSingularHomologyOpens (C := AddCommGrpCat) Uo
      (AddCommGrpCat.of ℤ) 2
      (fun f g hfg => disjoint_iff_inf_le.2 (Set.disjoint_iff.1
        (Disjoint.mono (hUsubA f) (hUsubA g)
          (hAdisj f.2 g.2 (fun h => hfg (Subtype.ext h))))))
    apply (Limits.IsZero.iff_id_eq_zero _).2
    apply hcol.hom_ext
    intro f
    haveI : ContractibleSpace ↥(Uo f.as) := hUcontr f.as
    have hz : Limits.IsZero ((TopCat.toSSet.obj (TopCat.of ↥(Uo f.as))).homology
        (AddCommGrpCat.of ℤ) 2) :=
      TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (AddCommGrpCat.of ℤ)
        (TopCat.of ↥(Uo f.as)) (by norm_num)
    simp only [CategoryTheory.Category.comp_id, CategoryTheory.Limits.comp_zero]
    exact hz.eq_zero_of_src _
  -- The neighbourhoods `S` and `N` agree under `p`, and `F ⊆ N`.
  have hNeqS : (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) =
      p '' ⋃ i, V i := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨f, v, hv, rfl⟩
      obtain ⟨i, hi⟩ := hv
      exact ⟨v, ⟨i.1, hi⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, hi⟩ := hv
      exact ⟨⟨p i.1, i.2⟩, v, ⟨⟨i, rfl⟩, hi⟩, rfl⟩
  -- The map of pairs `(P, S) → (X, N)` induced by `p`.
  let pPair : TopPair.ofSubset (X := TopCat.of P) (⋃ i, V i) ⟶
      TopPair.ofSubset (X := TopCat.of X)
        (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) :=
    TopPair.ofHom (TopCat.ofHom ⟨p, hp⟩)
      (TopCat.ofHom ⟨fun v => ⟨p v.1, by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 v.2
        exact Set.mem_iUnion.2 ⟨⟨p i.1, i.2⟩, ⟨v.1, Set.mem_iUnion.2 ⟨⟨i, rfl⟩, hi⟩,
          rfl⟩⟩⟩,
        (hp.comp continuous_subtypeVal).subtype_mk (fun v => by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 v.2
          exact Set.mem_iUnion.2 ⟨⟨p i.1, i.2⟩, ⟨v.1, Set.mem_iUnion.2 ⟨⟨i, rfl⟩, hi⟩,
            rfl⟩⟩)⟩)
      (by ext v <;> rfl)
  -- The homeomorphism `P ∖ F' ≃ X ∖ F` induced by `p`.
  let hTop : ↥(p ⁻¹' F)ᶜ ≃ₜ ↥Fᶜ :=
    { toFun := fun v => ⟨p v.1, fun hv => v.2 hv⟩
      invFun := fun x => ⟨Classical.choose (hsurj x.1), by
        have hspec := Classical.choose_spec (hsurj x.1)
        intro hmem
        exact x.2 (show x.1 ∈ F from hspec ▸ (show p (Classical.choose (hsurj x.1)) ∈ F
          from hmem))⟩
      left_inv := fun v => by
        apply Subtype.ext
        have hspec := Classical.choose_spec (hsurj (p v.1))
        have hnot : Classical.choose (hsurj (p v.1)) ∉ p ⁻¹' F :=
          fun h => v.2 (show p v.1 ∈ F from hspec ▸ (show p (Classical.choose
            (hsurj (p v.1))) ∈ F from h))
        exact hinj hnot v.2 hspec
      right_inv := fun x => Subtype.ext (Classical.choose_spec (hsurj x.1))
      continuous_toFun := (hp.comp continuous_subtypeVal).subtype_mk (fun v => v.2)
      continuous_invFun := by
        rw [continuous_def]
        intro W hW
        have hF'copen : IsOpen (p ⁻¹' F)ᶜ := hF'fin.isClosed.isOpen_compl
        have hWcoe : IsOpen (Subtype.val '' W) :=
          hF'copen.isOpenEmbedding_subtypeVal.isOpenMap W hW
        have hpre : p ⁻¹' (p '' (Subtype.val '' W)) = Subtype.val '' W := by
          ext z
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · rintro ⟨w, hwW, hpw⟩
            obtain ⟨w', hw'W, rfl⟩ := hwW
            have hznot : z ∉ p ⁻¹' F := by
              intro hzF'
              exact w'.2 (show p w'.1 ∈ F from hpw ▸ (show p z ∈ F from hzF'))
            have hzw : z = w'.1 := hinj hznot w'.2 hpw.symm
            rw [hzw]
            exact ⟨w', hw'W, rfl⟩
          · rintro ⟨w', hw'W, rfl⟩
            exact ⟨w'.1, ⟨w', hw'W, rfl⟩, rfl⟩
        have hopenImg : IsOpen (p '' (Subtype.val '' W)) := by
          have h3 : @IsOpen X (TopologicalSpace.coinduced p (inferInstance : TopologicalSpace P))
              (p '' (Subtype.val '' W)) :=
            isOpen_coinduced.2 (hpre.symm ▸ hWcoe)
          rwa [← hpquot.isCoinducing.eq_coinduced] at h3
        have heq : (fun x : ↥Fᶜ => (⟨Classical.choose (hsurj x.1), by
              have hspec := Classical.choose_spec (hsurj x.1)
              intro hmem
              exact x.2 (show x.1 ∈ F from hspec ▸
                (show p (Classical.choose (hsurj x.1)) ∈ F from hmem))⟩ :
              ↥(p ⁻¹' F)ᶜ)) ⁻¹' W =
            Subtype.val ⁻¹' (p '' (Subtype.val '' W)) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · intro hx
            exact ⟨Classical.choose (hsurj x.1),
              ⟨⟨Classical.choose (hsurj x.1), by
                have hspec := Classical.choose_spec (hsurj x.1)
                intro hmem
                exact x.2 (show x.1 ∈ F from hspec ▸
                  (show p (Classical.choose (hsurj x.1)) ∈ F from hmem))⟩, hx, rfl⟩,
              Classical.choose_spec (hsurj x.1)⟩
          · rintro ⟨w, hwW, hpw⟩
            obtain ⟨w', hw'W, rfl⟩ := hwW
            have hspec := Classical.choose_spec (hsurj x.1)
            have hnot : Classical.choose (hsurj x.1) ∉ p ⁻¹' F :=
              fun h => x.2 (show x.1 ∈ F from hspec ▸
                (show p (Classical.choose (hsurj x.1)) ∈ F from h))
            have heq2 : Classical.choose (hsurj x.1) = w'.1 :=
              hinj hnot w'.2 (by rw [hspec, hpw])
            have hmk : (⟨Classical.choose (hsurj x.1), by
                have hspec2 := Classical.choose_spec (hsurj x.1)
                intro hmem
                exact x.2 (show x.1 ∈ F from hspec2 ▸
                  (show p (Classical.choose (hsurj x.1)) ∈ F from hmem))⟩ :
                ↥(p ⁻¹' F)ᶜ) = w' :=
              Subtype.ext heq2
            exact hmk.symm ▸ hw'W
        exact heq.symm ▸ hopenImg.preimage continuous_subtypeVal }
  -- The induced map of pairs between the complements.
  set hPair : TopPair.ofSubset (X := TopCat.of ↥(p ⁻¹' F)ᶜ)
        (Subtype.val ⁻¹' (⋃ i, V i) : Set ↥(p ⁻¹' F)ᶜ) ⟶
      TopPair.ofSubset (X := TopCat.of ↥Fᶜ)
        (Subtype.val ⁻¹' (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) :
          Set ↥Fᶜ) :=
    @TopPair.ofHom
      (TopPair.ofSubset (X := TopCat.of ↥(p ⁻¹' F)ᶜ)
        (Subtype.val ⁻¹' (⋃ i, V i) : Set ↥(p ⁻¹' F)ᶜ))
      (TopPair.ofSubset (X := TopCat.of ↥Fᶜ)
        (Subtype.val ⁻¹' (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) :
          Set ↥Fᶜ))
      (TopCat.ofHom hTop.toContinuousMap)
      (TopCat.ofHom ⟨fun v : ↥(Subtype.val ⁻¹' (⋃ i, V i) : Set ↥(p ⁻¹' F)ᶜ) =>
        ⟨hTop v.1, by
          show p v.1.1 ∈ ⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1
          rw [hNeqS]
          exact ⟨v.1.1, v.2, rfl⟩⟩,
        (hTop.continuous.comp continuous_subtypeVal).subtype_mk
          (fun v : ↥(Subtype.val ⁻¹' (⋃ i, V i) : Set ↥(p ⁻¹' F)ᶜ) => by
            show p v.1.1 ∈ ⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1
            rw [hNeqS]
            exact ⟨v.1.1, v.2, rfl⟩)⟩)
      (by ext v <;> rfl) with hPair_def
  set hPairInv : TopPair.ofSubset (X := TopCat.of ↥Fᶜ)
        (Subtype.val ⁻¹' (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) :
          Set ↥Fᶜ) ⟶
      TopPair.ofSubset (X := TopCat.of ↥(p ⁻¹' F)ᶜ)
        (Subtype.val ⁻¹' (⋃ i, V i) : Set ↥(p ⁻¹' F)ᶜ) :=
    @TopPair.ofHom
      (TopPair.ofSubset (X := TopCat.of ↥Fᶜ)
        (Subtype.val ⁻¹' (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) :
          Set ↥Fᶜ))
      (TopPair.ofSubset (X := TopCat.of ↥(p ⁻¹' F)ᶜ)
        (Subtype.val ⁻¹' (⋃ i, V i) : Set ↥(p ⁻¹' F)ᶜ))
      (TopCat.ofHom hTop.symm.toContinuousMap)
      (TopCat.ofHom ⟨fun w : ↥(Subtype.val ⁻¹'
          (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) :
            Set ↥Fᶜ) => ⟨hTop.symm w.1, by
        have h2 : p (hTop.symm w.1).1 = w.1.1 :=
          congrArg Subtype.val (hTop.apply_symm_apply w.1)
        have h1 : p (hTop.symm w.1).1 ∈ p '' ⋃ i, V i := by
          rw [← hNeqS, h2]; exact w.2
        have h3 : (hTop.symm w.1).1 ∈ p ⁻¹' (p '' ⋃ i, V i) := h1
        rwa [hsatS] at h3⟩,
        (hTop.symm.continuous.comp continuous_subtypeVal).subtype_mk
          (fun w : ↥(Subtype.val ⁻¹'
            (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) :
              Set ↥Fᶜ) => by
          have h2 : p (hTop.symm w.1).1 = w.1.1 :=
            congrArg Subtype.val (hTop.apply_symm_apply w.1)
          have h1 : p (hTop.symm w.1).1 ∈ p '' ⋃ i, V i := by
            rw [← hNeqS, h2]; exact w.2
          have h3 : (hTop.symm w.1).1 ∈ p ⁻¹' (p '' ⋃ i, V i) := h1
          rwa [hsatS] at h3)⟩)
      (by ext w <;> rfl) with hPairInv_def
  have hPair_comp : hPair ≫ hPairInv = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext v
      exact Subtype.ext (hTop.symm_apply_apply (⟨v.1.1, v.1.2⟩ : ↥(p ⁻¹' F)ᶜ))
    · ext ⟨v, hv⟩
      show hTop.symm (hTop (⟨v, hv⟩ : ↥(p ⁻¹' F)ᶜ)) = (⟨v, hv⟩ : ↥(p ⁻¹' F)ᶜ)
      exact hTop.symm_apply_apply _
  have hPairInv_comp : hPairInv ≫ hPair = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext w
      exact Subtype.ext (hTop.apply_symm_apply (⟨w.1.1, w.1.2⟩ : ↥Fᶜ))
    · ext ⟨w, hw⟩
      show hTop (hTop.symm (⟨w, hw⟩ : ↥Fᶜ)) = (⟨w, hw⟩ : ↥Fᶜ)
      exact hTop.apply_symm_apply _
  have hhiso : CategoryTheory.IsIso
      (TopPair.singularHomologyMap hPair (AddCommGrpCat.of ℤ) 2) :=
    ⟨⟨TopPair.singularHomologyMap hPairInv (AddCommGrpCat.of ℤ) 2,
      by rw [← TopPair.singularHomologyMap_comp, hPair_comp,
        TopPair.singularHomologyMap_id],
      by rw [← TopPair.singularHomologyMap_comp, hPairInv_comp,
        TopPair.singularHomologyMap_id]⟩⟩
  have heP : CategoryTheory.IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of P) (p ⁻¹' F)ᶜ (⋃ i, V i))
      (AddCommGrpCat.of ℤ) 2) :=
    TopPair.isIso_singularHomologyMap_excisionMap_compl _ _ _ (by
      rw [hF'fin.isClosed.closure_eq, (isOpen_iUnion fun i => hVopen i).interior_eq]
      intro z hz
      exact Set.mem_iUnion.2 ⟨⟨z, hz⟩, hyV ⟨z, hz⟩⟩) 2
  have heX : CategoryTheory.IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of X) Fᶜ
        (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1))
      (AddCommGrpCat.of ℤ) 2) :=
    TopPair.isIso_singularHomologyMap_excisionMap_compl _ _ _ (by
      rw [hFfin.isClosed.closure_eq, (isOpen_iUnion fun f => hUopen f).interior_eq]
      intro z hz
      obtain ⟨y, hy⟩ := hsurj z
      rw [hNeqS]
      exact ⟨y, Set.mem_iUnion.2 ⟨⟨y, show y ∈ p ⁻¹' F from by
        rw [Set.mem_preimage, hy]; exact hz⟩, hyV _⟩, hy⟩) 2
  have hsq : TopPair.excisionMap (X := TopCat.of P) (p ⁻¹' F)ᶜ (⋃ i, V i) ≫ pPair =
      hPair ≫ TopPair.excisionMap (X := TopCat.of X) Fᶜ
        (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1) := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext v
      rfl
    · ext v
      rfl
  have hpRelIso : CategoryTheory.IsIso
      (TopPair.singularHomologyMap pPair (AddCommGrpCat.of ℤ) 2) := by
    haveI := heP
    haveI := hhiso
    haveI := heX
    have hiso_comp : CategoryTheory.IsIso
        (TopPair.singularHomologyMap
            (TopPair.excisionMap (X := TopCat.of P) (p ⁻¹' F)ᶜ (⋃ i, V i))
            (AddCommGrpCat.of ℤ) 2 ≫
          TopPair.singularHomologyMap pPair (AddCommGrpCat.of ℤ) 2) := by
      rw [← TopPair.singularHomologyMap_comp, hsq, TopPair.singularHomologyMap_comp]
      infer_instance
    haveI := hiso_comp
    exact CategoryTheory.IsIso.of_isIso_comp_left
      (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := TopCat.of P) (p ⁻¹' F)ᶜ (⋃ i, V i))
        (AddCommGrpCat.of ℤ) 2) _
  have hπPepi : CategoryTheory.Epi
      ((TopPair.ofSubset (X := TopCat.of P) (⋃ i, V i)).singularHomologyπ
        (AddCommGrpCat.of ℤ) 2) :=
    (TopPair.singularHomology_exact_relative _ _ 2 1 rfl).epi_f (hzS.eq_of_tgt _ _)
  have hπXmono : CategoryTheory.Mono
      ((TopPair.ofSubset (X := TopCat.of X)
        (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1)).singularHomologyπ
        (AddCommGrpCat.of ℤ) 2) :=
    (TopPair.singularHomology_exact_space _ _ 2).mono_g (hzN.eq_of_src _ _)
  intro a
  rw [HodgeAtoms.IntegralKronecker.integralHomologyMap_def]
  obtain ⟨ξ, hξ⟩ := (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mp
    hpRelIso |>.2 ((ConcreteCategory.hom
      ((TopPair.ofSubset (X := TopCat.of X)
        (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1)).singularHomologyπ
        (AddCommGrpCat.of ℤ) 2)) a)
  obtain ⟨b, hb⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hπPepi ξ
  refine ⟨b, ?_⟩
  apply (AddCommGrpCat.mono_iff_injective _).mp hπXmono
  have hnat : (ConcreteCategory.hom
        ((TopPair.ofSubset (X := TopCat.of X)
          (⋃ f : ↥F, p '' ⋃ i : {i : ↥(p ⁻¹' F) // p i.1 = f.1}, V i.1)).singularHomologyπ
          (AddCommGrpCat.of ℤ) 2))
        ((ConcreteCategory.hom (SSet.homologyMap
          (TopCat.toSSet.map (TopCat.ofHom ⟨p, hp⟩)) (AddCommGrpCat.of ℤ) 2)) b) =
      (ConcreteCategory.hom (TopPair.singularHomologyMap pPair (AddCommGrpCat.of ℤ) 2))
        ((ConcreteCategory.hom
          ((TopPair.ofSubset (X := TopCat.of P) (⋃ i, V i)).singularHomologyπ
            (AddCommGrpCat.of ℤ) 2)) b) := by
    have h := TopPair.singularHomologyπ_naturality pPair (AddCommGrpCat.of ℤ) 2
    have h2 := DFunLike.congr_fun (congrArg ConcreteCategory.hom h) b
    exact h2
  rw [show (ConcreteCategory.hom (SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom ⟨p, hp⟩)) (AddCommGrpCat.of ℤ) 2)) b =
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
        (AddCommGrpCat.of ℤ)).map (TopCat.ofHom ⟨p, hp⟩)).hom b from rfl] at hnat
  rw [hnat, hb, hξ]

end HodgeAtoms
