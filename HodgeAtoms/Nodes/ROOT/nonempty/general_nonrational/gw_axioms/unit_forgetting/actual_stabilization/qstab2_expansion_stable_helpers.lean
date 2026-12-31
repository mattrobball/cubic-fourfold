module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.genus_zero_iff
public import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.iff_log_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness.contracted_component_fibre_special_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.Support
import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.PushoutCompletion
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.Topology.Sober
public import Mathlib.Data.Set.Card

public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A finite set containing three pairwise distinct points has cardinality at least 3. -/
lemma three_le_ncard_of_triple {α : Type*} (s : Set α) (hs : s.Finite) {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ s.ncard := by
  have hsub : ({a, b, c} : Set α) ⊆ s := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hle := Set.ncard_le_ncard hsub hs
  have hpair : ({a, b} : Set α).ncard = 2 := Set.ncard_pair hab
  have hnot : c ∉ ({a, b} : Set α) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hac.symm, hbc.symm⟩
  have htriple : ({a, b, c} : Set α).ncard = 3 := by
    rw [show ({a, b, c} : Set α) = insert c {a, b} by ext x; simp [or_comm, or_left_comm],
      Set.ncard_insert_of_notMem hnot, hpair]
  rw [htriple] at hle
  exact hle

/-- Two irreducible components through a point whose local ring is an integral domain agree. -/
lemma eq_of_mem_irreducibleComponents_of_isDomain_stalk {X : Scheme.{u}} (x : X)
    [IsDomain (X.presheaf.stalk x)] {Z₁ Z₂ : Set X} (h₁ : Z₁ ∈ irreducibleComponents X)
    (h₂ : Z₂ ∈ irreducibleComponents X) (hx₁ : x ∈ Z₁) (hx₂ : x ∈ Z₂) : Z₁ = Z₂ := by
  let η₀ : X := X.fromSpecStalk x (⊥ : PrimeSpectrum (X.presheaf.stalk x))
  have key : ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z = closure {η₀} := by
    intro Z hZ hxZ
    have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    have hη := hZ.1.isGenericPoint_genericPoint hZc
    have hsp : hZ.1.genericPoint ⤳ x := hη.specializes hxZ
    have hmem : hZ.1.genericPoint ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hsp
    obtain ⟨p, hp⟩ := hmem
    have h0 : η₀ ⤳ hZ.1.genericPoint := by
      rw [← hp]
      exact ((PrimeSpectrum.le_iff_specializes _ _).1 bot_le).map (X.fromSpecStalk x).continuous
    have hsub : Z ⊆ closure {η₀} := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.2 h0.mem_closure) isClosed_closure
    exact Set.Subset.antisymm hsub (hZ.2 isIrreducible_singleton.closure hsub)
  exact (key Z₁ h₁ hx₁).trans (key Z₂ h₂ hx₂).symm

/-- Two irreducible components of a scheme through a smooth point of a morphism over a field
agree. -/
lemma eq_of_mem_smoothLocus_irreducibleComponents {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFinitePresentation f] {Z₁ Z₂ : Set X} {x : X}
    (hx : x ∈ f.smoothLocus) (h₁ : Z₁ ∈ irreducibleComponents X) (h₂ : Z₂ ∈ irreducibleComponents X)
    (hx₁ : x ∈ Z₁) (hx₂ : x ∈ Z₂) : Z₁ = Z₂ := by
  let V := f.smoothLocus
  let y : V := ⟨x, hx⟩
  have : IsDomain (V.toScheme.presheaf.stalk y) :=
    isDomain_stalk_of_smooth (V.ι ≫ f) y
  have hVE : V.ι ⁻¹' Z₁ ∈ irreducibleComponents V.toScheme :=
    preimage_mem_irreducibleComponents h₁ V.ι.isOpenEmbedding ⟨x, hx₁, y, rfl⟩
  have hVZ : V.ι ⁻¹' Z₂ ∈ irreducibleComponents V.toScheme :=
    preimage_mem_irreducibleComponents h₂ V.ι.isOpenEmbedding ⟨x, hx₂, y, rfl⟩
  have heqV : V.ι ⁻¹' Z₁ = V.ι ⁻¹' Z₂ :=
    eq_of_mem_irreducibleComponents_of_isDomain_stalk y hVE hVZ hx₁ hx₂
  have hcap : Z₁ ∩ (V : Set X) = Z₂ ∩ (V : Set X) := by
    ext z
    constructor
    · rintro ⟨hzE, hzV⟩
      have hz : (⟨z, hzV⟩ : V) ∈ V.ι ⁻¹' Z₁ := hzE
      rw [heqV] at hz
      exact ⟨hz, hzV⟩
    · rintro ⟨hzZ, hzV⟩
      have hz : (⟨z, hzV⟩ : V) ∈ V.ι ⁻¹' Z₂ := hzZ
      rw [← heqV] at hz
      exact ⟨hz, hzV⟩
  have hcl : ∀ {W : Set X} (hW : W ∈ irreducibleComponents X) (hxW : x ∈ W),
      closure (W ∩ (V : Set X)) = W := by
    intro W hW hxW
    apply Set.Subset.antisymm
    · exact closure_minimal Set.inter_subset_left (isClosed_of_mem_irreducibleComponents W hW)
    · intro z hzW
      rw [mem_closure_iff]
      intro U hUopen hzU
      have h1 : (W ∩ U).Nonempty := ⟨z, hzW, hzU⟩
      have h2 : (W ∩ (V : Set X)).Nonempty := ⟨x, hxW, hx⟩
      obtain ⟨w, hwW, hwU, hwV⟩ := hW.1.isPreirreducible U (V : Set X) hUopen V.isOpen h1 h2
      exact ⟨w, hwU, hwW, hwV⟩
  rw [← hcl h₁ hx₁, ← hcl h₂ hx₂, hcap]

/-- The special-point count of a component is the number of its special points (points of the
component outside the smooth locus or lying on a marking). -/
lemma specialPointCount_eq_ncard_of_component {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    {C : PointedPrestableFamily (Spec (.of K)) n} [PrestableFamily C.toBase]
    [AlgebraicGeometry.IsNoetherian C.total]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C.total.ringCatSheaf) 1))
    {E : Set C.total} (hE : E ∈ irreducibleComponents C.total) :
    specialPointCount C hE.1.genericPoint =
      {y : C.total | y ∈ E ∧ (y ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, y ∈ Set.range (C.marking i))}.ncard := by
  obtain ⟨hinj, hrange⟩ := component_fromNormalization_injective_range K C.toBase hX hE
  unfold specialPointCount
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, hx⟩
    have hmem : (Scheme.Hom.fromNormalization
        (C.total.fromSpecResidueField hE.1.genericPoint)) x ∈
        Set.range (Scheme.Hom.fromNormalization
          (C.total.fromSpecResidueField hE.1.genericPoint)) := Set.mem_range_self x
    rwa [hrange] at hmem
  · rintro ⟨hyE, hy⟩
    rw [← hrange] at hyE
    obtain ⟨x, rfl⟩ := hyE
    exact ⟨x, hy, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A pulled-back family: the pulled-back markings satisfy the same composition relations with the
base-changed contraction. -/
lemma pullbackMarking_comp_pullbackMap {S : Scheme.{u}} {m : ℕ} {n : ℕ}
    (F' : PointedPrestableFamily S m) (G' : PointedPrestableFamily S n)
    {T : Scheme.{u}} (t : T ⟶ S)
    {r : F'.total ⟶ G'.total} (hbase : r ≫ G'.toBase = F'.toBase)
    {δ : S ⟶ G'.total} (hδ : δ ≫ G'.toBase = 𝟙 S)
    {forgotten : Fin m} {remaining : Fin n → Fin m}
    (h0 : F'.marking forgotten ≫ r = δ)
    (hrem : ∀ i : Fin n, F'.marking (remaining i) ≫ r = G'.marking i) :
    (F'.pullback t).marking forgotten ≫
        pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, hbase]) (by simp) =
      pullback.lift (t ≫ δ) (𝟙 _)
        (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ∧
    ∀ i : Fin n, (F'.pullback t).marking (remaining i) ≫
        pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, hbase]) (by simp) =
      (G'.pullback t).marking i := by
  constructor
  · apply pullback.hom_ext
    · calc ((F'.pullback t).marking forgotten ≫
            pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
              (by rw [Category.comp_id, hbase]) (by simp)) ≫
            pullback.fst G'.toBase t
          = (t ≫ F'.marking forgotten) ≫ r := by
            rw [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_fst, ← Category.assoc,
              PointedPrestableFamily.pullback_marking_fst]
        _ = t ≫ δ := congrArg (t ≫ ·) h0
        _ = pullback.lift (t ≫ δ) (𝟙 _)
              (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ≫
            pullback.fst G'.toBase t := (pullback.lift_fst _ _ _).symm
    · calc ((F'.pullback t).marking forgotten ≫
            pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
              (by rw [Category.comp_id, hbase]) (by simp)) ≫
            pullback.snd G'.toBase t
          = 𝟙 T := by
            rw [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_snd, ← Category.assoc,
              PointedPrestableFamily.pullback_marking_snd, Category.id_comp]
        _ = pullback.lift (t ≫ δ) (𝟙 _)
              (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ≫
            pullback.snd G'.toBase t := (pullback.lift_snd _ _ _).symm
  · intro i
    apply pullback.hom_ext
    · calc ((F'.pullback t).marking (remaining i) ≫
            pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
              (by rw [Category.comp_id, hbase]) (by simp)) ≫
            pullback.fst G'.toBase t
          = (t ≫ F'.marking (remaining i)) ≫ r := by
            rw [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_fst, ← Category.assoc,
              PointedPrestableFamily.pullback_marking_fst]
        _ = t ≫ G'.marking i := congrArg (t ≫ ·) (hrem i)
        _ = (G'.pullback t).marking i ≫ pullback.fst G'.toBase t :=
            (PointedPrestableFamily.pullback_marking_fst G' t i).symm
    · calc ((F'.pullback t).marking (remaining i) ≫
            pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
              (by rw [Category.comp_id, hbase]) (by simp)) ≫
            pullback.snd G'.toBase t
          = 𝟙 T := by
            rw [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_snd, ← Category.assoc,
              PointedPrestableFamily.pullback_marking_snd, Category.id_comp]
        _ = (G'.pullback t).marking i ≫ pullback.snd G'.toBase t :=
            (PointedPrestableFamily.pullback_marking_snd G' t i).symm

/-- The set of special points of a curve on a component is finite. -/
lemma finite_specialSet_of_component {K : Type u} [Field K] {n : ℕ}
    {C : PointedPrestableFamily (Spec (.of K)) n} [PrestableFamily C.toBase]
    {E : Set C.total} (_hE : E ∈ irreducibleComponents C.total) :
    {y : C.total | y ∈ E ∧ (y ∉ C.toBase.smoothLocus ∨
      ∃ i : Fin n, y ∈ Set.range (C.marking i))}.Finite := by
  let : C.total.Over (Spec (.of K)) := ⟨C.toBase⟩
  have : IsProper (C.total ↘ Spec (.of K)) := inferInstanceAs (IsProper C.toBase)
  have hnodal : AtWorstNodalOfRelativeDimensionOne (C.total ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := C.toBase)
  have hcompl := C.total.finite_compl_smoothLocus hnodal
  have hmark : (⋃ i, Set.range (C.marking i)).Finite :=
    Set.finite_iUnion fun i => Set.finite_range _
  have hfin : (((C.total ↘ Spec (.of K)).smoothLocus : Set C.total)ᶜ ∪
      ⋃ i, Set.range (C.marking i)).Finite := hcompl.union hmark
  refine hfin.subset fun y hy => ?_
  rcases hy with ⟨hyE, h | ⟨i, hi⟩⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion_of_mem i hi)

/-- An isomorphism of total spaces of pointed prestable families over a field carries special
points of components back injectively: the special-point cardinality of a component of the target
curve is at most that of its preimage in the source curve. -/
lemma ncard_specialSet_le_of_isIso {K : Type u} [Field K] {m n : ℕ}
    {C' : PointedPrestableFamily (Spec (.of K)) n} {C : PointedPrestableFamily (Spec (.of K)) m}
    [PrestableFamily C'.toBase] [PrestableFamily C.toBase]
    (r : C'.total ⟶ C.total) [IsIso r] (hbase : r ≫ C.toBase = C'.toBase)
    {rem : Fin m → Fin n}
    (hrem : ∀ i, C'.marking (rem i) ≫ r = C.marking i)
    {E : Set C'.total} {E' : Set C.total}
    (hEpull : ∀ x : C.total, x ∈ E' → (CategoryTheory.inv r) x ∈ E)
    (hfin : {y : C'.total | y ∈ E ∧ (y ∉ C'.toBase.smoothLocus ∨
      ∃ i : Fin n, y ∈ Set.range (C'.marking i))}.Finite) :
    {y : C.total | y ∈ E' ∧ (y ∉ C.toBase.smoothLocus ∨
      ∃ i : Fin m, y ∈ Set.range (C.marking i))}.ncard ≤
    {y : C'.total | y ∈ E ∧ (y ∉ C'.toBase.smoothLocus ∨
      ∃ i : Fin n, y ∈ Set.range (C'.marking i))}.ncard := by
  have hr : ∀ x : C.total, r ((CategoryTheory.inv r) x) = x := by
    intro x
    rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.inv_hom_id]
    rfl
  have hinj : Function.Injective (CategoryTheory.inv r) := by
    intro a b hab
    have h := congrArg (⇑r) hab
    simpa [hr] using h
  have hsmooth : C'.toBase.smoothLocus = r ⁻¹ᵁ C.toBase.smoothLocus := by
    have h := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso
      (CategoryTheory.asIso r) (Iso.refl (Spec (.of K))) C'.toBase C.toBase
      (by simpa using hbase)
    simpa using h
  have hsub : (CategoryTheory.inv r) '' {y : C.total | y ∈ E' ∧ (y ∉ C.toBase.smoothLocus ∨
      ∃ i : Fin m, y ∈ Set.range (C.marking i))} ⊆
      {y : C'.total | y ∈ E ∧ (y ∉ C'.toBase.smoothLocus ∨
        ∃ i : Fin n, y ∈ Set.range (C'.marking i))} := by
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨hxE', hxspec⟩ := hx
    refine ⟨hEpull x hxE', ?_⟩
    rcases hxspec with hx | ⟨i, t, ht⟩
    · left
      intro hsm
      have hmem : (CategoryTheory.inv r) x ∈ r ⁻¹ᵁ C.toBase.smoothLocus := by
        rw [← hsmooth]
        exact hsm
      change r ((CategoryTheory.inv r) x) ∈ C.toBase.smoothLocus at hmem
      rw [hr x] at hmem
      exact hx hmem
    · right
      refine ⟨rem i, t, ?_⟩
      have hid : ∀ y : C'.total, (CategoryTheory.inv r) (r y) = y := by
        intro y
        rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.hom_inv_id]
        rfl
      have h1 : r ((CategoryTheory.inv r) x) = r (C'.marking (rem i) t) := by
        rw [hr x, ← ht, ← Scheme.Hom.comp_apply, hrem i]
      rw [← hid (C'.marking (rem i) t), ← h1]
      exact hid ((CategoryTheory.inv r) x)
  have h1 := Set.ncard_le_ncard hsub hfin
  have h2 : ((CategoryTheory.inv r) '' {y : C.total | y ∈ E' ∧ (y ∉ C.toBase.smoothLocus ∨
      ∃ i : Fin m, y ∈ Set.range (C.marking i))}).ncard =
      {y : C.total | y ∈ E' ∧ (y ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin m, y ∈ Set.range (C.marking i))}.ncard :=
    Set.ncard_image_of_injective _ hinj
  rw [h2] at h1
  exact h1

/-- The underlying ring equivalence of an isomorphism in `CommRingCat`. -/
private noncomputable def commRingCatEquiv {A B : CommRingCat.{u}} (e : A ≅ B) : A ≃+* B where
  toFun := e.hom.hom'
  invFun := e.inv.hom'
  left_inv := fun a => CommRingCat.inv_hom_apply e a
  right_inv := fun b => CommRingCat.hom_inv_apply e b
  map_add' := e.hom.hom'.map_add'
  map_mul' := e.hom.hom'.map_mul'


set_option backward.isDefEq.respectTransparency false in
/-- Stability of a genus-zero prestable map is implied by the stability of its contraction
along a contraction satisfying the extra-mark geometric fibre description. -/
theorem isStableMap_of_extraMarkFiberDescription {S fY : Scheme.{u}} {sY : fY ⟶ S} {n : ℕ}
    (hn : 1 ≤ n) (F : PrestableMap sY n) (G : PrestableMap sY (n - 1))
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hGstab : G.IsStableMap)
    (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hExtra : extraMarkFiberDescription hn F G (Iso.refl fY) r hbase δ hδ) :
    F.IsStableMap := by
  rw [isStableMap_iff_of_genusZero F hF]
  intro K _ _ s E hE
  obtain ⟨-, hmapE, hmark0E, hmarksE, hgeoAll⟩ :=
    (extraMarkFiberDescription_iff hn F G (Iso.refl _) r hbase δ hδ).mp hExtra
  have hmapE' : r ≫ G.map = F.map := by simpa using hmapE
  let C' := (F.pullback s).curve
  let C := (G.pullback s).curve
  let rt : C'.total ⟶ C.total :=
    pullback.map F.curve.toBase s G.curve.toBase s r (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, hbase]) (by simp)
  let δt : Spec (.of K) ⟶ C.total :=
    pullback.lift (s ≫ δ) (𝟙 _) (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
  let k := IsLocalRing.closedPoint K
  let p := δt k
  let forgotten : Fin n := Fin.cast (by omega) (0 : Fin (n - 1 + 1))
  let remaining : Fin (n - 1) → Fin n := fun i => Fin.cast (by omega) i.succ
  have hgeo := hgeoAll K s
  obtain ⟨hrt0, hrtsucc⟩ := pullbackMarking_comp_pullbackMap F.curve G.curve s hbase hδ hmark0E hmarksE
  have hrtbase : rt ≫ C.toBase = C'.toBase := by
    show rt ≫ (G.curve.pullback s).toBase = (F.curve.pullback s).toBase
    rw [PointedPrestableFamily.pullback_toBase, PointedPrestableFamily.pullback_toBase]
    exact Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _
  have hrtmap : rt ≫ (G.pullback s).map = (F.pullback s).map := by
    have hmapsnd : ∀ {V T : Scheme.{u}} {qq : V ⟶ S} {m : ℕ} (P : PrestableMap qq m)
        (t : T ⟶ S), (P.pullback t).map ≫ pullback.snd qq t =
        pullback.snd P.curve.toBase t :=
      fun P t => pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, PrestableMap.pullback_map_fst, ← Category.assoc,
        Stacks.CategoryTheory.Limits.pullback.map_fst, Category.assoc, hmapE',
        PrestableMap.pullback_map_fst]
    · rw [Category.assoc, hmapsnd, Stacks.CategoryTheory.Limits.pullback.map_snd, hmapsnd,
        Category.comp_id]
  have hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C'.total.ringCatSheaf) 1) :=
    hF K s
  haveI : AlgebraicGeometry.IsNoetherian C'.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K C'.toBase
  have hgoal : 3 ≤ {y : C'.total | y ∈ E ∧ (y ∉ C'.toBase.smoothLocus ∨
      ∃ i : Fin n, y ∈ Set.range (C'.marking i))}.ncard := by
    by_cases hcase : p ∈ C.toBase.smoothLocus ∧ ¬ ∃ i : Fin (n - 1), C.marking i k = p
    · haveI : IsIso rt := hgeo.isIso_of_smooth_unmarked hcase
      let E' : Set C.total := rt '' E
      have hEimp := hE.mem_irreducibleComponents
      have hE'imp : E' ∈ irreducibleComponents C.total := by
        have h := Stacks.Homeomorph.image_mem_irreducibleComponents
          (Scheme.homeoOfIso (CategoryTheory.asIso rt)) hEimp
        simpa [Scheme.homeoOfIso_apply, E'] using h
      have hE'contr : (G.pullback s).IsContractedComponent E' := by
        refine (PrestableMap.isContractedComponent_iff (G.pullback s)).2 ⟨hE'imp, ?_⟩
        have heq : (G.pullback s).map '' E' = (F.pullback s).map '' E := by
          have hfun : ⇑(G.pullback s).map ∘ ⇑rt = ⇑(F.pullback s).map := by
            funext y
            simp only [Function.comp_apply]
            rw [← Scheme.Hom.comp_apply, hrtmap]
          show (G.pullback s).map '' (rt '' E) = (F.pullback s).map '' E
          rw [← Set.image_comp, hfun]
        rw [heq]
        exact hE.subsingleton_image
      have hGlower : 3 ≤ {y : C.total | y ∈ E' ∧ (y ∉ C.toBase.smoothLocus ∨
          ∃ i : Fin (n - 1), y ∈ Set.range (C.marking i))}.ncard :=
        contractedComponent_fibre_specialPoint_ncard_ge_three G hG hGstab K s hE'contr
      have hfin' : {y : C'.total | y ∈ E ∧ (y ∉ C'.toBase.smoothLocus ∨
          ∃ i : Fin n, y ∈ Set.range (C'.marking i))}.Finite :=
        finite_specialSet_of_component hEimp
      have hle := ncard_specialSet_le_of_isIso rt hrtbase
        (rem := fun i => Fin.cast (by omega) i.succ) hrtsucc
        (E := E) (E' := E')
        (by
          intro x hx
          obtain ⟨e, heE, rfl⟩ := hx
          have hid : ∀ y : C'.total, (CategoryTheory.inv rt) (rt y) = y := by
            intro y
            rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.hom_inv_id]
            rfl
          rw [hid e]
          exact heE)
        hfin'
      exact le_trans hGlower hle
    · -- exceptional case
      have hcase' : p ∉ C.toBase.smoothLocus ∨ (∃ i : Fin (n - 1), C.marking i k = p) := by
        by_contra hc
        apply hcase
        push_neg at hc
        exact ⟨hc.1, fun ⟨i, hi⟩ => hc.2 i hi⟩
      obtain ⟨E₀, hE₀, hp, ⟨u, hu⟩, hmark0, hpre, hisoU, hmarksC, hAtt, _hextra⟩ :=
        hgeo.exceptional hcase'
      dsimp only at hisoU hmarksC hAtt
      have hEimp := hE.mem_irreducibleComponents
      have hfin' : {y : C'.total | y ∈ E ∧ (y ∉ C'.toBase.smoothLocus ∨
          ∃ i : Fin n, y ∈ Set.range (C'.marking i))}.Finite :=
        finite_specialSet_of_component hEimp
      have hE₀cl : IsClosed E₀ := isClosed_of_mem_irreducibleComponents E₀ hE₀
      -- attachment points of the exceptional component are not smooth:
      -- a smooth point lies on a unique irreducible component.
      have hatt_ns : ∀ a : C'.total, a ∈ E₀ →
          a ∈ ⋃ Z : {Z : Set C'.total // Z ∈ irreducibleComponents C'.total ∧ Z ≠ E₀}, Z.1 →
          a ∉ C'.toBase.smoothLocus := by
        intro a haE₀ haZ hsm
        obtain ⟨⟨Z, hZcomp, hZne⟩, haZ'⟩ := Set.mem_iUnion.mp haZ
        exact hZne (eq_of_mem_smoothLocus_irreducibleComponents
          (f := C'.toBase) hsm hZcomp hE₀ haZ' haE₀)
      by_cases hEcase : E = E₀
      · -- Case 1: the contracted component is the exceptional component
        subst hEcase
        rcases hcase' with hns | ⟨i, hi⟩
        · -- two non-smooth attachment points and the forgotten marking
          have hcard2 : (E ∩ ⋃ Z : {Z : Set C'.total // Z ∈ irreducibleComponents C'.total ∧
              Z ≠ E}, Z.1).ncard = 2 := hAtt hns
          obtain ⟨a₁, a₂, ha₁₂, hset⟩ := Set.ncard_eq_two.mp hcard2
          have ha₁ : a₁ ∈ (E ∩ ⋃ Z : {Z : Set C'.total //
              Z ∈ irreducibleComponents C'.total ∧ Z ≠ E}, Z.1) :=
            hset ▸ Set.mem_insert a₁ {a₂}
          have ha₂ : a₂ ∈ (E ∩ ⋃ Z : {Z : Set C'.total //
              Z ∈ irreducibleComponents C'.total ∧ Z ≠ E}, Z.1) :=
            hset ▸ Set.mem_insert_of_mem a₁ (Set.mem_singleton a₂)
          have hy₀smooth : C'.marking forgotten k ∈ C'.toBase.smoothLocus :=
            C'.range_marking_subset_smoothLocus forgotten ⟨k, rfl⟩
          have ha₁ns : a₁ ∉ C'.toBase.smoothLocus :=
            hatt_ns a₁ ha₁.1 ha₁.2
          have ha₂ns : a₂ ∉ C'.toBase.smoothLocus :=
            hatt_ns a₂ ha₂.1 ha₂.2
          exact three_le_ncard_of_triple _ hfin'
            ⟨hmark0, Or.inr ⟨forgotten, k, rfl⟩⟩
            ⟨ha₁.1, Or.inl ha₁ns⟩
            ⟨ha₂.1, Or.inl ha₂ns⟩
            (by intro hcon; rw [hcon] at hy₀smooth; exact ha₁ns hy₀smooth)
            (by intro hcon; rw [hcon] at hy₀smooth; exact ha₂ns hy₀smooth)
            ha₁₂
        · -- one attachment point, the remaining marking, and the forgotten marking
          obtain ⟨hy₁E, hcard1⟩ := hmarksC i hi
          obtain ⟨a, hset⟩ := Set.ncard_eq_one.mp hcard1
          have ha : a ∈ (E ∩ ⋃ Z : {Z : Set C'.total //
              Z ∈ irreducibleComponents C'.total ∧ Z ≠ E}, Z.1) :=
            hset ▸ Set.mem_singleton a
          have haEm := ha.1
          have haZ := ha.2
          have haNS : a ∉ C'.toBase.smoothLocus := hatt_ns a haEm haZ
          have hy₀smooth : C'.marking forgotten k ∈ C'.toBase.smoothLocus :=
            C'.range_marking_subset_smoothLocus forgotten ⟨k, rfl⟩
          have hy₁smooth : C'.marking (remaining i) k ∈ C'.toBase.smoothLocus :=
            C'.range_marking_subset_smoothLocus (remaining i) ⟨k, rfl⟩
          have hfg : forgotten ≠ remaining i := by
            intro hcon
            have hval := congrArg Fin.val hcon
            simp only [forgotten, remaining, Fin.val_cast, Fin.val_zero,
              Fin.val_succ] at hval
            omega
          have hy₀y₁ : C'.marking forgotten k ≠ C'.marking (remaining i) k :=
            C'.marking_apply_ne hfg k
          exact three_le_ncard_of_triple _ hfin'
            ⟨hmark0, Or.inr ⟨forgotten, k, rfl⟩⟩
            ⟨hy₁E, Or.inr ⟨remaining i, k, rfl⟩⟩
            ⟨haEm, Or.inl haNS⟩
            hy₀y₁
            (by intro hcon; rw [hcon] at hy₀smooth; exact haNS hy₀smooth)
            (by intro hcon; rw [hcon] at hy₁smooth; exact haNS hy₁smooth)
      · -- Case 2: the contracted component is a different component
        haveI : IsProper (rt ≫ C.toBase) := by rw [hrtbase]; infer_instance
        haveI : IsProper rt := IsProper.of_comp rt C.toBase
        have hrtclosed : IsClosedMap rt := Scheme.Hom.isClosedMap rt
        set η := hEimp.1.genericPoint with hηdef
        have hEgen : closure ({η} : Set C'.total) = E :=
          hEimp.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents E hEimp)
        -- rt η is not p: otherwise η ∈ rt ⁻¹' {p} = E₀, so E = closure {η} ⊆ E₀
        have hrtηp : rt η ≠ p := by
          intro hcon
          have hηE₀ : η ∈ E₀ := by
            have hmem : η ∈ rt ⁻¹' ({p} : Set C.total) := by
              show rt η ∈ ({p} : Set C.total)
              rw [hcon]
              exact Set.mem_singleton p
            rwa [hpre] at hmem
          have hsubE : E ⊆ E₀ := by
            rw [← hEgen]
            exact closure_minimal (Set.singleton_subset_iff.mpr hηE₀) hE₀cl
          exact hEcase (Set.Subset.antisymm hsubE (hEimp.2 hE₀.1 hsubE))
        set y := rt η
        have hyU : y ∈ ({p}ᶜ : Set C.total) := Set.mem_compl_singleton_iff.mpr hrtηp
        have hrtE : rt '' E = closure ({y} : Set C.total) := by
          have hηgp : IsGenericPoint η E :=
            hEimp.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents E hEimp)
          have himage : IsGenericPoint y (closure (rt '' E)) := hηgp.image rt.continuous
          rw [(hrtclosed E (isClosed_of_mem_irreducibleComponents E hEimp)).closure_eq] at himage
          exact himage.def.symm
        -- the component E' of C.total containing closure {y}
        obtain ⟨E', hE'imp, hE'sub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
          (closure ({y} : Set C.total)) isIrreducible_singleton.closure
        set η' := hE'imp.1.genericPoint with hη'def
        have hE'gen : closure ({η'} : Set C.total) = E' :=
          hE'imp.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents E' hE'imp)
        have hymem : y ∈ E' := hE'sub (subset_closure (Set.mem_singleton y))
        have hspec : η' ⤳ y :=
          specializes_iff_mem_closure.mpr (hE'gen.symm ▸ hymem)
        -- the open complement of p and the preimage iso data
        haveI := hisoU
        set U : C.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩ with hUdef
        set W : C'.total.Opens := rt ⁻¹ᵁ U with hWdef
        let V : Scheme := pullback rt U.ι
        have hηW : η ∈ W := hyU
        have hrange : Set.range (pullback.fst rt U.ι) = Set.range W.ι := by
          have h1 : (pullback.fst rt U.ι).opensRange = W := by
            rw [AlgebraicGeometry.Scheme.Hom.opensRange_pullbackFst,
              AlgebraicGeometry.Scheme.Opens.opensRange_ι]
          have h2 : W.ι.opensRange = W := AlgebraicGeometry.Scheme.Opens.opensRange_ι W
          rw [← AlgebraicGeometry.Scheme.Hom.coe_opensRange (pullback.fst rt U.ι),
            ← AlgebraicGeometry.Scheme.Hom.coe_opensRange W.ι, h1, h2]
        let hVe : V ≅ W.toScheme :=
          AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq (pullback.fst rt U.ι) W.ι hrange
        have hfac : hVe.hom ≫ W.ι = pullback.fst rt U.ι :=
          AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
        have hfaithful : ∀ w : W.toScheme,
            pullback.fst rt U.ι (hVe.inv w) = W.ι w := by
          intro w
          have hhom : hVe.hom (hVe.inv w) = w := by
            have h := congrArg (fun f => f w) (Iso.inv_hom_id hVe)
            simpa using h
          rw [← hfac, Scheme.Hom.comp_apply, hhom]
        have hUinj : Function.Injective U.ι := by
          intro a b hab
          exact Subtype.ext (by simpa using hab)
        -- the stalk of C'.total at η is a field
        have hfieldη : IsField (C'.total.presheaf.stalk η) := by
          haveI : AlgebraicGeometry.IsReduced C'.total :=
            AtWorstNodalOfRelativeDimensionOne.isReduced
              (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := C'.toBase))
          have hmax : @IsMax C'.total (specializationOrder C'.total).toLE η := by
            apply Stacks.Chow.genericPoint_isMax η
            rw [hEgen]
            exact hEimp
          exact Stacks.AlgebraicGeometry.isField_stalk_of_isMax hmax
        -- transport along the iso chain C'.total | V ≅ W.toScheme | pullback ≅ U.toScheme | C.total
        let xV : V := hVe.inv ⟨η, hηW⟩
        have hfst : pullback.fst rt U.ι xV = η := hfaithful ⟨η, hηW⟩
        have hsnd : pullback.snd rt U.ι xV = ⟨y, hyU⟩ := by
          apply hUinj
          have hc : ∀ w : V,
              U.ι (pullback.snd rt U.ι w) = rt (pullback.fst rt U.ι w) := by
            intro w
            have h2 : (pullback.fst rt U.ι ≫ rt) w = (pullback.snd rt U.ι ≫ U.ι) w := by
              rw [pullback.condition]
            rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
            exact h2.symm
          rw [hc xV, hfst]
          rfl
        have hfieldy : IsField (C.total.presheaf.stalk y) := by
          have e1 : C'.total.presheaf.stalk η ≃+* (V).presheaf.stalk xV := by
            have h := CategoryTheory.asIso ((pullback.fst rt U.ι).stalkMap xV)
            rw [hfst] at h
            exact commRingCatEquiv h
          have e2 : (V).presheaf.stalk xV ≃+*
              U.toScheme.presheaf.stalk ⟨y, hyU⟩ := by
            have h := CategoryTheory.asIso ((pullback.snd rt U.ι).stalkMap xV)
            rw [hsnd] at h
            exact (commRingCatEquiv h).symm
          have e3 : C.total.presheaf.stalk y ≃+* U.toScheme.presheaf.stalk ⟨y, hyU⟩ := by
            have h := CategoryTheory.asIso (U.ι.stalkMap ⟨y, hyU⟩)
            rw [show U.ι ⟨y, hyU⟩ = y from rfl] at h
            exact commRingCatEquiv h
          have hfieldU : IsField (U.toScheme.presheaf.stalk ⟨y, hyU⟩) :=
            (MulEquiv.isField_congr (e1.trans e2).toMulEquiv).mp hfieldη
          exact (MulEquiv.isField_congr e3.symm.toMulEquiv).mp hfieldU
        -- hence the specialization set of y is a singleton, so η' = y and E' = rt '' E
        have hsubPS : Subsingleton (PrimeSpectrum (C.total.presheaf.stalk y)) :=
          Stacks.Curves.subsingleton_primeSpectrum_of_isField hfieldy
        have hspecRange : Set.Subsingleton {z : C.total | z ⤳ y} := by
          rintro a ha b hb
          have hrange' := Scheme.range_fromSpecStalk (X := C.total) (x := y)
          rw [← hrange'] at ha hb
          obtain ⟨pa, rfl⟩ := ha
          obtain ⟨pb, rfl⟩ := hb
          have hp : pa = pb :=
            @Subsingleton.elim (PrimeSpectrum (C.total.presheaf.stalk y)) hsubPS pa pb
          rw [hp]
        have hη'eq : η' = y :=
          hspecRange (x := η') hspec (y := y)
            (specializes_iff_mem_closure.mpr (subset_closure (Set.mem_singleton y)))
        have hE'eq : E' = rt '' E := by
          have h1 : E' = closure ({η'} : Set C.total) := hE'gen.symm
          rw [h1, hη'eq]
          exact hrtE.symm
        -- E' is contracted by the map to G
        have hE'contr : (G.pullback s).IsContractedComponent E' := by
          refine (PrestableMap.isContractedComponent_iff (G.pullback s)).2 ⟨hE'imp, ?_⟩
          have hfun : ⇑(G.pullback s).map ∘ ⇑rt = ⇑(F.pullback s).map := by
            funext t
            simp only [Function.comp_apply]
            rw [← Scheme.Hom.comp_apply, hrtmap]
          have heq : (G.pullback s).map '' E' = (F.pullback s).map '' E := by
            rw [hE'eq, ← Set.image_comp, hfun]
          rw [heq]
          exact hE.subsingleton_image
        have hGlower : 3 ≤ {y' : C.total | y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
            ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))}.ncard :=
          contractedComponent_fibre_specialPoint_ncard_ge_three G hG hGstab K s hE'contr
        have hfinE' : {y' : C.total | y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
            ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))}.Finite :=
          finite_specialSet_of_component hE'imp
        -- smoothness transfers across the iso over U
        have hsmiff : ∀ x : C'.total, rt x ≠ p →
            (x ∈ C'.toBase.smoothLocus ↔ rt x ∈ C.toBase.smoothLocus) := by
          intro x hx
          have hxW : x ∈ W := Set.mem_compl_singleton_iff.mpr hx
          set e : W.toScheme ≅ U.toScheme :=
            hVe.symm ≪≫ CategoryTheory.asIso (pullback.snd rt U.ι) with hedef
          have heU : e.hom ≫ U.ι = W.ι ≫ rt := by
            show (hVe.symm ≪≫ CategoryTheory.asIso (pullback.snd rt U.ι)).hom ≫ U.ι = W.ι ≫ rt
            dsimp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.asIso_hom]
            rw [Category.assoc, ← pullback.condition, ← Category.assoc]
            congr 1
            rw [← hfac, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          have hcompat : e.hom ≫ (U.ι ≫ C.toBase) = (W.ι ≫ C'.toBase) ≫ 𝟙 (Spec (.of K)) := by
            rw [← Category.assoc, heU, Category.assoc, ← hrtbase, Category.comp_id]
          have hsmooth : (W.ι ≫ C'.toBase).smoothLocus =
              (TopologicalSpace.Opens.map e.hom.base).obj (U.ι ≫ C.toBase).smoothLocus :=
            Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso e
              (Iso.refl (Spec (.of K))) _ _ hcompat
          have hpre1 : W.ι ⁻¹ᵁ C'.toBase.smoothLocus = (W.ι ≫ C'.toBase).smoothLocus :=
            AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_eq W.ι C'.toBase
          have hpre2 : U.ι ⁻¹ᵁ C.toBase.smoothLocus = (U.ι ≫ C.toBase).smoothLocus :=
            AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_eq U.ι C.toBase
          have hehom : U.ι (e.hom ⟨x, hxW⟩) = rt x := by
            have h := congrArg (fun f => f (⟨x, hxW⟩ : W.toScheme)) heU
            rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
            rw [h]
            rfl
          have h1 : (⟨x, hxW⟩ : W.toScheme) ∈ W.ι ⁻¹ᵁ C'.toBase.smoothLocus ↔
              x ∈ C'.toBase.smoothLocus := Iff.rfl
          have h2 : (⟨x, hxW⟩ : W.toScheme) ∈ (W.ι ≫ C'.toBase).smoothLocus ↔
              e.hom ⟨x, hxW⟩ ∈ (U.ι ≫ C.toBase).smoothLocus := by
            rw [hsmooth]
            exact Iff.rfl
          have h3 : e.hom ⟨x, hxW⟩ ∈ (U.ι ≫ C.toBase).smoothLocus ↔
              U.ι (e.hom ⟨x, hxW⟩) ∈ C.toBase.smoothLocus := by
            rw [← hpre2]
            exact Iff.rfl
          rw [← h1, hpre1, h2, h3, hehom]
        -- injectivity of rt on W
        have hinjW : ∀ a b : C'.total, a ∈ W → b ∈ W → rt a = rt b → a = b := by
          intro a b ha hb hab
          have hfaithfulA : pullback.fst rt U.ι (hVe.inv ⟨a, ha⟩) = a := hfaithful ⟨a, ha⟩
          have hfaithfulB : pullback.fst rt U.ι (hVe.inv ⟨b, hb⟩) = b := hfaithful ⟨b, hb⟩
          have hUinj' : Function.Injective U.ι := hUinj
          have hgz : pullback.snd rt U.ι (hVe.inv ⟨a, ha⟩)
              = pullback.snd rt U.ι (hVe.inv ⟨b, hb⟩) := by
            apply hUinj'
            have hc : ∀ w : V,
                U.ι (pullback.snd rt U.ι w) = rt (pullback.fst rt U.ι w) := by
              intro w
              have h2 : (pullback.fst rt U.ι ≫ rt) w = (pullback.snd rt U.ι ≫ U.ι) w := by
                rw [pullback.condition]
              rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
              exact h2.symm
            rw [hc, hc, hfaithfulA, hfaithfulB, hab]
          have hsq : ∀ w : V, CategoryTheory.inv (pullback.snd rt U.ι)
              (pullback.snd rt U.ι w) = w := by
            intro w
            have h := congrArg (fun f => f w)
              (Iso.hom_inv_id (CategoryTheory.asIso (pullback.snd rt U.ι)))
            simpa [Scheme.Hom.comp_apply] using h
          have hw : hVe.inv ⟨a, ha⟩ = hVe.inv ⟨b, hb⟩ := by
            have h := hsq (hVe.inv ⟨a, ha⟩)
            rw [hgz] at h
            exact ((hsq (hVe.inv ⟨b, hb⟩)).symm.trans h).symm
          rw [← hfaithfulA, ← hfaithfulB, hw]
        -- the residue-field points of Spec K are unique
        haveI : Subsingleton ↥(Spec (.of K)) :=
          Stacks.Curves.subsingleton_primeSpectrum_of_isField (Field.toIsField K)
        -- every special point of E' away from p lifts to a special point of E
        have hlift : ∀ y' : C.total, y' ∈ E' → (y' ∉ C.toBase.smoothLocus ∨
            ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i)) → y' ≠ p →
            ∃ x ∈ E, rt x = y' ∧ (x ∉ C'.toBase.smoothLocus ∨
              ∃ j : Fin n, x ∈ Set.range (C'.marking j)) := by
          intro y' hy'E' hy'spec hy'p
          rw [hE'eq] at hy'E'
          obtain ⟨x, hxE, rfl⟩ := hy'E'
          have hxW : x ∈ W := Set.mem_compl_singleton_iff.mpr hy'p
          refine ⟨x, hxE, rfl, ?_⟩
          rcases hy'spec with hy'ns | ⟨i, hi⟩
          · left
            exact fun hsm => hy'ns ((hsmiff x hy'p).mp hsm)
          · right
            obtain ⟨t, ht⟩ := hi
            have htk : t = k := Subsingleton.elim t k
            have hrtmark : rt (C'.marking (remaining i) k) = C.marking i k := by
              have h3 := congrArg (fun f => f k) (hrtsucc i)
              rwa [Scheme.Hom.comp_apply] at h3
            have hmW : C'.marking (remaining i) k ∈ W := by
              have hmem : rt (C'.marking (remaining i) k) ∈ ({p}ᶜ : Set C.total) := by
                rw [hrtmark]
                have hne : rt x ≠ p := hy'p
                rw [← ht, htk] at hne
                exact Set.mem_compl_singleton_iff.mpr hne
              exact hmem
            have hxx : x = C'.marking (remaining i) k := by
              apply hinjW x _ hxW hmW
              rw [hrtmark, ← htk]
              exact ht.symm
            exact ⟨remaining i, hxx ▸ Set.mem_range_self k⟩
        -- choose two special points of E' distinct from p
        have hfinSD : {y' : C.total | (y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
            ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))) ∧ y' ≠ p}.Finite :=
          hfinE'.subset fun y' hy' => hy'.1
        have hge2 : 2 ≤ {y' : C.total | (y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
            ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))) ∧ y' ≠ p}.ncard := by
          have hsub : {y' : C.total | y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
              ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))}
              ⊆ {y' : C.total | (y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
                ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))) ∧ y' ≠ p} ∪ {p} := by
            rintro y' ⟨hy'E', hy'spec⟩
            by_cases h : y' = p
            · exact Or.inr (Set.mem_singleton_iff.mpr h)
            · exact Or.inl ⟨⟨hy'E', hy'spec⟩, h⟩
          have h1 := Set.ncard_le_ncard hsub
            (Set.Finite.union hfinSD (Set.finite_singleton p))
          have h2 := Set.ncard_union_le
            {y' : C.total | (y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
              ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))) ∧ y' ≠ p} {p}
          rw [Set.ncard_singleton] at h2
          omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := (Set.one_lt_ncard hfinSD).mp (by omega)
        obtain ⟨x₁, hx₁E, hrt₁, hx₁spec⟩ := hlift y₁ hy₁.1.1 hy₁.1.2 hy₁.2
        obtain ⟨x₂, hx₂E, hrt₂, hx₂spec⟩ := hlift y₂ hy₂.1.1 hy₂.1.2 hy₂.2
        have hx₁₂ : x₁ ≠ x₂ := by
          intro hcon
          apply hy₁₂
          rw [← hrt₁, ← hrt₂, hcon]
        by_cases hpS : p ∈ {y' : C.total | y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
            ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))}
        · -- p is one of the special points of E'; the third point lies over p
          have hpE' : p ∈ E' := hpS.1
          rw [hE'eq] at hpE'
          obtain ⟨x₀, hx₀E, hrtx₀⟩ := hpE'
          have hx₀E₀ : x₀ ∈ E₀ := by
            have hmem : x₀ ∈ rt ⁻¹' ({p} : Set C.total) := by
              show rt x₀ ∈ ({p} : Set C.total)
              rw [hrtx₀]
              exact Set.mem_singleton p
            rwa [hpre] at hmem
          have hx₀ns : x₀ ∉ C'.toBase.smoothLocus := by
            intro hsm
            exact hEcase (eq_of_mem_smoothLocus_irreducibleComponents
              (f := C'.toBase) hsm hEimp hE₀ hx₀E hx₀E₀)
          have hx₀₁ : x₀ ≠ x₁ := by
            intro hcon
            apply hy₁.2
            rw [hcon, hrt₁] at hrtx₀
            exact hrtx₀
          have hx₀₂ : x₀ ≠ x₂ := by
            intro hcon
            apply hy₂.2
            rw [hcon, hrt₂] at hrtx₀
            exact hrtx₀
          exact three_le_ncard_of_triple _ hfin'
            ⟨hx₀E, Or.inl hx₀ns⟩
            ⟨hx₁E, hx₁spec⟩
            ⟨hx₂E, hx₂spec⟩
            hx₀₁ hx₀₂ hx₁₂
        · -- three special points of E' are all different from p
          have hSD : {y' : C.total | (y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
              ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))) ∧ y' ≠ p}
              = {y' : C.total | y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
                ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))} := by
            ext y'
            constructor
            · exact fun h => h.1
            · intro h
              exact ⟨h, fun hy => hpS (hy ▸ h)⟩
          have hge3 : 2 < {y' : C.total | (y' ∈ E' ∧ (y' ∉ C.toBase.smoothLocus ∨
              ∃ i : Fin (n - 1), y' ∈ Set.range (C.marking i))) ∧ y' ≠ p}.ncard := by
            rw [hSD]
            omega
          obtain ⟨y₁', hy₁', y₂', hy₂', y₃', hy₃', hy₁₂', hy₁₃', hy₂₃'⟩ :=
            (Set.two_lt_ncard hfinSD).mp hge3
          obtain ⟨x₁', hx₁'E, hrt₁', hx₁'spec⟩ :=
            hlift y₁' hy₁'.1.1 hy₁'.1.2 hy₁'.2
          obtain ⟨x₂', hx₂'E, hrt₂', hx₂'spec⟩ :=
            hlift y₂' hy₂'.1.1 hy₂'.1.2 hy₂'.2
          obtain ⟨x₃', hx₃'E, hrt₃', hx₃'spec⟩ :=
            hlift y₃' hy₃'.1.1 hy₃'.1.2 hy₃'.2
          have hx₁₂' : x₁' ≠ x₂' := by
            intro hcon
            apply hy₁₂'
            rw [← hrt₁', ← hrt₂', hcon]
          have hx₁₃' : x₁' ≠ x₃' := by
            intro hcon
            apply hy₁₃'
            rw [← hrt₁', ← hrt₃', hcon]
          have hx₂₃' : x₂' ≠ x₃' := by
            intro hcon
            apply hy₂₃'
            rw [← hrt₂', ← hrt₃', hcon]
          exact three_le_ncard_of_triple _ hfin'
            ⟨hx₁'E, hx₁'spec⟩
            ⟨hx₂'E, hx₂'spec⟩
            ⟨hx₃'E, hx₃'spec⟩
            hx₁₂' hx₁₃' hx₂₃'
  change 3 ≤ specialPointCount C' hE.mem_irreducibleComponents.1.genericPoint
  rw [specialPointCount_eq_ncard_of_component hX hE.mem_irreducibleComponents]
  exact hgoal

end HodgeAtoms.Stack
