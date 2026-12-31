module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import Hironaka.Scheme.IdealSheaf.Order.Constructible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import StacksFrontier.Topology.Connected.FiniteFibres
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_comparison"]
public theorem fixedComponentComparison
    {K : Type} [Field K] [IsAlgClosed K]
    {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K))
    [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    [ModObj (Grp.X (C := Over (Spec (CommRingCat.of K)))
      (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (rep : ∃ (F : Over (Spec (CommRingCat.of K))) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over (Spec (CommRingCat.of K))) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor
          (Grp.X (C := Over (Spec (CommRingCat.of K)))
            (TauCeti.SplitTorus.groupScheme K (Fin 1)))
          (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f) :
    let S := Spec (CommRingCat.of K)
    let G := Grp.X (C := Over S) (TauCeti.SplitTorus.groupScheme K (Fin 1))
    let Z : Over S := schemeFixedLocus G (Over.mk v) rep
    let i : Z ⟶ Over.mk v := rep.choose_spec.choose
    letI : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
    let Fixed := ↥(MulAction.fixedPoints Kˣ (closedPoints V))
    ∃ (e : closedPoints Z.left ≃ₜ Fixed)
      (e_comp : ConnectedComponents Z.left ≃ ConnectedComponents Fixed),
      (∀ z : closedPoints Z.left, (e z).val.val = i.left z.val) ∧
      (∀ z : closedPoints Z.left,
        e_comp (ConnectedComponents.mk z.val) = ConnectedComponents.mk (e z)) ∧
      (∀ e_comp' : ConnectedComponents Z.left ≃ ConnectedComponents Fixed,
        (∀ z : closedPoints Z.left,
          e_comp' (ConnectedComponents.mk z.val) = ConnectedComponents.mk (e z)) →
          e_comp' = e_comp) := by
  intro S G Z i Fixed
  have hclosed : IsClosedImmersion i.left := rep.choose_spec.choose_spec.1
  have huniv := rep.choose_spec.choose_spec.2
  haveI : IsClosedImmersion i.left := hclosed
  have hZhom : Z.hom = i.left ≫ v := (Over.w i).symm
  haveI : LocallyOfFiniteType Z.hom := by rw [hZhom]; infer_instance
  haveI : QuasiCompact Z.hom := by rw [hZhom]; infer_instance
  haveI : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  haveI : AlgebraicGeometry.IsNoetherian Z.left :=
    AlgebraicGeometry.Scheme.Hom.isNoetherian_of_field Z.hom
  haveI : TopologicalSpace.NoetherianSpace Z.left := by infer_instance
  haveI : TopologicalSpace.NoetherianSpace (closedPoints Z.left) := by infer_instance
  haveI : LocallyOfFiniteType G.hom :=
    TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
  haveI : AddGroup.FG (Fin 1 →₀ ℤ) := by
    rw [AddGroup.fg_def, AddSubgroup.fg_iff]
    refine ⟨{Finsupp.single 0 1}, ?_, Set.finite_singleton _⟩
    rw [AddSubgroup.eq_top_iff']
    intro f
    have hf : f = Finsupp.single (0 : Fin 1) (f 0) := by
      apply Finsupp.ext
      intro j
      simp [Fin.eq_zero j]
    rw [hf]
    have hzs : Finsupp.single (0 : Fin 1) (f 0) =
        f 0 • Finsupp.single (0 : Fin 1) 1 := by simp
    rw [hzs]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_singleton _)) _
  haveI : AlgebraicGeometry.Smooth G.hom :=
    TauCeti.GroupScheme.IsSplitTorus.smooth
      (TauCeti.GroupScheme.isSplitTorus_iff.mpr
        ⟨Fin 1 →₀ ℤ, inferInstance, inferInstance, inferInstance,
          ⟨(TauCeti.GroupScheme.diagonalizableSpecIso (Fin 1 →₀ ℤ) K).symm⟩⟩)
  haveI : AlgebraicGeometry.IsReduced G.left := isReduced_of_smooth G.hom
  letI : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  have horbit_iff : ∀ f : 𝟙_ (Over S) ⟶ Over.mk v,
      (MonoidalCategory.whiskerLeft G f ≫ ModObj.smul (M := G) (X := Over.mk v) =
        snd G (𝟙_ (Over S)) ≫ f) ↔
        TauCeti.orbitMap G f = toUnit G ≫ f := by
    intro f
    have hlift : lift (𝟙 G) (toUnit G ≫ f) =
        lift (𝟙 G) (toUnit G) ≫ MonoidalCategory.whiskerLeft G f := by
      simp [CartesianMonoidalCategory.comp_lift]
    have horbit : TauCeti.orbitMap G f =
        lift (𝟙 G) (toUnit G ≫ f) ≫ ModObj.smul (M := G) (X := Over.mk v) := by
      have h2 := TauCeti.comp_orbitMap G (𝟙 G) f
      simp only [Category.id_comp] at h2
      rw [h2, Hom.smul_def]
    constructor
    · intro h
      rw [horbit, hlift, Category.assoc, h]
      simp
    · intro h
      have hinv : (lift (𝟙 G) (toUnit G) : G ⟶ G ⊗ 𝟙_ (Over S)) =
          (MonoidalCategoryStruct.rightUnitor G).inv := by
        ext <;> simp [CartesianMonoidalCategory.rightUnitor_inv_fst,
          CartesianMonoidalCategory.rightUnitor_inv_snd]
      apply (cancel_epi (MonoidalCategoryStruct.rightUnitor G).inv).mp
      have hcomp : (MonoidalCategoryStruct.rightUnitor G).inv ≫
          (MonoidalCategory.whiskerLeft G f ≫ ModObj.smul (M := G) (X := Over.mk v)) =
          lift (𝟙 G) (toUnit G ≫ f) ≫ ModObj.smul (M := G) (X := Over.mk v) := by
        rw [← hinv, ← Category.assoc, ← hlift]
      have hcomp2 : (MonoidalCategoryStruct.rightUnitor G).inv ≫
          (snd G (𝟙_ (Over S)) ≫ f) = toUnit G ≫ f := by
        rw [← hinv]
        simp
      rw [hcomp, ← horbit, h, hcomp2]
  have hmem_iff : ∀ f : 𝟙_ (Over S) ⟶ Over.mk v,
      (f ∈ (fixedPointFunctor G (Over.mk v)).obj (Opposite.op (𝟙_ (Over S))) ↔
        MonoidalCategory.whiskerLeft G f ≫ ModObj.smul (M := G) (X := Over.mk v) =
          snd G (𝟙_ (Over S)) ≫ f) := fun _ => Iff.rfl
  have hclosedPt : ∀ z : closedPoints Z.left, i.left z.val ∈ closedPoints V := by
    intro z
    have hpre := (IsClosedImmersion.isClosedEmbedding i.left).preimage_closedPoints
    have hmem : ∀ x : Z.left, x ∈ closedPoints Z.left ↔
        i.left x ∈ closedPoints V :=
      fun x => (Set.ext_iff.mp hpre x).symm
    exact (hmem z.val).mp z.property
  have hforward : ∀ z : closedPoints Z.left,
      ∀ u : Kˣ, u • (⟨i.left z.val, hclosedPt z⟩ : closedPoints V) =
        ⟨i.left z.val, hclosedPt z⟩ := by
    intro z u
    let p : 𝟙_ (Over S) ⟶ Z :=
      (ClosedPointAction.closedPointEquiv Z.hom).symm z
    let f : 𝟙_ (Over S) ⟶ Over.mk v := p ≫ i
    have hpval : p.left (IsLocalRing.closedPoint K) = z.val := by
      have hv := ClosedPointAction.closedPointEquiv_val Z.hom p
      rw [show ClosedPointAction.closedPointEquiv Z.hom p = z from
        Equiv.apply_symm_apply _ _] at hv
      exact hv.symm
    have hfclosed : ClosedPointAction.closedPointEquiv v f =
        (⟨i.left z.val, hclosedPt z⟩ : closedPoints V) := by
      apply Subtype.ext
      show (ClosedPointAction.closedPointEquiv v f).val = i.left z.val
      rw [ClosedPointAction.closedPointEquiv_val]
      change i.left (p.left (IsLocalRing.closedPoint K)) = i.left z.val
      rw [hpval]
    have hfix : f ∈ (fixedPointFunctor G (Over.mk v)).obj
        (Opposite.op (𝟙_ (Over S))) :=
      (huniv (𝟙_ (Over S)) f).mpr ⟨p, rfl⟩
    have horbitf : TauCeti.orbitMap G f = toUnit G ≫ f :=
      (horbit_iff f).mp ((hmem_iff f).mp hfix)
    have hev : ClosedPointAction.closedPointEquiv v
        (ClosedPointAction.pointsEquiv.symm u ≫ ClosedPointAction.orbit v
          (ClosedPointAction.closedPointEquiv v f)) =
        u • ClosedPointAction.closedPointEquiv v f :=
      ClosedPointAction.orbit_evaluate v u _
    have horbit_eq : ClosedPointAction.orbit v
        (ClosedPointAction.closedPointEquiv v f) =
        TauCeti.orbitMap G f := by
      show TauCeti.orbitMap G ((ClosedPointAction.closedPointEquiv v).symm
        (ClosedPointAction.closedPointEquiv v f)) = _
      rw [Equiv.symm_apply_apply]
    rw [horbit_eq, horbitf] at hev
    have hunit : ClosedPointAction.pointsEquiv.symm u ≫ toUnit G ≫ f = f := by
      rw [← Category.assoc,
        Subsingleton.elim (ClosedPointAction.pointsEquiv.symm u ≫ toUnit G)
          (𝟙 (𝟙_ (Over S))), Category.id_comp]
    rw [hunit, hfclosed] at hev
    exact hev.symm
  have hreverse : ∀ x : closedPoints V,
      (∀ u : Kˣ, u • x = x) → ∃ z : closedPoints Z.left, i.left z.val = x.val := by
    intro x hx
    let f : 𝟙_ (Over S) ⟶ Over.mk v :=
      (ClosedPointAction.closedPointEquiv v).symm x
    have horbitf : TauCeti.orbitMap G f = toUnit G ≫ f := by
      apply Over.OverMorphism.ext
      change (TauCeti.orbitMap G f).left = (toUnit G ≫ f).left
      have hw1 : (TauCeti.orbitMap G f).left ≫ v = G.hom := Over.w _
      have hw2 : (toUnit G ≫ f).left ≫ v = G.hom := Over.w _
      haveI : LocallyOfFiniteType ((TauCeti.orbitMap G f).left ≫ v) := by
        rw [hw1]
        infer_instance
      apply AlgebraicGeometry.ext_of_apply_eq
        (f := (TauCeti.orbitMap G f).left) (g := (toUnit G ≫ f).left)
        v Set.univ isOpen_univ.isLocallyClosed dense_univ
      · intro y _ hy
        let m : 𝟙_ (Over S) ⟶ G :=
          (ClosedPointAction.closedPointEquiv G.hom).symm ⟨y, hy⟩
        let u : Kˣ := ClosedPointAction.pointsEquiv m
        have hmval : m.left (IsLocalRing.closedPoint K) = y := by
          have hv := ClosedPointAction.closedPointEquiv_val G.hom m
          rw [show ClosedPointAction.closedPointEquiv G.hom m = ⟨y, hy⟩ from
            Equiv.apply_symm_apply _ _] at hv
          exact hv.symm
        have hev : ClosedPointAction.closedPointEquiv v
            (ClosedPointAction.pointsEquiv.symm u ≫ ClosedPointAction.orbit v x) =
            u • x :=
          ClosedPointAction.orbit_evaluate v u x
        have horbit_eq : ClosedPointAction.orbit v x =
            TauCeti.orbitMap G f := rfl
        rw [hx u] at hev
        have hmeq : ClosedPointAction.pointsEquiv.symm u = m :=
          MulEquiv.symm_apply_apply _ _
        rw [hmeq, horbit_eq] at hev
        have hval := congrArg Subtype.val hev
        rw [ClosedPointAction.closedPointEquiv_val] at hval
        have h1 : (TauCeti.orbitMap G f).left y = x.val := by
          have h2 : (m ≫ TauCeti.orbitMap G f).left
              (IsLocalRing.closedPoint K) = x.val := hval
          change (TauCeti.orbitMap G f).left
            (m.left (IsLocalRing.closedPoint K)) = x.val at h2
          rw [hmval] at h2
          exact h2
        have h2c : (toUnit G ≫ f).left y = x.val := by
          have h3 : m ≫ (toUnit G ≫ f) = f := by
            rw [← Category.assoc,
              Subsingleton.elim (m ≫ toUnit G) (𝟙 (𝟙_ (Over S))), Category.id_comp]
          have h4 : (m ≫ (toUnit G ≫ f)).left
              (IsLocalRing.closedPoint K) = x.val := by
            rw [h3]
            have hv := ClosedPointAction.closedPointEquiv_val v f
            rw [show ClosedPointAction.closedPointEquiv v f = x from
              Equiv.apply_symm_apply _ _] at hv
            exact hv.symm
          change (toUnit G ≫ f).left
            (m.left (IsLocalRing.closedPoint K)) = x.val at h4
          rw [hmval] at h4
          exact h4
        rw [h1, h2c]
      · rw [hw1, hw2]
    have hfixw : MonoidalCategory.whiskerLeft G f ≫
        ModObj.smul (M := G) (X := Over.mk v) =
        snd G (𝟙_ (Over S)) ≫ f :=
      (horbit_iff f).mpr horbitf
    obtain ⟨g, hg⟩ := (huniv (𝟙_ (Over S)) f).mp ((hmem_iff f).mpr hfixw)
    refine ⟨ClosedPointAction.closedPointEquiv Z.hom g, ?_⟩
    have hcomp : i.left (g.left (IsLocalRing.closedPoint K)) =
        f.left (IsLocalRing.closedPoint K) := by
      have h5 : (g ≫ i).left (IsLocalRing.closedPoint K) =
          f.left (IsLocalRing.closedPoint K) := by
        rw [hg]
      exact h5
    have hvZ := ClosedPointAction.closedPointEquiv_val Z.hom g
    have hv := ClosedPointAction.closedPointEquiv_val v f
    rw [show ClosedPointAction.closedPointEquiv v f = x from
      Equiv.apply_symm_apply _ _] at hv
    calc i.left (ClosedPointAction.closedPointEquiv Z.hom g).val
        = i.left (g.left (IsLocalRing.closedPoint K)) := congrArg _ hvZ
      _ = f.left (IsLocalRing.closedPoint K) := hcomp
      _ = x.val := hv.symm
  have hmem_fixed : ∀ z : closedPoints Z.left,
      (⟨i.left z.val, hclosedPt z⟩ : closedPoints V) ∈
        MulAction.fixedPoints Kˣ (closedPoints V) := by
    intro z
    rw [MulAction.mem_fixedPoints]
    exact hforward z
  let e0 : closedPoints Z.left → Fixed :=
    fun z => ⟨⟨i.left z.val, hclosedPt z⟩, hmem_fixed z⟩
  have he0_bij : Function.Bijective e0 := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have h2 : i.left a.val = i.left b.val :=
        congrArg (fun w : Fixed => w.val.val) hab
      exact (IsClosedImmersion.isClosedEmbedding i.left).injective h2
    · intro w
      obtain ⟨z, hz⟩ := hreverse w.val (MulAction.mem_fixedPoints.mp w.property)
      refine ⟨z, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hz
  have he0_inducing : Topology.IsInducing e0 := by
    have hcomp : Topology.IsInducing
        ((fun w : Fixed => w.val.val) ∘ e0) := by
      have hfun : (fun w : Fixed => w.val.val) ∘ e0 =
          i.left ∘ Subtype.val := rfl
      rw [hfun]
      exact (IsClosedImmersion.isClosedEmbedding i.left).isInducing.comp
        Topology.IsInducing.subtypeVal
    exact (Topology.IsInducing.of_comp_iff
      (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)).mp hcomp
  let e : closedPoints Z.left ≃ₜ Fixed :=
    (Equiv.ofBijective e0 he0_bij).toHomeomorphOfIsInducing he0_inducing
  have he_apply : ∀ z : closedPoints Z.left, (e z).val.val = i.left z.val :=
    fun z => rfl
  let φ : ConnectedComponents (closedPoints Z.left) → ConnectedComponents Z.left :=
    Continuous.connectedComponentsMap continuous_subtype_val
  have hφmk : ∀ z : closedPoints Z.left,
      φ (ConnectedComponents.mk z) = ConnectedComponents.mk z.val := by
    intro z
    simp [φ, Continuous.connectedComponentsMap_mk]
  have hφbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
      rw [hφmk, hφmk] at hab
      rw [ConnectedComponents.coe_eq_coe'] at hab
      rw [ConnectedComponents.coe_eq_coe']
      by_contra ha
      set E : Set (closedPoints Z.left) := connectedComponent b with hEdef
      have hEclopen : IsClopen E := Stacks.isClopen_connectedComponent_of_finite b
      set F : Set Z.left := closure (Subtype.val '' E) with hFdef
      set Gc : Set Z.left := closure (Subtype.val '' Eᶜ) with hGdef
      have hcap : ∀ {s : Set (closedPoints Z.left)}, IsClosed s →
          closure (Subtype.val '' s) ∩ closedPoints Z.left =
            Subtype.val '' s := by
        intro s hs
        obtain ⟨C, hCclosed, hCs⟩ := isClosed_induced_iff.mp hs
        have himage : Subtype.val '' s = C ∩ closedPoints Z.left := by
          rw [← hCs, Set.image_preimage_eq_inter_range, Subtype.range_coe]
        have hsubC : closure (Subtype.val '' s) ⊆ C := by
          apply closure_minimal _ hCclosed
          rw [himage]
          exact Set.inter_subset_left
        apply Set.Subset.antisymm
        · rintro x ⟨hxF, hxD⟩
          rw [himage]
          exact ⟨hsubC hxF, hxD⟩
        · rintro x ⟨y, hy, rfl⟩
          exact ⟨subset_closure ⟨y, hy, rfl⟩, y.property⟩
      have hFcap := hcap hEclopen.isClosed
      have hGcap := hcap hEclopen.isOpen.isClosed_compl
      have hFG : F ∪ Gc = Set.univ := by
        have hdense : closure (closedPoints Z.left) ⊆ F ∪ Gc := by
          apply closure_minimal _ (isClosed_closure.union isClosed_closure)
          intro x hxD
          by_cases hxx : (⟨x, hxD⟩ : closedPoints Z.left) ∈ E
          · exact Or.inl (subset_closure ⟨⟨x, hxD⟩, hxx, rfl⟩)
          · exact Or.inr (subset_closure ⟨⟨x, hxD⟩, hxx, rfl⟩)
        rw [closure_closedPoints] at hdense
        exact Set.eq_univ_of_univ_subset hdense
      have hdisj : Disjoint F Gc := by
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne
        have hnonempty : (F ∩ Gc).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr hne
        obtain ⟨w, hw⟩ := nonempty_inter_closedPoints hnonempty
          (isClosed_closure.inter isClosed_closure).isLocallyClosed
        have hwE : w ∈ Subtype.val '' E := by
          rw [← hFcap]
          exact ⟨hw.1.1, hw.2⟩
        have hwEc : w ∈ Subtype.val '' Eᶜ := by
          rw [← hGcap]
          exact ⟨hw.1.2, hw.2⟩
        obtain ⟨a', ha'E, rfl⟩ := hwE
        obtain ⟨b', hb'Ec, hb'eq⟩ := hwEc
        have hba : b' = a' := Subtype.ext hb'eq
        subst hba
        exact hb'Ec ha'E
      have hFcompl : Fᶜ = Gc := by
        apply Set.Subset.antisymm
        · intro x hx
          have hxU : x ∈ F ∪ Gc := by
            rw [hFG]
            trivial
          cases hxU with
          | inl h => exact absurd h hx
          | inr h => exact h
        · intro x hx hxF
          exact Set.disjoint_left.mp hdisj hxF hx
      have hFopen : IsOpen F := by
        rw [show F = Fᶜᶜ from (compl_compl F).symm]
        have hFc : IsClosed Fᶜ := by
          rw [hFcompl]
          exact isClosed_closure
        exact hFc.isOpen_compl
      have hFclopen : IsClopen F := ⟨isClosed_closure, hFopen⟩
      have hbF : b.val ∈ F :=
        subset_closure ⟨b, show b ∈ E from mem_connectedComponent, rfl⟩
      have haGc : a.val ∈ Gc := subset_closure ⟨a, ha, rfl⟩
      have haF : a.val ∈ F := hFclopen.connectedComponent_subset hbF hab
      exact Set.disjoint_left.mp hdisj haF haGc
    · intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨w, hw⟩ := nonempty_inter_closedPoints
        (Z := connectedComponent x)
        ⟨x, show x ∈ connectedComponent x from mem_connectedComponent⟩
        isClosed_connectedComponent.isLocallyClosed
      exact ⟨ConnectedComponents.mk ⟨w, hw.2⟩, by
        rw [hφmk]
        exact (ConnectedComponents.coe_eq_coe').mpr hw.1⟩
  let compD : ConnectedComponents Z.left ≃
      ConnectedComponents (closedPoints Z.left) :=
    (Equiv.ofBijective φ hφbij).symm
  have hcompF_bij : Function.Bijective
      (Continuous.connectedComponentsMap e.continuous_toFun :
        ConnectedComponents (closedPoints Z.left) → ConnectedComponents Fixed) := by
    have hleft : ∀ c, Continuous.connectedComponentsMap e.symm.continuous_toFun
        (Continuous.connectedComponentsMap e.continuous_toFun c) = c := by
      intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      simp [Continuous.connectedComponentsMap_mk]
    have hright : ∀ c, Continuous.connectedComponentsMap e.continuous_toFun
        (Continuous.connectedComponentsMap e.symm.continuous_toFun c) = c := by
      intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      simp [Continuous.connectedComponentsMap_mk]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨Continuous.connectedComponentsMap e.symm.continuous_toFun, hleft, hright⟩
  let compF : ConnectedComponents (closedPoints Z.left) ≃
      ConnectedComponents Fixed :=
    Equiv.ofBijective _ hcompF_bij
  let e_comp : ConnectedComponents Z.left ≃ ConnectedComponents Fixed :=
    compD.trans compF
  have hcomp_apply : ∀ z : closedPoints Z.left,
      e_comp (ConnectedComponents.mk z.val) =
        ConnectedComponents.mk (e z) := by
    intro z
    have h1 : compD (ConnectedComponents.mk z.val) =
        ConnectedComponents.mk z := by
      apply (Equiv.ofBijective φ hφbij).injective
      simp [compD, hφmk]
    show compF (compD (ConnectedComponents.mk z.val)) = _
    rw [h1]
    simp [compF, Continuous.connectedComponentsMap_mk]
  refine ⟨e, e_comp, he_apply, hcomp_apply, ?_⟩
  intro e_comp' h'
  apply Equiv.ext
  intro c
  obtain ⟨z, hz⟩ := hφbij.2 c
  obtain ⟨z0, rfl⟩ := ConnectedComponents.surjective_coe z
  have hc : c = ConnectedComponents.mk z0.val := by
    rw [← hz, hφmk]
  rw [hc, h' z0, hcomp_apply]

end HodgeAtoms
