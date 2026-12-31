module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.Topology.JacobsonSpace
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionComponentStalks
import StacksCore.FieldTheory.IsAlgClosed.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- The coarse space of a connected separated Deligne-Mumford stack of finite type has a point, each
of its points comes from a complex point of the stack, and a map from the stack to a scheme sends it
into one of two disjoint closed subschemes as soon as it sends it into their union. -/
@[blueprint "HodgeAtoms.fixedComponent_coarse_points"]
theorem fixedComponent_coarse_points {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    [ConnectedSpace (StackPoints G.X)]
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 M.left π.left)
    {n : ℕ} (Y : Over S)
    (f : Fin n → StackOver.Hom G (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y))) :
    let p := (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)
    let A := complexAlgebraicSpaceRealization.obj M
    let ev := fun m => cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc (f m)).val).hom
    Nonempty A ∧
    (∀ u : A, ∃ v, ∀ m,
      (ev m u : ComplexPoint Y).left = (((f m).left.app ⟨op S⟩).toFunctor.obj v).down.as) ∧
    ∀ (m) (F₁ F₂ : Over S) (i₁ : F₁ ⟶ Y) (i₂ : F₂ ⟶ Y)
      [IsClosedImmersion i₁.left] [IsClosedImmersion i₂.left],
      (∀ q₁ q₂, Point.map i₁ q₁ ≠ Point.map i₂ q₂) →
      (∀ u, (∃ q, Point.map i₁ q = ev m u) ∨ ∃ q, Point.map i₂ q = ev m u) →
      (∀ u, ∃ q, Point.map i₁ q = ev m u) ∨ ∀ u, ∃ q, Point.map i₂ q = ev m u := by
  set cmp := IsHomeomorph.homeomorph
    (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
    (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y) with hcmpdef
  set ev : ∀ m : Fin n, ↥(complexAlgebraicSpaceRealization.obj M) → ComplexPoint Y := fun m =>
    cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc (f m)).val).hom
    with hevdef
  have pt_pull_yoneda : ∀ {Ts Ws : Scheme.{0}} {C : StackInGroupoids.{0}} {Z : Scheme.{0}}
      (ψ : StackInGroupoids.Hom C (schemeStack Z)) (g : Ws ⟶ Ts)
      (x : C.toSchPseudofunctor.obj ⟨op Ts⟩),
      pt (yoneda.obj Z) (((ψ.app ⟨op Ws⟩).toFunctor.obj
        ((C.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x))) =
        g ≫ pt (yoneda.obj Z) (((ψ.app ⟨op Ts⟩).toFunctor.obj x)) := by
    intro Ts Ws C Z ψ g x
    have h := (hom_eq (yoneda.obj Z)
      ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app x).hom).symm
    have h2 : pt (yoneda.obj Z) (((ψ.app ⟨op Ws⟩).toFunctor.obj
        ((C.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x))) =
        pt (yoneda.obj Z) (((schemeStack Z).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (((ψ.app ⟨op Ts⟩).toFunctor.obj x))) := h.symm
    rw [h2]
    rfl
  have hπpt : ∀ {Ts : Scheme.{0}} (x : G.X.toSchPseudofunctor.obj ⟨op Ts⟩),
      M.hom.hom.app (op Ts) (pt M.left.obj ((π.left.app ⟨op Ts⟩).toFunctor.obj x)) =
        G.str x := by
    intro Ts x
    have h := congrArg (fun ψ : StackInGroupoids.Hom G.X (schemeStack S) =>
      pt (yoneda.obj S) ((ψ.app ⟨op Ts⟩).toFunctor.obj x)) π.w
    exact h
  have h2 : ∀ u : ↥(complexAlgebraicSpaceRealization.obj M), ∃ v, ∀ m,
      (ev m u).left = (((f m).left.app ⟨op S⟩).toFunctor.obj v).down.as := by
    intro u
    obtain ⟨t, ht⟩ := coarseModuliFactorOver_lift_ev hG π hc Y f u
    exact ⟨t, fun m => (ht m).symm⟩
  have hCpoint : ∀ {V : Scheme.{0}} (fV : V ⟶ S) [LocallyOfFiniteType fV] (v : V),
      IsClosed ({v} : Set V) → ∃ q : S ⟶ V, q ≫ fV = 𝟙 S ∧
        q (IsLocalRing.closedPoint ℂ) = v := by
    intro V fV _ v hv
    letI : Algebra ℂ (V.residueField v) :=
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ fV.appTop ≫ V.Γevaluation v).hom.toAlgebra
    have hfin : Module.Finite ℂ (V.residueField v) :=
      Stacks.Curves.module_finite_residueField_of_isClosed fV v hv
    haveI : Algebra.IsAlgebraic ℂ (V.residueField v) := Algebra.IsAlgebraic.of_finite ℂ _
    have hsurj : Function.Surjective (algebraMap ℂ (V.residueField v)) :=
      (Stacks.isAlgClosed_iff_forall_algebraMap_surjective ℂ).mp inferInstance _
    have hinj : Function.Injective (algebraMap ℂ (V.residueField v)) :=
      FaithfulSMul.algebraMap_injective ℂ _
    let e : ℂ ≃+* (V.residueField v) := RingEquiv.ofBijective (algebraMap ℂ _) ⟨hinj, hsurj⟩
    refine ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ V.fromSpecResidueField v, ?_, ?_⟩
    rw [Category.assoc, Stacks.AlgebraicGeometry.fromSpecResidueField_comp, ← Spec.map_comp]
    have hid : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ fV.appTop ≫ V.Γevaluation v) ≫
        (CommRingCat.ofHom e.symm.toRingHom) = 𝟙 _ := by
      ext c
      exact e.symm_apply_apply c
    rw [hid]
    simp
    simp only [ConcreteCategory.comp_apply]
    exact Scheme.fromSpecResidueField_apply v _
  obtain ⟨-, Aat, hQC, hFT⟩ :=
    (dmFiniteTypeProperStacks_isFiniteTypeStack_iff G).mp hG.2.2
  haveI : LocallyOfFiniteType (G.atlasStr Aat) := hFT
  haveI : JacobsonSpace Aat.U := LocallyOfFiniteType.jacobsonSpace (G.atlasStr Aat)
  have h1 : Nonempty ↥(complexAlgebraicSpaceRealization.obj M) := by
    obtain ⟨p⟩ : Nonempty (StackPoints G.X) := inferInstance
    obtain ⟨-, -, hsurj⟩ := points_atlas_and_space_agreement.2 Aat
    obtain ⟨a, -⟩ := hsurj p
    obtain ⟨w, -, hw⟩ := nonempty_inter_closedPoints
      (⟨a, trivial⟩ : (Set.univ : Set Aat.U).Nonempty) isOpen_univ.isLocallyClosed
    obtain ⟨q, hq, -⟩ := hCpoint (G.atlasStr Aat) w hw
    let ξA := (Aat.map.app ⟨op Aat.U⟩).toFunctor.obj
      (show ULift.{1} (Discrete (Aat.U ⟶ Aat.U)) from ⟨⟨𝟙 Aat.U⟩⟩)
    let tq := (G.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ξA
    have hstr : G.str tq = 𝟙 S := by
      have h1 := pt_pull_yoneda G.toBase q ξA
      rw [show pt (yoneda.obj S) ((G.toBase.app ⟨op Aat.U⟩).toFunctor.obj ξA) =
        G.atlasStr Aat from rfl] at h1
      exact h1.trans hq
    obtain ⟨u, -⟩ := coarseModuliFactorOver_ev_pt hG π hc tq (by rw [hπpt tq, hstr])
    exact ⟨u⟩
  have h3 : ∀ (m : Fin n) (F₁ F₂ : Over S) (i₁ : F₁ ⟶ Y) (i₂ : F₂ ⟶ Y)
      [IsClosedImmersion i₁.left] [IsClosedImmersion i₂.left],
      (∀ q₁ q₂, Point.map i₁ q₁ ≠ Point.map i₂ q₂) →
      (∀ u, (∃ q, Point.map i₁ q = ev m u) ∨ ∃ q, Point.map i₂ q = ev m u) →
      (∀ u, ∃ q, Point.map i₁ q = ev m u) ∨ ∀ u, ∃ q, Point.map i₂ q = ev m u := by
    intro m F₁ F₂ i₁ i₂ inst1 inst2 hdisj hcover
    haveI : Subsingleton ↥S :=
      (isSpecOfField_subsingleton (IsSpecOfField.ofSpec (CommRingCat.of ℂ)
        (Field.toIsField ℂ))).1
    let ypt : StackFieldPoint G.X.toSchPseudofunctor → Y.left :=
      fun a => (show a.S ⟶ Y.left from
        pt (yoneda.obj Y.left) (((f m).left.app ⟨op a.S⟩).toFunctor.obj a.x))
        (Classical.choice (isSpecOfField_subsingleton a.isSpecOfField).2)
    have hy_rel : ∀ {a b : StackFieldPoint G.X.toSchPseudofunctor},
        StackPoints.Rel a b → ypt a = ypt b := by
      intro a b hrel
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp hrel
      have hiso := (Cat.Hom.toNatIso ((f m).left.naturality i.op.toLoc)).symm.app a.x ≪≫
        ((f m).left.app ⟨op L⟩).toFunctor.mapIso e ≪≫
        (Cat.Hom.toNatIso ((f m).left.naturality j.op.toLoc)).app b.x
      have hpt := hom_eq (yoneda.obj Y.left) hiso.hom
      have hpt2 : (i ≫ pt (yoneda.obj Y.left) (((f m).left.app ⟨op a.S⟩).toFunctor.obj a.x)) =
          (j ≫ pt (yoneda.obj Y.left) (((f m).left.app ⟨op b.S⟩).toFunctor.obj b.x)) := hpt
      have hptL := congrArg (fun φ : L ⟶ Y.left =>
        φ (Classical.choice (isSpecOfField_subsingleton hL).2)) hpt2
      rw [show (i ≫ pt (yoneda.obj Y.left) (((f m).left.app ⟨op a.S⟩).toFunctor.obj a.x))
            (Classical.choice (isSpecOfField_subsingleton hL).2) =
          (show a.S ⟶ Y.left from
            pt (yoneda.obj Y.left) (((f m).left.app ⟨op a.S⟩).toFunctor.obj a.x))
            (i (Classical.choice (isSpecOfField_subsingleton hL).2)) from rfl,
        show (j ≫ pt (yoneda.obj Y.left) (((f m).left.app ⟨op b.S⟩).toFunctor.obj b.x))
            (Classical.choice (isSpecOfField_subsingleton hL).2) =
          (show b.S ⟶ Y.left from
            pt (yoneda.obj Y.left) (((f m).left.app ⟨op b.S⟩).toFunctor.obj b.x))
            (j (Classical.choice (isSpecOfField_subsingleton hL).2)) from rfl] at hptL
      haveI : Subsingleton a.S := (isSpecOfField_subsingleton a.isSpecOfField).1
      haveI : Subsingleton b.S := (isSpecOfField_subsingleton b.isSpecOfField).1
      rw [Subsingleton.elim (i (Classical.choice (isSpecOfField_subsingleton hL).2))
        (Classical.choice (isSpecOfField_subsingleton a.isSpecOfField).2),
        Subsingleton.elim (j (Classical.choice (isSpecOfField_subsingleton hL).2))
        (Classical.choice (isSpecOfField_subsingleton b.isSpecOfField).2)] at hptL
      exact hptL
    have hy_eq : ∀ {a b : StackFieldPoint G.X.toSchPseudofunctor},
        StackPoints.mk a = StackPoints.mk b → ypt a = ypt b := by
      intro a b h
      rw [StackPoints.mk_eq_mk] at h
      induction h with
      | rel a b hab => exact hy_rel hab
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    let ξp : ∀ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) G.X),
        G.X.toSchPseudofunctor.obj ⟨op U⟩ := fun U p =>
      (p.app ⟨op U⟩).toFunctor.obj (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    let φp : ∀ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) G.X),
        U ⟶ Y.left := fun U p =>
      (pt (yoneda.obj Y.left) (((f m).left.app ⟨op U⟩).toFunctor.obj (ξp U p)) :
        U ⟶ Y.left)
    let Uset : ∀ {F : Over S} (iF : F ⟶ Y), Set (StackPoints G.X) := fun {F} iF =>
      {s | ∃ a : StackFieldPoint G.X.toSchPseudofunctor, StackPoints.mk a = s ∧
        ypt a ∈ Set.range iF.left}
    have hchar : ∀ {F : Over S} (iF : F ⟶ Y) (U : Scheme.{0})
        (p : StackInGroupoids.Hom (schemeStack U) G.X) (u : U),
        StackPoints.ofScheme p u ∈ Uset iF ↔ φp U p u ∈ Set.range iF.left := by
      intro F iF U p u
      let a' : StackFieldPoint G.X.toSchPseudofunctor :=
        ⟨Spec (U.residueField u), ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (G.X.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
            (ξp U p)⟩
      have ha' : StackPoints.mk a' = StackPoints.ofScheme p u := by
        rw [StackPoints.ofScheme_eq_ofObj]
        rfl
      have hy' : ypt a' = φp U p u := by
        have h1 := pt_pull_yoneda (f m).left (U.fromSpecResidueField u) (ξp U p)
        have h2 := congrArg (fun φ : Spec (U.residueField u) ⟶ Y.left =>
          φ (Classical.choice (isSpecOfField_subsingleton a'.isSpecOfField).2)) h1
        rw [show (U.fromSpecResidueField u ≫
            pt (yoneda.obj Y.left) (((f m).left.app ⟨op U⟩).toFunctor.obj (ξp U p)))
            (Classical.choice (isSpecOfField_subsingleton a'.isSpecOfField).2) =
          (show U ⟶ Y.left from
            pt (yoneda.obj Y.left) (((f m).left.app ⟨op U⟩).toFunctor.obj (ξp U p)))
            (U.fromSpecResidueField u
              (Classical.choice (isSpecOfField_subsingleton a'.isSpecOfField).2)) from rfl,
          Scheme.fromSpecResidueField_apply] at h2
        exact h2
      constructor
      · rintro ⟨a, ha, hya⟩
        rw [← hy', ← hy_eq (ha.trans ha'.symm)]
        exact hya
      · intro h
        exact ⟨a', ha', by rw [hy']; exact h⟩
    have hclosed : ∀ {F : Over S} (iF : F ⟶ Y) [IsClosedImmersion iF.left],
        IsClosed (Uset iF) := by
      intro F iF instF
      rw [← isOpen_compl_iff, StackPoints.isOpen_iff_ofScheme]
      intro U p
      have hpre : (StackPoints.ofScheme p) ⁻¹' (Uset iF)ᶜ =
          ((φp U p) ⁻¹' Set.range iF.left)ᶜ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_compl_iff, hchar iF U p u]
      rw [hpre]
      exact (iF.left.isClosedEmbedding.isClosed_range.preimage
        (Scheme.Hom.continuous (φp U p))).isOpen_compl
    have hupoint : ∀ (q : S ⟶ Aat.U), q ≫ G.atlasStr Aat = 𝟙 S →
        ∃ u : ↥(complexAlgebraicSpaceRealization.obj M),
          (ev m u).left = q ≫ φp Aat.U Aat.map := by
      intro q hq
      let tq := (G.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (ξp Aat.U Aat.map)
      have hstr : G.str tq = 𝟙 S := by
        have h1 := pt_pull_yoneda G.toBase q (ξp Aat.U Aat.map)
        rw [show pt (yoneda.obj S) ((G.toBase.app ⟨op Aat.U⟩).toFunctor.obj
          (ξp Aat.U Aat.map)) = G.atlasStr Aat from rfl] at h1
        exact h1.trans hq
      obtain ⟨u, hu0⟩ := coarseModuliFactorOver_ev_pt hG π hc tq
        (by rw [hπpt tq, hstr])
      have hu := hu0 Y (f m)
      refine ⟨u, ?_⟩
      have h2 : (ev m u).left =
          pt (yoneda.obj Y.left) (((f m).left.app ⟨op S⟩).toFunctor.obj tq) := hu.symm
      rw [h2]
      exact pt_pull_yoneda (f m).left q (ξp Aat.U Aat.map)
    have hund : ∀ (w : Aat.U) (q : S ⟶ Aat.U), q ≫ G.atlasStr Aat = 𝟙 S →
        q (IsLocalRing.closedPoint ℂ) = w →
        ∀ u : ↥(complexAlgebraicSpaceRealization.obj M),
        (ev m u).left = q ≫ φp Aat.U Aat.map →
        (ev m u).underlying = φp Aat.U Aat.map w := by
      intro w q hq hqw u hu
      rw [show (ev m u).underlying = (ev m u).left (IsLocalRing.closedPoint ℂ) from
        AlgebraicGeometry.SpecToEquivOfLocalRing_apply_fst _ _ _, hu]
      exact congrArg (⇑(φp Aat.U Aat.map)) hqw
    have hφatlas : ∀ a : Aat.U, φp Aat.U Aat.map a ∈ Set.range i₁.left ∨
        φp Aat.U Aat.map a ∈ Set.range i₂.left := by
      have hclosedW : IsClosed (φp Aat.U Aat.map ⁻¹'
          (Set.range i₁.left ∪ Set.range i₂.left)) :=
        (i₁.left.isClosedEmbedding.isClosed_range.union
          i₂.left.isClosedEmbedding.isClosed_range).preimage
          (Scheme.Hom.continuous (φp Aat.U Aat.map))
      have hsub : closedPoints Aat.U ⊆ φp Aat.U Aat.map ⁻¹'
          (Set.range i₁.left ∪ Set.range i₂.left) := by
        intro w hw
        obtain ⟨q, hq, hqw⟩ := hCpoint (G.atlasStr Aat) w hw
        obtain ⟨u, hu⟩ := hupoint q hq
        have hundw := hund w q hq hqw u hu
        rcases hcover u with ⟨q1, hq1⟩ | ⟨q2, hq2⟩
        · refine Or.inl ⟨q1.underlying, ?_⟩
          rw [← hundw, ← hq1]
          exact (AlgebraicGeometry.Point.underlying_map i₁ q1).symm
        · refine Or.inr ⟨q2.underlying, ?_⟩
          rw [← hundw, ← hq2]
          exact (AlgebraicGeometry.Point.underlying_map i₂ q2).symm
      intro a
      have ha : a ∈ φp Aat.U Aat.map ⁻¹' (Set.range i₁.left ∪ Set.range i₂.left) := by
        apply closure_minimal hsub hclosedW
        rw [closure_closedPoints]
        exact Set.mem_univ a
      exact ha
    have hdisjU : Disjoint (Uset i₁) (Uset i₂) := by
      rw [Set.disjoint_left]
      rintro s hs1 hs2
      obtain ⟨-, -, hsurj⟩ := points_atlas_and_space_agreement.2 Aat
      obtain ⟨a, ha⟩ := hsurj s
      change StackPoints.ofScheme Aat.map a = s at ha
      rw [← ha, hchar i₁] at hs1
      rw [← ha, hchar i₂] at hs2
      have hclosedW : IsClosed (φp Aat.U Aat.map ⁻¹'
          (Set.range i₁.left ∩ Set.range i₂.left)) :=
        (i₁.left.isClosedEmbedding.isClosed_range.inter
          i₂.left.isClosedEmbedding.isClosed_range).preimage
          (Scheme.Hom.continuous (φp Aat.U Aat.map))
      obtain ⟨w, hwW, hw⟩ := nonempty_inter_closedPoints
        (⟨a, hs1, hs2⟩ : (φp Aat.U Aat.map ⁻¹'
          (Set.range i₁.left ∩ Set.range i₂.left)).Nonempty) hclosedW.isLocallyClosed
      obtain ⟨q, hq, hqw⟩ := hCpoint (G.atlasStr Aat) w hw
      obtain ⟨u, hu⟩ := hupoint q hq
      have hundw := hund w q hq hqw u hu
      have hev1 : ev m u ∈ Set.range (AlgebraicGeometry.Point.map i₁) := by
        rw [AlgebraicGeometry.ComplexPoint.range_map_of_closedImmersion i₁]
        show (ev m u).underlying ∈ Set.range i₁.left
        rw [hundw]
        exact hwW.1
      have hev2 : ev m u ∈ Set.range (AlgebraicGeometry.Point.map i₂) := by
        rw [AlgebraicGeometry.ComplexPoint.range_map_of_closedImmersion i₂]
        show (ev m u).underlying ∈ Set.range i₂.left
        rw [hundw]
        exact hwW.2
      obtain ⟨q1, hq1⟩ := hev1
      obtain ⟨q2, hq2⟩ := hev2
      exact hdisj q1 q2 (hq1.trans hq2.symm)
    have hcoverU : Uset i₁ ∪ Uset i₂ = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro s
      obtain ⟨-, -, hsurj⟩ := points_atlas_and_space_agreement.2 Aat
      obtain ⟨a, ha⟩ := hsurj s
      change StackPoints.ofScheme Aat.map a = s at ha
      rw [← ha]
      rcases hφatlas a with h1 | h2
      · exact Or.inl ((hchar i₁ _ _ _).mpr h1)
      · exact Or.inr ((hchar i₂ _ _ _).mpr h2)
    have hclopen : IsClopen (Uset i₁) := by
      have hcompl : (Uset i₁)ᶜ = Uset i₂ := by
        ext s
        simp only [Set.mem_compl_iff]
        constructor
        · intro hs1
          have hs : s ∈ Uset i₁ ∪ Uset i₂ := by
            rw [hcoverU]
            exact Set.mem_univ s
          rcases hs with h | h
          · exact absurd h hs1
          · exact h
        · intro hs2 hs1
          exact Set.disjoint_left.mp hdisjU hs1 hs2
      refine ⟨hclosed i₁, ?_⟩
      have hopen2 : IsOpen (Uset i₂)ᶜ := (hclosed i₂).isOpen_compl
      rwa [← hcompl, compl_compl] at hopen2
    have hfact : ∀ {F : Over S} (iF : F ⟶ Y) [IsClosedImmersion iF.left]
        (u : ↥(complexAlgebraicSpaceRealization.obj M))
        (t : G.X.toSchPseudofunctor.obj ⟨op S⟩),
        pt (yoneda.obj Y.left) (((f m).left.app ⟨op S⟩).toFunctor.obj t) =
          (ev m u).left →
        StackPoints.mk ⟨S, IsSpecOfField.ofSpec (CommRingCat.of ℂ) (Field.toIsField ℂ),
          t⟩ ∈ Uset iF →
        ∃ q, Point.map iF q = ev m u := by
      intro F iF instF u t ht hmem
      obtain ⟨a, ha, hya⟩ := hmem
      have hyt : ypt ⟨S, IsSpecOfField.ofSpec (CommRingCat.of ℂ) (Field.toIsField ℂ),
          t⟩ = (ev m u).underlying := by
        have h1 : (ev m u).underlying = (ev m u).left (IsLocalRing.closedPoint ℂ) :=
          AlgebraicGeometry.SpecToEquivOfLocalRing_apply_fst _ _ _
        rw [h1, ← ht]
        show (show S ⟶ Y.left from
            pt (yoneda.obj Y.left) (((f m).left.app ⟨op S⟩).toFunctor.obj t))
            (Classical.choice (isSpecOfField_subsingleton
              (IsSpecOfField.ofSpec (CommRingCat.of ℂ) (Field.toIsField ℂ))).2) =
          (show S ⟶ Y.left from
            pt (yoneda.obj Y.left) (((f m).left.app ⟨op S⟩).toFunctor.obj t))
            (IsLocalRing.closedPoint ℂ)
        rw [Subsingleton.elim (Classical.choice (isSpecOfField_subsingleton
          (IsSpecOfField.ofSpec (CommRingCat.of ℂ) (Field.toIsField ℂ))).2)
          (IsLocalRing.closedPoint ℂ)]
      have hrange : (ev m u).underlying ∈ Set.range iF.left := by
        rw [← (hy_eq ha).trans hyt]
        exact hya
      have hevrange : ev m u ∈ Set.range (AlgebraicGeometry.Point.map iF) := by
        rw [AlgebraicGeometry.ComplexPoint.range_map_of_closedImmersion iF]
        exact hrange
      exact hevrange
    rcases isClopen_iff.mp hclopen with hempty | huniv
    · right
      intro u
      obtain ⟨t, ht⟩ := coarseModuliFactorOver_lift_ev hG π hc Y f u
      refine hfact i₂ u t (ht m) ?_
      obtain ⟨-, -, hsurj⟩ := points_atlas_and_space_agreement.2 Aat
      obtain ⟨a, ha⟩ := hsurj (StackPoints.mk
        ⟨S, IsSpecOfField.ofSpec (CommRingCat.of ℂ) (Field.toIsField ℂ), t⟩)
      change StackPoints.ofScheme Aat.map a = _ at ha
      rw [← ha]
      rcases hφatlas a with h1 | h2
      · exfalso
        have hmem1 : StackPoints.ofScheme Aat.map a ∈ Uset i₁ :=
          (hchar i₁ _ _ _).mpr h1
        rw [ha, hempty] at hmem1
        exact hmem1
      · exact (hchar i₂ _ _ _).mpr h2
    · left
      intro u
      obtain ⟨t, ht⟩ := coarseModuliFactorOver_lift_ev hG π hc Y f u
      refine hfact i₁ u t (ht m) ?_
      rw [huniv]
      exact Set.mem_univ _
  refine ⟨h1, h2, ?_⟩
  intro m F₁ F₂ i₁ i₂ inst1 inst2 hdisj hcover
  exact h3 m F₁ F₂ i₁ i₂ hdisj hcover

end HodgeAtoms
