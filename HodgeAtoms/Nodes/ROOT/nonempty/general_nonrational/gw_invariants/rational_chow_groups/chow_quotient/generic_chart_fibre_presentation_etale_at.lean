module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Limits
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_modification
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_swap_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_coarse_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.CancellationAt
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A scheme presenting the fibre product of `a` and `r` maps to
`S = U ×_A Spec F` étale at a lift of every point of `S`, and the two
composites to `Y` become isomorphic after precomposition with any morphism
to that scheme. The scheme is an étale presentation of the representing
algebraic space of the 2-fibre product of `a` with `r`; its map to `S` is
étale at a chosen lift by the stalk criterion, using that the two stack
points agree and that the second projection of `S` is étale everywhere. -/
@[blueprint "generic_chart_fibre_presentation_etale_at"]
theorem genericChartFibre_presentationEtaleAt {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X) (U A : Scheme.{u}) (s : U ⟶ A)
    (a : StackInGroupoids.Hom (schemeStack U) Y.W.toStack)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (j : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X Y).1.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hdj : DenseRange (Points.map j))
    (hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s ≫ j))))
    (hU : AlgebraicGeometry.IsReduced U) (hA : AlgebraicGeometry.IsIntegral A) (hds : IsDominant s)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack)
    (hgen : closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} = Set.univ)
    (φ : Spec (CommRingCat.of F) ⟶ A)
    (hφ : φ (IsLocalRing.closedPoint F) = genericPoint A)
    (hφmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (r.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ j))))
    (hpoints : ∀ x : (Limits.pullback s φ : Scheme.{u}),
      StackPoints.ofScheme
          ((HodgeAtoms.schemeStackMap (Limits.pullback.fst s φ)).vcomp a) x =
        StackPoints.ofScheme
          ((HodgeAtoms.schemeStackMap (Limits.pullback.snd s φ)).vcomp r) x)
    (hEtSnd : ∀ x : (Limits.pullback s φ : Scheme.{u}),
      Stacks.AlgebraicGeometry.EtaleAt (Limits.pullback.snd s φ) x) :
    ∃ (W : Scheme.{u}) (v : W ⟶ (Limits.pullback s φ : Scheme.{u})),
      (∀ x : (Limits.pullback s φ : Scheme.{u}), ∃ w : W, v w = x ∧ Stacks.AlgebraicGeometry.EtaleAt v w) ∧
      ∀ (V : Scheme.{u}) (ι : V ⟶ W),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.schemeStackMap ((ι ≫ v) ≫ Limits.pullback.fst s φ)).vcomp a)
          ((HodgeAtoms.schemeStackMap ((ι ≫ v) ≫ Limits.pullback.snd s φ)).vcomp r)) := by
  classical
  -- The 2-fibre product of `a` with `r`, represented by an algebraic space `O.space`,
  -- with an étale presentation `π`; `b₁` is the (étale) projection to `Spec F`.
  obtain ⟨O, π, hb₁⟩ := ha.2.2 (Spec (CommRingCat.of F)) r
  let b₁ : π.U ⟶ Spec (CommRingCat.of F) := yoneda.preimage (π.a ≫ O.toBase)
  have hb₁' : Etale b₁ := hb₁
  have hb₁_eq : yoneda.map b₁ = π.a ≫ O.toBase := yoneda.map_preimage _
  -- The swapped representation `O' : SpaceRep r a` on the same algebraic space.
  let swapFunctor : ∀ (b₀ : Scheme.{u}ᵒᵖ),
      Limits.CategoricalPullback (a.app ⟨b₀⟩).toFunctor (r.app ⟨b₀⟩).toFunctor ⥤
        Limits.CategoricalPullback (r.app ⟨b₀⟩).toFunctor (a.app ⟨b₀⟩).toFunctor := fun b₀ =>
    ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} a r).app ⟨b₀⟩).toFunctor
  have swapIsEquiv : ∀ (b₀ : Scheme.{u}ᵒᵖ), (swapFunctor b₀).IsEquivalence := fun b₀ =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} a r ⟨b₀⟩
  have swapNat : ∀ {b₀ b₁' : Scheme.{u}ᵒᵖ} (u : b₀ ⟶ b₁'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a r u ⋙ swapFunctor b₁' ≅
        swapFunctor b₀ ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r a u :=
    fun {b₀ b₁'} u => (pointedEtaleChartRefinementSwapNaturality a r u).choose
  let O' : SpaceRep r a :=
    { space := O.space
      isAlgebraicSpace := O.isAlgebraicSpace
      equiv := fun b₀ => O.equiv b₀ ⋙ swapFunctor b₀
      isEquivalence := fun b₀ =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ (O.equiv b₀) (swapFunctor b₀)
          (O.isEquivalence b₀) (swapIsEquiv b₀)
      naturality := fun {b₀ b₁'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (O.naturality u) (swapFunctor b₁') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (O.equiv b₀) (swapNat u) ≪≫
          (Functor.associator _ _ _).symm }
  let a₁ : π.U ⟶ U := yoneda.preimage (π.a ≫ O'.toBase)
  have ha₁_eq : yoneda.map a₁ = π.a ≫ O'.toBase := yoneda.map_preimage _
  have hsrc : O'.toBase = O.toSource := rfl
  -- The two coarse factorisations agree on `O.space`, giving `v : π.U ⟶ S`.
  have hcoarse : O.toSource ≫ yoneda.map s = O.toBase ≫ yoneda.map φ :=
    genericChartFibre_coarseAgreement Y U A s a j hj hco (Spec (CommRingCat.of F)) r φ
      hφmod O
  have hab : a₁ ≫ s = b₁ ≫ φ := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, ha₁_eq, hb₁_eq]
    simp only [Category.assoc]
    rw [hsrc]
    exact congrArg (fun η => π.a ≫ η) hcoarse
  let v : π.U ⟶ (Limits.pullback s φ : Scheme.{u}) := Limits.pullback.lift a₁ b₁ hab
  have hv_fst : v ≫ Limits.pullback.fst s φ = a₁ := Limits.pullback.lift_fst a₁ b₁ hab
  have hv_snd : v ≫ Limits.pullback.snd s φ = b₁ := Limits.pullback.lift_snd a₁ b₁ hab
  refine ⟨π.U, v, ?_, ?_⟩
  · intro x
    -- Pull the two stack objects at `x` back to the algebraic closure of `κ(x)` along the
    -- single map `i`; their coarse images there agree (both go through `j` at the same point
    -- of `A`), so they are isomorphic over `Spec (AlgebraicClosure κ(x))` by the geometric
    -- point bijection for the coarse map.
    let κx := (Limits.pullback s φ : Scheme.{u}).residueField x
    let L : Scheme.{u} := Spec (CommRingCat.of (AlgebraicClosure κx))
    let can : Spec (CommRingCat.of κx) ⟶ (Limits.pullback s φ : Scheme.{u}) :=
      (Limits.pullback s φ : Scheme.{u}).fromSpecResidueField x
    let e : L ⟶ Spec (CommRingCat.of κx) :=
      Spec.map (CommRingCat.ofHom (algebraMap κx (AlgebraicClosure κx)))
    let i : L ⟶ (Limits.pullback s φ : Scheme.{u}) := e ≫ can
    let iU : L ⟶ U := i ≫ Limits.pullback.fst s φ
    let jF : L ⟶ Spec (CommRingCat.of F) := i ≫ Limits.pullback.snd s φ
    let x₁ : Y.W.toStack.toSchPseudofunctor.obj (.mk (op L)) :=
      (a.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iU))
    let x₂ : Y.W.toStack.toSchPseudofunctor.obj (.mk (op L)) :=
      (r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk jF))
    have hgeom : IsGeometricPointBijection Y.W.toStack
        (selectedCoarseDenseAffineOpen X Y).1.left
        (selectedCoarseDenseAffineOpen X Y).2.1.left :=
      (selectedCoarseDenseAffineOpen X Y).2.2.2.2.2.2.2.1.2
    have hpt₁ : pt ((selectedCoarseDenseAffineOpen X Y).1.left.obj)
        (((selectedCoarseDenseAffineOpen X Y).2.1.left.app ⟨op L⟩).toFunctor.obj x₁) =
        j.app (op L) (iU ≫ s) := by
      have h := hom_eq ((selectedCoarseDenseAffineOpen X Y).1.left.obj)
        ((((Classical.choice hco).app ⟨op L⟩).toNatTrans).app (ULift.up (Discrete.mk iU)))
      exact h
    have hpt₂ : pt ((selectedCoarseDenseAffineOpen X Y).1.left.obj)
        (((selectedCoarseDenseAffineOpen X Y).2.1.left.app ⟨op L⟩).toFunctor.obj x₂) =
        j.app (op L) (jF ≫ φ) := by
      have h := hom_eq ((selectedCoarseDenseAffineOpen X Y).1.left.obj)
        ((((Classical.choice hφmod).app ⟨op L⟩).toNatTrans).app (ULift.up (Discrete.mk jF)))
      exact h
    have hcomp : iU ≫ s = jF ≫ φ := by
      calc iU ≫ s = i ≫ (Limits.pullback.fst s φ ≫ s) := Category.assoc ..
        _ = i ≫ (Limits.pullback.snd s φ ≫ φ) := by rw [Limits.pullback.condition]
        _ = jF ≫ φ := (Category.assoc ..).symm
    have heq : pt ((selectedCoarseDenseAffineOpen X Y).1.left.obj)
        (((selectedCoarseDenseAffineOpen X Y).2.1.left.app ⟨op L⟩).toFunctor.obj x₁) =
        pt ((selectedCoarseDenseAffineOpen X Y).1.left.obj)
        (((selectedCoarseDenseAffineOpen X Y).2.1.left.app ⟨op L⟩).toFunctor.obj x₂) := by
      rw [hpt₁, hpt₂, hcomp]
    obtain ⟨eL⟩ := hgeom.nonempty_iso_obj (AlgebraicClosure κx) heq
    -- The isomorphism gives a point `z` of `O.space` over `L`, lifted through `π` to `w`.
    let cL : Limits.CategoricalPullback (a.app ⟨op L⟩).toFunctor (r.app ⟨op L⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk iU), ULift.up (Discrete.mk jF), eL⟩
    have hOeq : (O.equiv (op L)).IsEquivalence := O.isEquivalence (op L)
    obtain ⟨z_obj, ⟨hz_iso⟩⟩ := Functor.EssSurj.mem_essImage (F := O.equiv (op L)) cL
    let z : O.space.obj (op L) := pt O.space z_obj
    have hz_iso' : (O.equiv (op L)).obj (ULift.up (Discrete.mk z)) ≅ cL := hz_iso
    have hz_F : O.toBase.app (op L) z = jF := hom_eq _ hz_iso'.hom.snd
    have hz_U : O'.toBase.app (op L) z = iU := hom_eq _ hz_iso'.hom.fst
    let g : yoneda.obj L ⟶ O.space := yonedaEquiv.symm z
    have hg_F : g ≫ O.toBase = yoneda.map jF := by
      apply yonedaEquiv.injective
      change O.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ jF
      have hg0 : g.app (op L) (𝟙 L) = z := by simp [g, yonedaEquiv]
      rw [hg0, hz_F, Category.id_comp]
    have hg_U : g ≫ O'.toBase = yoneda.map iU := by
      apply yonedaEquiv.injective
      change O'.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ iU
      have hg0 : g.app (op L) (𝟙 L) = z := by simp [g, yonedaEquiv]
      rw [hg0, hz_U, Category.id_comp]
    let hrep := π.isEtaleAtlas.relativelyRepresentable
    let P₁ : Scheme.{u} := hrep.pullback g
    let t₁ : P₁ ⟶ π.U := hrep.fst' g
    let s₁ : P₁ ⟶ L := hrep.snd g
    have hs₁ : Surjective s₁ := π.isEtaleAtlas.surjective_snd g
    have hsq₁ : IsPullback (yoneda.map t₁) (yoneda.map s₁) π.a g := hrep.isPullback' g
    have ht₁_a : t₁ ≫ a₁ = s₁ ≫ iU := by
      apply yoneda.map_injective
      rw [Functor.map_comp, ha₁_eq, ← Category.assoc, hsq₁.w, Category.assoc, hg_U,
        ← Functor.map_comp]
    have ht₁_b : t₁ ≫ b₁ = s₁ ≫ jF := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hb₁_eq, ← Category.assoc, hsq₁.w, Category.assoc, hg_F,
        ← Functor.map_comp]
    have hLpt : ∀ l : L, i l = x := by
      intro l
      have hsub : Subsingleton (Spec (CommRingCat.of κx) : Scheme.{u}) := inferInstance
      have hel : e l = IsLocalRing.closedPoint κx := Subsingleton.elim _ _
      calc i l = can (e l) := rfl
        _ = can (IsLocalRing.closedPoint κx) := by rw [hel]
        _ = x := Scheme.fromSpecResidueField_apply x _
    obtain ⟨l₀⟩ : Nonempty L := ⟨IsLocalRing.closedPoint (AlgebraicClosure κx)⟩
    obtain ⟨p₁, hp₁⟩ := hs₁.surj l₀
    have hαβ : t₁ ≫ v = s₁ ≫ i := by
      apply Limits.pullback.hom_ext
      · show (t₁ ≫ v) ≫ Limits.pullback.fst s φ = (s₁ ≫ i) ≫ Limits.pullback.fst s φ
        rw [Category.assoc, hv_fst, ht₁_a, Category.assoc]
      · show (t₁ ≫ v) ≫ Limits.pullback.snd s φ = (s₁ ≫ i) ≫ Limits.pullback.snd s φ
        rw [Category.assoc, hv_snd, ht₁_b, Category.assoc]
    have hvx : v (t₁ p₁) = x := by
      calc v (t₁ p₁) = i (s₁ p₁) := by
            rw [← Scheme.Hom.comp_apply, hαβ, Scheme.Hom.comp_apply]
        _ = i l₀ := by rw [hp₁]
        _ = x := hLpt l₀
    refine ⟨t₁ p₁, hvx, ?_⟩
    -- `v` is étale at `t₁ p₁` by cancellation: `v ≫ snd = b₁` is étale, and `snd` is étale
    -- at `x = v (t₁ p₁)`.
    apply Stacks.AlgebraicGeometry.etaleAt_of_comp_right v (Limits.pullback.snd s φ)
    · rw [hv_snd]
      exact (Stacks.AlgebraicGeometry.etale_iff_forall_etaleAt b₁).mp hb₁' _
    · have hbase : v.base (t₁ p₁) = x := hvx
      rw [hbase]
      exact hEtSnd x
  · intro V ι
    -- The modification over `W = π.U`, precomposed with `ι`.
    have hmod := pointedEtaleChartRefinementModification a r (ι ≫ a₁) (ι ≫ b₁) O O' rfl
      (fun _ _ => rfl) (yoneda.map ι ≫ π.a)
      (by rw [Category.assoc, ← hb₁_eq, ← Functor.map_comp])
      (by
        show (yoneda.map ι ≫ π.a) ≫ O'.toBase = yoneda.map (ι ≫ a₁)
        rw [Category.assoc, ← ha₁_eq, ← Functor.map_comp])
    obtain ⟨μ⟩ := hmod
    rw [show (ι ≫ v) ≫ Limits.pullback.fst s φ = ι ≫ a₁ by rw [Category.assoc, hv_fst],
      show (ι ≫ v) ≫ Limits.pullback.snd s φ = ι ≫ b₁ by rw [Category.assoc, hv_snd],
      HodgeAtoms.schemeStackMap_def, HodgeAtoms.schemeStackMap_def]
    exact ⟨μ⟩

end HodgeAtoms.Stack
