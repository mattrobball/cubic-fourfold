module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.RCLike.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Ring
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Data.FunLike.Fintype
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import TauCeti.CategoryTheory.Sites.GlobalSections
import TauCeti.GroupTheory.Finiteness

/-! # The equalizer of two algebraic-space coarsenings carries `w`

Under the hypotheses of `well_nigh_affine_coarse_among_spaces_unique`, let `d₁ d₂ : U ⟶ A` be
two morphisms of algebraic spaces whose composites with `w` are each related by a modification
to `h`, and suppose `q` is surjective. Then there are a scheme `E`, a monomorphism of schemes
`ι : E ⟶ U` that is surjective and universally closed, and a morphism of stacks `w' : W ⟶ h_E`
such that (i) `w'` followed by the stack map of `ι` is related by a modification to `w`, i.e.
`w` factors through `E`, and (ii) the two composites `ι` followed by `d₁` and by `d₂`
(as morphisms of algebraic spaces) are equal. Here `E` is the equalizer of `d₁` and `d₂`:
its `T`-points are the sections of `U` on which `d₁` and `d₂` agree; it is a scheme because it
is the pullback of the diagonal of `A`, a monomorphism representable by schemes; `ι` is
surjective because every point of `U` is in the image of `q` and on `q`'s image the two maps
agree (from the pointwise content of the modifications); `ι` is universally closed because `q`
is (integral, hence universally closed), factors through `ι`, and `V ⟶ E ⟶ U` is surjective;
and the agreement of `d₁` and `d₂` after `ι` is the defining property of the equalizer.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The equalizer of two algebraic-space coarsenings carries `w` as a stack over an affine
target candidate. -/
@[blueprint "well_nigh_affine_coarse_spaces_equalizer_factorization"]
theorem wellNighAffine_coarse_spaces_equalizer_factorization (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun X T (g : X ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ X) (p : Z ⟶ T),
          e.hom ≫ g = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (d₁ d₂ : AlgSpace.ofScheme.obj U ⟶ A)
    (hd₁ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₁.hom)) h))
    (hd₂ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₂.hom)) h))
    (hpt : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      pt A.obj ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) =
        d₁.hom.app (Opposite.op T)
          (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) ∧
      pt A.obj ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) =
        d₂.hom.app (Opposite.op T)
          (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)))
    (hqSurj : Surjective q) :
    ∃ (E : Scheme.{u}) (ι : E ⟶ U) (w' : StackInGroupoids.Hom W (schemeStack E)),
      CategoryTheory.Mono ι ∧
      Surjective ι ∧
      UniversallyClosed ι ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (w'.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι))) w) ∧
      (AlgSpace.ofScheme.map ι ≫ d₁ = AlgSpace.ofScheme.map ι ≫ d₂) := by
  classical
  have hA : IsAlgebraicSpace A.obj := A.2
  have hdiag : yoneda.relativelyRepresentable (Limits.diag A.obj) :=
    representableDiagonal_iff_diag.mp hA.representableDiagonal
  let d : yoneda.obj U ⟶ A.obj ⨯ A.obj := Limits.prod.lift d₁.hom d₂.hom
  let E := hdiag.pullback d
  let ι := hdiag.snd d
  have hPB : IsPullback (hdiag.fst d) (yoneda.map ι) (Limits.diag A.obj) d :=
    hdiag.isPullback d
  have hptEq : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      d₁.hom.app (Opposite.op T)
          (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
        d₂.hom.app (Opposite.op T)
          (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) := by
    intro T x
    exact (hpt T x).1.symm.trans (hpt T x).2
  have hStack : ∃ w' : StackInGroupoids.Hom W (schemeStack E),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (w'.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι))) w) := by
    have compatible (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : W.toSchPseudofunctor.obj V) :
        CategoryTheory.yonedaEquiv.symm (pt A.obj ((h.app V).toFunctor.obj x)) ≫
            Limits.diag A.obj =
          yoneda.map (pt (yoneda.obj U) ((w.app V).toFunctor.obj x)) ≫ d := by
      let a := pt A.obj ((h.app V).toFunctor.obj x)
      let b := pt (yoneda.obj U) ((w.app V).toFunctor.obj x)
      have hYon : CategoryTheory.yonedaEquiv.symm b = yoneda.map b := by
        apply CategoryTheory.yonedaEquiv.injective
        simp only [Equiv.apply_symm_apply, CategoryTheory.yonedaEquiv_yoneda_map]
      have h₁ : CategoryTheory.yonedaEquiv.symm a = yoneda.map b ≫ d₁.hom := by
        calc
          CategoryTheory.yonedaEquiv.symm a =
              CategoryTheory.yonedaEquiv.symm (d₁.hom.app V.as b) :=
            congrArg CategoryTheory.yonedaEquiv.symm (hpt V.as.unop x).1
          _ = CategoryTheory.yonedaEquiv.symm b ≫ d₁.hom :=
            (CategoryTheory.yonedaEquiv_symm_naturality_right V.as.unop d₁.hom b).symm
          _ = yoneda.map b ≫ d₁.hom :=
            congrArg (fun f => f ≫ d₁.hom) hYon
      have h₂ : CategoryTheory.yonedaEquiv.symm a = yoneda.map b ≫ d₂.hom := by
        calc
          CategoryTheory.yonedaEquiv.symm a =
              CategoryTheory.yonedaEquiv.symm (d₂.hom.app V.as b) :=
            congrArg CategoryTheory.yonedaEquiv.symm (hpt V.as.unop x).2
          _ = CategoryTheory.yonedaEquiv.symm b ≫ d₂.hom :=
            (CategoryTheory.yonedaEquiv_symm_naturality_right V.as.unop d₂.hom b).symm
          _ = yoneda.map b ≫ d₂.hom :=
            congrArg (fun f => f ≫ d₂.hom) hYon
      have hd_fst : d ≫ Limits.prod.fst = d₁.hom := by
        dsimp [d]
        exact Limits.prod.lift_fst _ _
      have hd_snd : d ≫ Limits.prod.snd = d₂.hom := by
        dsimp [d]
        exact Limits.prod.lift_snd _ _
      apply Limits.prod.hom_ext
      · calc
          (CategoryTheory.yonedaEquiv.symm a ≫ Limits.diag A.obj) ≫ Limits.prod.fst =
              CategoryTheory.yonedaEquiv.symm a := by simp [Category.assoc, Limits.diag]
          _ = yoneda.map b ≫ d₁.hom := h₁
          _ = (yoneda.map b ≫ d) ≫ Limits.prod.fst := by
            rw [Category.assoc, hd_fst]
      · calc
          (CategoryTheory.yonedaEquiv.symm a ≫ Limits.diag A.obj) ≫ Limits.prod.snd =
              CategoryTheory.yonedaEquiv.symm a := by simp [Category.assoc, Limits.diag]
          _ = yoneda.map b ≫ d₂.hom := h₂
          _ = (yoneda.map b ≫ d) ≫ Limits.prod.snd := by
            rw [Category.assoc, hd_snd]
    let liftPoint (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : W.toSchPseudofunctor.obj V) :
        yoneda.obj V.as.unop ⟶ yoneda.obj E :=
      hPB.lift
        (CategoryTheory.yonedaEquiv.symm (pt A.obj ((h.app V).toFunctor.obj x)))
        (yoneda.map (pt (yoneda.obj U) ((w.app V).toFunctor.obj x)))
        (compatible V x)
    let point (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : W.toSchPseudofunctor.obj V) : V.as.unop ⟶ E :=
      CategoryTheory.Yoneda.fullyFaithful.preimage (liftPoint V x)
    have point_map (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : W.toSchPseudofunctor.obj V) :
        yoneda.map (point V x) = liftPoint V x :=
      CategoryTheory.Yoneda.fullyFaithful.map_preimage (liftPoint V x)
    let w' : StackInGroupoids.Hom W (schemeStack E) :=
      HodgeAtoms.schemeStackHomOfPoints point
        (by
          intro V x y k
          apply CategoryTheory.Yoneda.fullyFaithful.map_injective
          rw [point_map, point_map]
          apply hPB.hom_ext
          · dsimp [liftPoint]
            rw [hPB.lift_fst, hPB.lift_fst]
            exact congrArg CategoryTheory.yonedaEquiv.symm
              (Discrete.eq_of_hom ((h.app V).toFunctor.map k))
          · dsimp [liftPoint]
            rw [hPB.lift_snd, hPB.lift_snd]
            exact congrArg yoneda.map
              (Discrete.eq_of_hom ((w.app V).toFunctor.map k)))
        (by
          intro V Z v x
          have hA :
              pt A.obj ((h.app Z).toFunctor.obj
                ((W.toSchPseudofunctor.map v).toFunctor.obj x)) =
              A.obj.map v.as.unop.op (pt A.obj ((h.app V).toFunctor.obj x)) := by
            have hNat := Discrete.eq_of_hom ((h.naturality v).hom.toNatTrans.app x)
            change pt A.obj ((h.app Z).toFunctor.obj
                ((W.toSchPseudofunctor.map v).toFunctor.obj x)) =
              A.obj.map v.as.unop.op (pt A.obj ((h.app V).toFunctor.obj x)) at hNat
            exact hNat
          have hU :
              pt (yoneda.obj U) ((w.app Z).toFunctor.obj
                ((W.toSchPseudofunctor.map v).toFunctor.obj x)) =
              v.as.unop ≫ pt (yoneda.obj U) ((w.app V).toFunctor.obj x) :=
            Discrete.eq_of_hom ((w.naturality v).hom.toNatTrans.app x)
          apply CategoryTheory.Yoneda.fullyFaithful.map_injective
          simp only [Functor.map_comp, point_map]
          apply hPB.hom_ext
          · dsimp [liftPoint]
            rw [Category.assoc, hPB.lift_fst, hPB.lift_fst]
            apply CategoryTheory.yonedaEquiv.injective
            rw [← CategoryTheory.yonedaEquiv_naturality]
            simpa using hA
          · dsimp [liftPoint]
            rw [Category.assoc, hPB.lift_snd, hPB.lift_snd]
            simpa only [Functor.map_comp] using congrArg yoneda.map hU)
    refine ⟨w', ?_⟩
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    change point ⟨Opposite.op T⟩ x ≫ ι =
      pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)
    have hproj := hPB.lift_snd
      (CategoryTheory.yonedaEquiv.symm
        (pt A.obj ((h.app ⟨Opposite.op T⟩).toFunctor.obj x)))
      (yoneda.map (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)))
      (compatible ⟨Opposite.op T⟩ x)
    apply CategoryTheory.Yoneda.fullyFaithful.map_injective
    simpa [point_map, liftPoint, Functor.map_comp] using hproj
  have hMono : CategoryTheory.Mono ι := by
    apply Functor.mono_of_mono_map yoneda
    exact hPB.mono_snd_of_mono (by infer_instance)
  have hEqd : AlgSpace.ofScheme.map ι ≫ d₁ = AlgSpace.ofScheme.map ι ≫ d₂ := by
    apply Functor.map_injective AlgSpace.toPresheaf
    change yoneda.map ι ≫ d₁.hom = yoneda.map ι ≫ d₂.hom
    have hpair_fst : d ≫ Limits.prod.fst = d₁.hom := by
      change Limits.prod.lift d₁.hom d₂.hom ≫ Limits.prod.fst = d₁.hom
      exact Limits.prod.lift_fst _ _
    have hpair_snd : d ≫ Limits.prod.snd = d₂.hom := by
      change Limits.prod.lift d₁.hom d₂.hom ≫ Limits.prod.snd = d₂.hom
      exact Limits.prod.lift_snd _ _
    have hfst' : hdiag.fst d = yoneda.map ι ≫ d₁.hom := by
      calc
        hdiag.fst d = (hdiag.fst d ≫ Limits.diag A.obj) ≫ Limits.prod.fst := by
          symm
          calc
            (hdiag.fst d ≫ Limits.diag A.obj) ≫ Limits.prod.fst =
                hdiag.fst d ≫ (Limits.diag A.obj ≫ Limits.prod.fst) := Category.assoc _ _ _
            _ = hdiag.fst d := by
              simp only [Limits.diag, Limits.prod.lift_fst, Category.comp_id]
        _ = (yoneda.map ι ≫ d) ≫ Limits.prod.fst := by rw [hPB.w]
        _ = yoneda.map ι ≫ (d ≫ Limits.prod.fst) := Category.assoc _ _ _
        _ = yoneda.map ι ≫ d₁.hom := by rw [hpair_fst]
    have hsnd' : hdiag.fst d = yoneda.map ι ≫ d₂.hom := by
      calc
        hdiag.fst d = (hdiag.fst d ≫ Limits.diag A.obj) ≫ Limits.prod.snd := by
          symm
          calc
            (hdiag.fst d ≫ Limits.diag A.obj) ≫ Limits.prod.snd =
                hdiag.fst d ≫ (Limits.diag A.obj ≫ Limits.prod.snd) := Category.assoc _ _ _
            _ = hdiag.fst d := by
              simp only [Limits.diag, Limits.prod.lift_snd, Category.comp_id]
        _ = (yoneda.map ι ≫ d) ≫ Limits.prod.snd := by rw [hPB.w]
        _ = yoneda.map ι ≫ (d ≫ Limits.prod.snd) := Category.assoc _ _ _
        _ = yoneda.map ι ≫ d₂.hom := by rw [hpair_snd]
    calc
      yoneda.map ι ≫ d₁.hom = hdiag.fst d := hfst'.symm
      _ = yoneda.map ι ≫ d₂.hom := hsnd'
  have hmod' := (HodgeAtoms.Stack.modification_pointwise_iff).mp hmod
  have hqEq : yoneda.map q ≫ d₁.hom = yoneda.map q ≫ d₂.hom := by
    ext T x
    let xV := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) T |>.symm x
    have hptx := hpt T.unop ((v.app ⟨T⟩).toFunctor.obj xV)
    obtain ⟨h₁, h₂⟩ := hptx
    have hqpt : pt (yoneda.obj U)
        ((w.app ⟨T⟩).toFunctor.obj ((v.app ⟨T⟩).toFunctor.obj xV)) =
        (yoneda.map q).app T x := by
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) T
          ((w.app ⟨T⟩).toFunctor.obj ((v.app ⟨T⟩).toFunctor.obj xV)) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) T xV ≫ q
      have hx := hmod' T.unop xV
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) T
          ((w.app ⟨T⟩).toFunctor.obj ((v.app ⟨T⟩).toFunctor.obj xV)) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) T xV ≫ q at hx
      exact hx
    rw [hqpt] at h₁ h₂
    exact h₁.symm.trans h₂
  let a : yoneda.obj V ⟶ A.obj := yoneda.map q ≫ d₁.hom
  let b : yoneda.obj V ⟶ yoneda.obj U := yoneda.map q
  have hpair_fst : d ≫ Limits.prod.fst = d₁.hom := by
    change Limits.prod.lift d₁.hom d₂.hom ≫ Limits.prod.fst = d₁.hom
    exact Limits.prod.lift_fst _ _
  have hpair_snd : d ≫ Limits.prod.snd = d₂.hom := by
    change Limits.prod.lift d₁.hom d₂.hom ≫ Limits.prod.snd = d₂.hom
    exact Limits.prod.lift_snd _ _
  have hcomm : a ≫ Limits.diag A.obj = b ≫ d := by
    apply Limits.prod.hom_ext
    · calc
        (a ≫ Limits.diag A.obj) ≫ Limits.prod.fst = a := by
          simp only [Category.assoc, Limits.diag, Limits.prod.lift_fst, Category.comp_id]
        _ = (b ≫ d) ≫ Limits.prod.fst := by
          rw [Category.assoc, hpair_fst]
    · calc
        (a ≫ Limits.diag A.obj) ≫ Limits.prod.snd = a := by
          simp only [Category.assoc, Limits.diag, Limits.prod.lift_snd, Category.comp_id]
        _ = (b ≫ d) ≫ Limits.prod.snd := by
          rw [Category.assoc, hpair_snd]
          simpa [a, b] using hqEq
  let qLift : yoneda.obj V ⟶ yoneda.obj E := hPB.lift a b hcomm
  let qE : V ⟶ E := CategoryTheory.Yoneda.fullyFaithful.preimage qLift
  have hqFact : qE ≫ ι = q := by
    apply Functor.map_injective yoneda
    change yoneda.map qE ≫ yoneda.map ι = yoneda.map q
    rw [show yoneda.map qE = qLift from CategoryTheory.Yoneda.fullyFaithful.map_preimage qLift]
    exact hPB.lift_snd a b hcomm
  have hSurj : Surjective ι := by
    letI : Surjective (qE ≫ ι) := by simpa [hqFact] using hqSurj
    exact AlgebraicGeometry.Surjective.of_comp qE ι
  have hClosed : UniversallyClosed ι := by
    letI : IsIntegralHom q := hq
    have hqUC : UniversallyClosed q := inferInstance
    letI : UniversallyClosed (qE ≫ ι) := by simpa [hqFact] using hqUC
    letI : Surjective qE := by
      refine ⟨?_⟩
      intro e
      obtain ⟨v₀, hv₀⟩ := hqSurj.surj (ι e)
      refine ⟨v₀, ?_⟩
      letI : Mono ι := hMono
      apply Scheme.Hom.injective ι
      calc
        ι (qE v₀) = (qE ≫ ι) v₀ := rfl
        _ = q v₀ := congrArg (fun f : V ⟶ U => f v₀) hqFact
        _ = ι e := hv₀
    exact AlgebraicGeometry.UniversallyClosed.of_comp_surjective qE ι
  obtain ⟨w', hFact⟩ := hStack
  exact ⟨E, ι, w', hMono, hSurj, hClosed, hFact, hEqd⟩

end HodgeAtoms.Stack
