module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_classes_small.affine_quasicoherent_torsor
import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.FirstCohomology.FiberTorsor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleLiftOverPullback

/-! # Sections of a quasi-coherent short exact sequence over an affine slice

The main result of this file is that a short exact sequence of abelian sheaves on a site
whose slice over `x` is equivalent to the fppf site over an affine scheme, with quasi-coherent
kernel, induces a surjection on sections at `x`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u v

/-- A short exact sequence of abelian sheaves whose slice at `x` has a quasi-coherent
kernel and is equivalent to the fppf site over an affine scheme is surjective on sections
at `x`. -/
theorem affine_sections_surjective_of_qc_kernel
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{1}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{1})} (hS : S.ShortExact)
    (x : C) {V : Scheme.{0}} [IsAffine V] (e : Over x ≌ Over V)
    (hcov : ∀ (W : Over x) (R : Sieve W), R ∈ (J.over x) W ↔
      R.functorPushforward e.functor ∈ (Scheme.fppfTopology.over V) (e.functor.obj W))
    (M : V.Modules) [M.IsQuasicoherent]
    (α : Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M ⋙
      AddCommGrpCat.uliftFunctor.{1, 0} ≅
      e.inverse.op ⋙ (S.X₁.over x).obj) :
    Function.Surjective (S.g.hom.app (op x)) := by
  classical
  intro y
  let Fx : Sheaf J AddCommGrpCat.{1} ⥤ Sheaf (J.over x) AddCommGrpCat.{1} :=
    J.overPullback AddCommGrpCat.{1} x
  let S' : ShortComplex (Sheaf (J.over x) AddCommGrpCat.{1}) := S.map Fx
  let sec : ∀ U : (Over x)ᵒᵖ, S'.X₃.obj.obj U :=
    fun U => S.X₃.obj.map U.unop.hom.op y
  have hsec : ∀ {U V : (Over x)ᵒᵖ} (f : U ⟶ V),
      S'.X₃.obj.map f (sec U) = sec V := by
    intro U V f
    change S.X₃.obj.map f.unop.left.op (S.X₃.obj.map U.unop.hom.op y) =
      S.X₃.obj.map V.unop.hom.op y
    have hcomp : U.unop.hom.op ≫ f.unop.left.op = V.unop.hom.op := by
      rw [← op_comp]
      exact congrArg Quiver.Hom.op (Over.w f.unop)
    calc
      S.X₃.obj.map f.unop.left.op (S.X₃.obj.map U.unop.hom.op y)
          = S.X₃.obj.map (U.unop.hom.op ≫ f.unop.left.op) y := by
              rw [Functor.map_comp, ConcreteCategory.comp_apply]
      _ = S.X₃.obj.map V.unop.hom.op y := by rw [hcomp]
  let q : (Functor.const (Over x)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ S'.X₃.obj :=
    Stacks.Cohomology.Torsors.morphismOfSectionFamily S'.X₃.obj sec hsec
  let fiber : (Over x)ᵒᵖ ⥤ Type 1 := Stacks.Cohomology.Torsors.fiberPresheaf S' q
  let F : (Over V)ᵒᵖ ⥤ Type 1 := e.inverse.op ⋙ fiber
  have hinv : ∀ (U : Over V) (R : Sieve U),
      R ∈ (Scheme.fppfTopology.over V) U →
      R.functorPushforward e.inverse ∈ (J.over x) (e.inverse.obj U) := by
    intro U R hR
    rw [hcov]
    refine GrothendieckTopology.superset_covering _ ?_
      (GrothendieckTopology.pullback_stable _ (e.counitIso.hom.app U) hR)
    intro Z g hg
    refine ⟨e.inverse.obj Z, e.inverse.map (g ≫ e.counitIso.hom.app U),
      e.counitIso.inv.app Z, ?_, ?_⟩
    · exact ⟨Z, g ≫ e.counitIso.hom.app U, 𝟙 _, hg, (Category.id_comp _).symm⟩
    · simp [Equivalence.fun_inv_map]
  have : e.inverse.IsContinuous (Scheme.fppfTopology.over V) (J.over x) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreservingOfFlat (J.over x) e.inverse)
      ⟨fun hS => hinv _ _ hS⟩
  have hF : Presheaf.IsSheaf (Scheme.fppfTopology.over V) F :=
    Functor.op_comp_isSheaf_of_isSheaf e.inverse (Scheme.fppfTopology.over V) (J.over x)
      fiber (Stacks.Cohomology.Torsors.fiberPresheaf_isSheaf S' q)
  let W₀ : Over V := Over.mk (𝟙 V)
  let U₀ : Over x := e.inverse.obj W₀
  let T : Sieve U₀.left := Presheaf.imageSieve S.g.hom (q.app (op U₀) ⟨1⟩)
  have hT : T ∈ J U₀.left := by
    exact Stacks.Cohomology.Torsors.shortExact_locallySurjective S hS (op U₀.left)
      (q.app (op U₀) ⟨1⟩)
  let Rtop : Sieve U₀ := (Sieve.overEquiv U₀).symm T
  have hRtop : Rtop ∈ (J.over x) U₀ :=
    GrothendieckTopology.overEquiv_symm_mem_over J U₀ T hT
  let R : Sieve W₀ := Sieve.pullback (e.counitIso.inv.app W₀)
    (Sieve.functorPushforward e.functor Rtop)
  have hR : R ∈ (Scheme.fppfTopology.over V) W₀ :=
    GrothendieckTopology.pullback_stable (Scheme.fppfTopology.over V)
      (e.counitIso.inv.app W₀) ((hcov U₀ Rtop).1 hRtop)
  have hRsec : ∀ (Z : Over V) (g : Z ⟶ W₀), R g → Nonempty (F.obj (op Z)) := by
    intro Z g hg
    obtain ⟨X, f, h, hf, -⟩ := hg
    have hTf : T f.left := (Sieve.overEquiv_symm_iff T f).1 hf
    change ∃ t : S.X₂.obj.obj (op X.left),
      S.g.hom.app (op X.left) t =
        S.X₃.obj.map f.left.op (q.app (op U₀) ⟨1⟩) at hTf
    obtain ⟨t, ht⟩ := hTf
    have hqX : S.X₃.obj.map f.left.op (q.app (op U₀) ⟨1⟩) = q.app (op X) ⟨1⟩ := by
      change S'.X₃.obj.map f.op (q.app (op U₀) ⟨1⟩) = q.app (op X) ⟨1⟩
      have hnat := (NatTrans.naturality_apply q f.op (⟨1⟩ : ULift.{1} ℤ)).symm
      simpa using hnat
    let tF : fiber.obj (op X) :=
      ⟨t, by
        change S.g.hom.app (op X.left) t = q.app (op X) ⟨1⟩
        rw [ht, hqX]⟩
    let k : e.inverse.obj Z ⟶ X :=
      e.inverse.map h ≫ e.unitIso.inv.app X
    exact ⟨fiber.map k.op tF⟩
  let φ : ∀ U : (Over V)ᵒᵖ,
      (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).obj U →
        S'.X₁.obj.obj (e.inverse.op.obj U) :=
    fun U θ => α.hom.app U (ULift.up θ)
  have φ_bij : ∀ U, Function.Bijective (φ U) := fun U =>
    (ConcreteCategory.bijective_of_isIso (α.hom.app U)).comp Equiv.ulift.symm.bijective
  have φ_add : ∀ U θ θ', φ U (θ + θ') = φ U θ + φ U θ' := fun U θ θ' =>
    map_add (α.hom.app U).hom (ULift.up θ) (ULift.up θ')
  have φ_zero : ∀ U, φ U 0 = 0 := fun U => map_zero (α.hom.app U).hom
  have φ_nat : ∀ (U U' : (Over V)ᵒᵖ) (k : U ⟶ U')
      (θ : (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).obj U),
      φ U' ((Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).map k θ) =
        S'.X₁.obj.map (e.inverse.map k.unop).op (φ U θ) :=
    fun U U' k θ => naturality_uliftUp_apply _ _ α.hom k θ
  let a : ∀ U : (Over V)ᵒᵖ,
      (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).obj U →
        F.obj U → F.obj U :=
    fun U θ s =>
      ⟨S'.f.hom.app (e.inverse.op.obj U) (φ U θ) + s.val, by
        change S'.g.hom.app (e.inverse.op.obj U)
          (S'.f.hom.app (e.inverse.op.obj U) (φ U θ) + s.val) =
          q.app (e.inverse.op.obj U) ⟨1⟩
        rw [map_add, Stacks.Cohomology.Torsors.shortComplex_sections_zero S'
          (e.inverse.op.obj U) (φ U θ), zero_add]
        exact s.property⟩
  have a_zero : ∀ U s, a U 0 s = s := by
    intro U s
    apply Subtype.ext
    change S'.f.hom.app (e.inverse.op.obj U) (φ U 0) + s.val = s.val
    rw [φ_zero, map_zero, zero_add]
  have a_add : ∀ U θ θ' s, a U (θ + θ') s = a U θ (a U θ' s) := by
    intro U θ θ' s
    apply Subtype.ext
    change S'.f.hom.app (e.inverse.op.obj U) (φ U (θ + θ')) + s.val =
      S'.f.hom.app (e.inverse.op.obj U) (φ U θ) +
        (S'.f.hom.app (e.inverse.op.obj U) (φ U θ') + s.val)
    rw [φ_add, map_add, add_assoc]
  have a_bij : ∀ U s, Function.Bijective fun θ => a U θ s := by
    intro U s
    constructor
    · intro θ θ' h
      have hval := congrArg Subtype.val h
      change S'.f.hom.app (e.inverse.op.obj U) (φ U θ) + s.val =
        S'.f.hom.app (e.inverse.op.obj U) (φ U θ') + s.val at hval
      have hf : S'.f.hom.app (e.inverse.op.obj U) (φ U θ) =
          S'.f.hom.app (e.inverse.op.obj U) (φ U θ') :=
        add_right_cancel hval
      have hfS : S.f.hom.app (op (e.inverse.obj U.unop).left) (φ U θ) =
          S.f.hom.app (op (e.inverse.obj U.unop).left) (φ U θ') := hf
      exact (φ_bij U).1 ((Stacks.Cohomology.Torsors.shortExact_sections_left_exact S hS
        (op (e.inverse.obj U.unop).left)).1 hfS)
    · intro t
      have htprop : S'.g.hom.app (op (e.inverse.obj U.unop)) t.val =
          q.app (op (e.inverse.obj U.unop)) ⟨1⟩ := t.property
      have hsprop : S'.g.hom.app (op (e.inverse.obj U.unop)) s.val =
          q.app (op (e.inverse.obj U.unop)) ⟨1⟩ := s.property
      let d : S'.X₂.obj.obj (e.inverse.op.obj U) := t.val - s.val
      have hd : S'.g.hom.app (e.inverse.op.obj U) d = 0 := by
        dsimp [d]
        rw [map_sub, htprop, hsprop, sub_self]
      have hdS : S.g.hom.app (op (e.inverse.obj U.unop).left) d = 0 := hd
      obtain ⟨a₁, ha₁⟩ := (Stacks.Cohomology.Torsors.shortExact_sections_left_exact S hS
        (op (e.inverse.obj U.unop).left)).2 d hdS
      let a₁' : S'.X₁.obj.obj (e.inverse.op.obj U) := a₁
      obtain ⟨θ, hθ⟩ := (φ_bij U).2 a₁'
      refine ⟨θ, ?_⟩
      apply Subtype.ext
      change S'.f.hom.app (e.inverse.op.obj U) (φ U θ) + s.val = t.val
      rw [hθ]
      have ha₁' : S'.f.hom.app (e.inverse.op.obj U) a₁' = d := ha₁
      rw [ha₁']
      exact sub_add_cancel t.val s.val
  have a_nat : ∀ (U U' : (Over V)ᵒᵖ) (k : U ⟶ U') θ s,
      F.map k (a U θ s) =
        a U' ((Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).map k θ)
          (F.map k s) := by
    intro U U' k θ s
    apply Subtype.ext
    let k' : e.inverse.op.obj U ⟶ e.inverse.op.obj U' :=
      (e.inverse.map k.unop).op
    change S'.X₂.obj.map k'
        (S'.f.hom.app (e.inverse.op.obj U) (φ U θ) + s.val) =
      S'.f.hom.app (e.inverse.op.obj U')
          (φ U' ((Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).map k θ)) +
        S'.X₂.obj.map k' s.val
    have hmap : S'.X₂.obj.map k'
        (S'.f.hom.app (e.inverse.op.obj U) (φ U θ) + s.val) =
        S'.X₂.obj.map k'
          (S'.f.hom.app (e.inverse.op.obj U) (φ U θ)) +
        S'.X₂.obj.map k' s.val := by
      rw [map_add]
    have hnatf : S'.X₂.obj.map k'
        (S'.f.hom.app (e.inverse.op.obj U) (φ U θ)) =
        S'.f.hom.app (e.inverse.op.obj U')
          (S'.X₁.obj.map k' (φ U θ)) :=
      (NatTrans.naturality_apply S'.f.hom k' (φ U θ)).symm
    have hφ : φ U' ((Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).map k θ) =
        S'.X₁.obj.map k' (φ U θ) := φ_nat U U' k θ
    rw [hmap, hnatf, ← hφ]
  obtain ⟨s₀⟩ := exists_section_of_quasicoherent_action M F hF a a_zero a_add a_bij a_nat R hR hRsec
  let tX : Over x := Over.mk (𝟙 x)
  let ρ : tX ⟶ U₀ :=
    e.unitIso.hom.app tX ≫
      e.inverse.map (Over.mkIdTerminal.from (e.functor.obj tX))
  let z : fiber.obj (op tX) := fiber.map ρ.op s₀
  refine ⟨z.val, ?_⟩
  have hq : q.app (op tX) ⟨1⟩ = y := by
    have h := Stacks.Cohomology.Torsors.morphismOfSectionFamily_one S'.X₃.obj sec hsec (op tX)
    rw [h]
    change S.X₃.obj.map (𝟙 x).op y = y
    simp
  have hz : S.g.hom.app (op x) z.val = q.app (op tX) ⟨1⟩ := z.property
  rw [hz, hq]

end HodgeAtoms.Stack
