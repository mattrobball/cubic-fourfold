module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Affine-local lifts of a comparison morphism glue to a lift over any base scheme. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine_descent"]
theorem glueWellNighAffine_localComparison_full_affine_descent
    (X : StackInGroupoids.{u})
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (f : StackInGroupoids.Hom W X)
    (hf_stab : IsStabilizerPreserving f)
    (U : Scheme.{u})
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hAffine : ∀ (L : Scheme.{u}) (hL : IsAffine L)
      (z z' : W.toSchPseudofunctor.obj ⟨op L⟩)
      (α : ((f.app ⟨op L⟩).toFunctor.obj z) ⟶ ((f.app ⟨op L⟩).toFunctor.obj z'))
      (β : ((w.app ⟨op L⟩).toFunctor.obj z) ⟶ ((w.app ⟨op L⟩).toFunctor.obj z')),
      ∃ γ : z ⟶ z',
        (f.app ⟨op L⟩).toFunctor.map γ = α ∧
        (w.app ⟨op L⟩).toFunctor.map γ = β)
    (b : Scheme.{u}ᵒᵖ)
    (z z' : W.toSchPseudofunctor.obj ⟨b⟩)
    (α : (f.app ⟨b⟩).toFunctor.obj z ⟶ (f.app ⟨b⟩).toFunctor.obj z')
    (β : (w.app ⟨b⟩).toFunctor.obj z ⟶ (w.app ⟨b⟩).toFunctor.obj z') :
    ∃ γ : z ⟶ z',
      (f.app ⟨b⟩).toFunctor.map γ = α ∧
      (w.app ⟨b⟩).toFunctor.map γ = β := by
  let 𝒰 := b.unop.affineCover
  haveI : W.toSchPseudofunctor.IsPrestack Scheme.fppfTopology := W.isStack.toIsPrestack
  haveI : X.toSchPseudofunctor.IsPrestack Scheme.fppfTopology := X.isStack.toIsPrestack
  haveI : (schemeStack U).toSchPseudofunctor.IsPrestack Scheme.fppfTopology :=
    (schemeStack U).isStack.toIsPrestack
  have hcover : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fppfTopology b.unop :=
    AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology _ 𝒰.mem_grothendieckTopology
  have haff : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) :=
    fun i => Scheme.isAffine_affineCover b.unop i
  let zpull : ∀ i : 𝒰.I₀, W.toSchPseudofunctor.obj ⟨op (𝒰.X i)⟩ :=
    fun i => (W.toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.obj z
  let zpull' : ∀ i : 𝒰.I₀, W.toSchPseudofunctor.obj ⟨op (𝒰.X i)⟩ :=
    fun i => (W.toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.obj z'
  let αi : ∀ i : 𝒰.I₀, (f.app ⟨op (𝒰.X i)⟩).toFunctor.obj (zpull i) ⟶
      (f.app ⟨op (𝒰.X i)⟩).toFunctor.obj (zpull' i) := fun i =>
    (f.naturalityObjIso (𝒰.f i).op.toLoc z).hom ≫
      (X.toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.map α ≫
        (f.naturalityObjIso (𝒰.f i).op.toLoc z').inv
  let βi : ∀ i : 𝒰.I₀, (w.app ⟨op (𝒰.X i)⟩).toFunctor.obj (zpull i) ⟶
      (w.app ⟨op (𝒰.X i)⟩).toFunctor.obj (zpull' i) := fun i =>
    (w.naturalityObjIso (𝒰.f i).op.toLoc z).hom ≫
      ((schemeStack U).toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.map β ≫
        (w.naturalityObjIso (𝒰.f i).op.toLoc z').inv
  have key : ∀ i : 𝒰.I₀, ∃ γ : zpull i ⟶ zpull' i,
      (f.app ⟨op (𝒰.X i)⟩).toFunctor.map γ = αi i ∧
      (w.app ⟨op (𝒰.X i)⟩).toFunctor.map γ = βi i :=
    fun i => hAffine (𝒰.X i) (haff i) (zpull i) (zpull' i) (αi i) (βi i)
  choose γ hγf hγw using key
  have htau_f : ∀ i : 𝒰.I₀, (Pseudofunctor.StrongTrans.mapPullHom f) (γ i) =
      (X.toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.map α := by
    intro i
    rw [f.mapPullHom_eq_map_iff, hγf i]
    simp only [αi, Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv]
  have htau_w : ∀ i : 𝒰.I₀, (Pseudofunctor.StrongTrans.mapPullHom w) (γ i) =
      ((schemeStack U).toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.map β := by
    intro i
    rw [w.mapPullHom_eq_map_iff, hγw i]
    simp only [βi, Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv]
  have hfFaith : ∀ (Y : Scheme.{u}) (t t' : W.toSchPseudofunctor.obj ⟨op Y⟩)
      (φ ψ : t ⟶ t'),
      (f.app ⟨op Y⟩).toFunctor.map φ = (f.app ⟨op Y⟩).toFunctor.map ψ → φ = ψ := by
    intro Y t t' φ ψ h
    haveI := W.isGroupoid Y
    have hbij := (isStabilizerPreserving_iff f).mp hf_stab Y t
    have hδ : (f.app ⟨op Y⟩).toFunctor.map (φ ≫ inv ψ) = 𝟙 _ := by
      rw [Functor.map_comp, h]
      simp
    have hδeq : φ ≫ inv ψ = 𝟙 t := hbij.injective (by simpa using hδ)
    have h2 := congrArg (fun θ : t ⟶ t => θ ≫ ψ) hδeq
    simpa [Category.assoc] using h2
  have hcompat : Presieve.Arrows.Compatible (P := W.toSchPseudofunctor.presheafHom z z')
      (X := fun i : 𝒰.I₀ => Over.mk (𝒰.f i)) (B := Over.mk (𝟙 b.unop))
      (fun i => Over.homMk (𝒰.f i)) γ := by
    intro i j Z gi gj _
    have htau1 : (Pseudofunctor.StrongTrans.mapPullHom f)
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (γ i) gi.left Z.hom Z.hom
          (Over.w gi) (Over.w gi)) =
        (X.toSchPseudofunctor.map Z.hom.op.toLoc).toFunctor.map α := by
      rw [f.mapPullHom_pullHom, htau_f i]
      exact Pseudofunctor.pullHom_map α (𝒰.f i) gi.left Z.hom
        (Over.w gi)
    have htau2 : (Pseudofunctor.StrongTrans.mapPullHom f)
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (γ j) gj.left Z.hom Z.hom
          (Over.w gj) (Over.w gj)) =
        (X.toSchPseudofunctor.map Z.hom.op.toLoc).toFunctor.map α := by
      rw [f.mapPullHom_pullHom, htau_f j]
      exact Pseudofunctor.pullHom_map α (𝒰.f j) gj.left Z.hom
        (Over.w gj)
    have hmap : (f.app ⟨op Z.left⟩).toFunctor.map
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (γ i) gi.left Z.hom Z.hom
          (Over.w gi) (Over.w gi)) =
      (f.app ⟨op Z.left⟩).toFunctor.map
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (γ j) gj.left Z.hom Z.hom
          (Over.w gj) (Over.w gj)) := by
      have htau : (Pseudofunctor.StrongTrans.mapPullHom f)
          (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (γ i) gi.left Z.hom Z.hom
            (Over.w gi) (Over.w gi)) =
        (Pseudofunctor.StrongTrans.mapPullHom f)
          (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (γ j) gj.left Z.hom Z.hom
            (Over.w gj) (Over.w gj)) := by rw [htau1, htau2]
      rw [f.mapPullHom_def, f.mapPullHom_def] at htau
      exact (cancel_mono _).mp ((cancel_epi _).mp htau)
    simp only [Pseudofunctor.presheafHom_map]
    exact hfFaith Z.left _ _ _ _ hmap
  have hFFW := Pseudofunctor.fullyFaithfulToDescentData W.toSchPseudofunctor 𝒰.f hcover
  have hFFX := Pseudofunctor.fullyFaithfulToDescentData X.toSchPseudofunctor 𝒰.f hcover
  have hFFU := Pseudofunctor.fullyFaithfulToDescentData
    (schemeStack U).toSchPseudofunctor 𝒰.f hcover
  let Γ := Pseudofunctor.DescentData.subtypeCompatibleHomEquiv
    W.toSchPseudofunctor 𝒰.f ⟨γ, hcompat⟩
  let γ₀ := hFFW.preimage Γ
  have hγ₀ : (W.toSchPseudofunctor.toDescentData 𝒰.f).map γ₀ = Γ :=
    hFFW.map_preimage Γ
  have hcomp : ∀ i : 𝒰.I₀,
      (W.toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.map γ₀ = γ i := by
    intro i
    have h := congrArg (fun θ => θ.hom i) hγ₀
    exact h
  refine ⟨γ₀, ?_, ?_⟩
  · show (f.app ⟨op b.unop⟩).toFunctor.map γ₀ = α
    haveI := hFFX.faithful
    apply Functor.map_injective (F := X.toSchPseudofunctor.toDescentData 𝒰.f)
    ext i
    simp only [Pseudofunctor.toDescentData_map_hom]
    rw [← (Pseudofunctor.StrongTrans.mapPullHom_map f) γ₀ (𝒰.f i), hcomp i, htau_f i]
  · show (w.app ⟨op b.unop⟩).toFunctor.map γ₀ = β
    haveI := hFFU.faithful
    apply Functor.map_injective
      (F := (schemeStack U).toSchPseudofunctor.toDescentData 𝒰.f)
    ext i
    simp only [Pseudofunctor.toDescentData_map_hom]
    rw [← (Pseudofunctor.StrongTrans.mapPullHom_map w) γ₀ (𝒰.f i), hcomp i, htau_w i]

end HodgeAtoms.Stack
