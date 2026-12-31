module
public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Subobject.Basic
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Coverings
public import StacksFrontier.CategoryTheory.Sites.Descent.StackForTransitivity

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Full faithfulness can be checked on a covering sieve chosen separately
for each pair of objects. Together with local essential surjectivity this
suffices for a pointwise equivalence of stacks. -/
theorem isEquivalence_of_local_hom_bijective {C : Type*} [Category* C]
    {F₀ F₁ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (J : GrothendieckTopology C)
    [F₀.IsStack J] [F₁.IsPrestack J]
    (F : F₀ ⟶ F₁) (hLocEss : F.IsLocallyEssSurj J)
    (h : ∀ (X : C) (M N : F₀.obj ⟨op X⟩), ∃ R : Sieve X, R ∈ J X ∧
      ∀ ⦃T : C⦄ (g : T ⟶ X), R g → Function.Bijective
        (fun y : (F₀.map g.op.toLoc).toFunctor.obj M ⟶ (F₀.map g.op.toLoc).toFunctor.obj N =>
          (F.app ⟨op T⟩).toFunctor.map y)) :
    ∀ X : C, (F.app ⟨op X⟩).toFunctor.IsEquivalence := by
  classical
  have hFull : ∀ X : C, (F.app ⟨op X⟩).toFunctor.Full := by
    intro X
    constructor
    intro M N z
    obtain ⟨R, hS_cover, hObjEquiv⟩ := h X M N
    have hexists : ∀ ⦃T : C⦄ (g : T ⟶ X) (hg : R g),
        ∃ y : (F₀.map g.op.toLoc).toFunctor.obj M ⟶
            (F₀.map g.op.toLoc).toFunctor.obj N,
          F.mapPullHom y = (F₁.map g.op.toLoc).toFunctor.map z := by
      intro T g hg
      have hTeq := hObjEquiv g hg
      let eM := F.naturalityObjIso g.op.toLoc M
      let eN := F.naturalityObjIso g.op.toLoc N
      let w : (F.app ⟨op T⟩).toFunctor.obj ((F₀.map g.op.toLoc).toFunctor.obj M) ⟶
          (F.app ⟨op T⟩).toFunctor.obj ((F₀.map g.op.toLoc).toFunctor.obj N) :=
        eM.hom ≫ (F₁.map g.op.toLoc).toFunctor.map z ≫ eN.inv
      obtain ⟨y, hy⟩ := hTeq.2 w
      change (F.app ⟨op T⟩).toFunctor.map y = w at hy
      refine ⟨y, ?_⟩
      rw [CategoryTheory.Pseudofunctor.StrongTrans.mapPullHom_def]
      simp only [← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_inv,
        ← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_hom]
      change eM.inv ≫ (F.app ⟨op T⟩).toFunctor.map y ≫ eN.hom =
        (F₁.map g.op.toLoc).toFunctor.map z
      rw [hy]
      change eM.inv ≫ (eM.hom ≫ (F₁.map g.op.toLoc).toFunctor.map z ≫ eN.inv) ≫ eN.hom =
        (F₁.map g.op.toLoc).toFunctor.map z
      simp only [Category.assoc]
      rw [← Category.assoc, eM.inv_hom_id, Category.id_comp]
      rw [eN.inv_hom_id, Category.comp_id]
    let s : ∀ ⦃T : C⦄ (g : T ⟶ X) (hg : R g),
        (F₀.map g.op.toLoc).toFunctor.obj M ⟶
          (F₀.map g.op.toLoc).toFunctor.obj N :=
      fun T g hg => (hexists g hg).choose
    have hsdef : ∀ ⦃T : C⦄ (g : T ⟶ X) (hg : R g),
        F.mapPullHom (s g hg) = (F₁.map g.op.toLoc).toFunctor.map z :=
      fun T g hg => (hexists g hg).choose_spec
    have hcompat : ∀ ⦃T : C⦄ (g : T ⟶ X) (hg : R g)
        ⦃T' : C⦄ (h : T' ⟶ T) (g' : T' ⟶ X) (hg' : R g')
        (e : h ≫ g = g'),
        CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s g hg) h g' g' e e =
          s g' hg' := by
      intro T g hg T' h g' hg' e
      apply (hObjEquiv g' hg').1
      have hmap :
          F.mapPullHom (CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom
              (s g hg) h g' g' e e) =
            F.mapPullHom (s g' hg') := by
        rw [CategoryTheory.Pseudofunctor.StrongTrans.mapPullHom_pullHom]
        rw [hsdef g hg, hsdef g' hg']
        rw [CategoryTheory.Pseudofunctor.pullHom_map (F := F₁) (φ := z)
          (f := g) (g := h) (gf := g') (hgf := e)]
      simp only [CategoryTheory.Pseudofunctor.StrongTrans.mapPullHom_def] at hmap
      simp only [← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_inv,
        ← CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hmap
      have hmid := (cancel_epi (F.naturalityObjIso g'.op.toLoc M).inv).mp hmap
      exact (cancel_mono (F.naturalityObjIso g'.op.toLoc N).hom).mp hmid
    obtain ⟨φ, hφ⟩ := CategoryTheory.Pseudofunctor.IsPrestack.exists_map_eq (F := F₀)
      hS_cover s hcompat
    refine ⟨φ, ?_⟩
    apply CategoryTheory.Pseudofunctor.IsPrestack.hom_ext (F := F₁) hS_cover
    intro T g hg
    rw [← CategoryTheory.Pseudofunctor.StrongTrans.mapPullHom_map (η := F) φ g]
    rw [hφ g hg]
    exact hsdef g hg
  have hFaithful : ∀ X : C, (F.app ⟨op X⟩).toFunctor.Faithful := by
    intro X
    refine ⟨fun {M N} y y' hy => ?_⟩
    obtain ⟨R, hR, hb⟩ := h X M N
    apply Pseudofunctor.IsPrestack.hom_ext (F := F₀) hR
    intro T g hg
    apply (hb g hg).1
    apply (cancel_mono (F.naturalityObjIso g.op.toLoc N).hom).mp
    rw [F.naturalityObjIso_hom_naturality g.op.toLoc y,
      F.naturalityObjIso_hom_naturality g.op.toLoc y', hy]
  exact Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyEssSurj
    (J := J) F (fun X => by
      have := hFull X
      have := hFaithful X
      exact CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _)

end HodgeAtoms.Stack
