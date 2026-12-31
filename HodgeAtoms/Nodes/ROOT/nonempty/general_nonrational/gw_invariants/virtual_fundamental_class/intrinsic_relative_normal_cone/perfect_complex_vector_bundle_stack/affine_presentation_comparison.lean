module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import Mathlib.CategoryTheory.Preadditive.Comma
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Whiskering

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalClosed
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- On an affine scheme, an additive functor comparing two finite locally free
two-term presentations with the homotopy category of global-section complexes,
realizing every derived morphism, detecting isomorphisms and homotopies,
identifies lifts with maps whose underlying chain maps are homotopy
equivalences, unique up to homotopy. The four comparison properties are
supplied by the derived-category comparison of the small etale site (see
`affine_etale_presentation_homotopy`); preadditivity alone does not supply
them. -/
@[blueprint "HodgeAtoms.Stack.affinePresentationComparison"]
theorem affinePresentationComparison
    (W : Scheme.{0}) [IsAffine W] {C : Type _} [Category C] [Preadditive C]
    (Q : Arrow (FiniteLocallyFreeSheaf W) ⥤ C) [Q.Additive]
    (E : C) (P P' : Arrow (FiniteLocallyFreeSheaf W))
    (ι : Q.obj P ≅ E) (ι' : Q.obj P' ≅ E) :
    let underlying := (Scheme.Modules.isFiniteLocallyFree W).ι
    let Pc := underlying.mapArrow ⋙ cochainDoubleFunctor W.Modules (-1)
    let U : W.Opensᵒᵖ := op ⊤
    let RΓ := W.ringCatSheaf.obj.obj U
    let Γ : FiniteLocallyFreeSheaf W ⥤ ModuleCat.{0} RΓ :=
      underlying ⋙ Scheme.Modules.toPresheafOfModules W ⋙
        PresheafOfModules.evaluation W.ringCatSheaf.obj U
    let Γc := Γ.mapArrow ⋙ cochainDoubleFunctor (ModuleCat.{0} RΓ) (-1)
    let qΓ := HomotopyCategory.quotient (ModuleCat.{0} RΓ) (ComplexShape.up ℤ)
    let lifts (f : P ⟶ P') := Q.map f ≫ ι'.hom = ι.hom
    let Bijections := ∃ e : (Q.obj P ⟶ Q.obj P') ≃+
        (qΓ.obj (Γc.obj P) ⟶ qΓ.obj (Γc.obj P')),
      ∀ f : P ⟶ P', e (Q.map f) = qΓ.map (Γc.map f)
    let Realization := ∀ a : Q.obj P ⟶ Q.obj P', ∃ f : P ⟶ P', Q.map f = a
    let IsoDetection := ∀ f : P ⟶ P', IsIso (Q.map f) →
      ∃ e : HomotopyEquiv (Pc.obj P) (Pc.obj P'), e.hom = Pc.map f
    let HomotopyUniqueness := ∀ f g : P ⟶ P', Q.map f = Q.map g →
      Nonempty (Homotopy (Pc.map f) (Pc.map g))
    (Bijections ∧ Realization ∧ IsoDetection ∧ HomotopyUniqueness) →
    (∀ M : FiniteLocallyFreeSheaf W,
      Module.Finite RΓ (Γ.obj M) ∧ Module.Projective RΓ (Γ.obj M)) ∧
    (∃ e : (Q.obj P ⟶ Q.obj P') ≃+
        (qΓ.obj (Γc.obj P) ⟶ qΓ.obj (Γc.obj P')),
      ∀ f : P ⟶ P', e (Q.map f) = qΓ.map (Γc.map f)) ∧
    (∃ f : P ⟶ P', lifts f) ∧
    (∀ f : P ⟶ P', lifts f →
      ∃ e : HomotopyEquiv (Pc.obj P) (Pc.obj P'), e.hom = Pc.map f) ∧
    (∀ f g : P ⟶ P', lifts f → lifts g →
      Nonempty (Homotopy (Pc.map f) (Pc.map g))) := by
  refine fun h => ?_
  obtain ⟨hBij, hReal, hIso, hHom⟩ := h
  refine ⟨?_, hBij, ?_, ?_, ?_⟩
  · intro M
    letI := M.obj.isQuasicoherent_of_isFiniteLocallyFree M.property
    exact (M.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp M.property) ⊤
      (isAffineOpen_top W)
  · obtain ⟨f, hf⟩ := hReal (ι.hom ≫ ι'.inv)
    have hfl : Q.map f ≫ ι'.hom = ι.hom := by
      rw [hf, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ⟨f, hfl⟩
  · intro f hf
    have hf' : Q.map f ≫ ι'.hom = ι.hom := hf
    have hEq : Q.map f = ι.hom ≫ ι'.inv := by
      rw [← hf', Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply hIso
    rw [hEq]
    infer_instance
  · intro f g hf hg
    have hf' : Q.map f ≫ ι'.hom = ι.hom := hf
    have hg' : Q.map g ≫ ι'.hom = ι.hom := hg
    have hEqf : Q.map f = ι.hom ≫ ι'.inv := by
      rw [← hf', Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hEqg : Q.map g = ι.hom ≫ ι'.inv := by
      rw [← hg', Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hHom f g (hEqf.trans hEqg.symm)

end HodgeAtoms.Stack
