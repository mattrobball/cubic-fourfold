module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

/-! # Labelled translations and the fibres of a map of slice extensions -/

public section

open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Let `q` be a map of slice extensions which in total categories is a map `j` up to a vertical
isomorphism `d`. Suppose endomorphisms `m v` of `q x` are intertwined by `d` with vertical
endomorphisms `τ v`, and every arrow from `j x` to `j y` is uniquely some `τ v` followed by the
image of an arrow from `x` to `y`. Then every arrow from `q x` to `q y` is uniquely some `m v`
followed by the image of an arrow from `x` to `y`. -/
@[blueprint "HodgeAtoms.bijective_cell_comp"]
theorem bijective_cell_comp {S : Scheme.{u}}
    (Z W : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (q : sliceExtension Z ⟶ sliceExtension W) (j : Z ⟶ W)
    (d : Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison W ≅
      sliceExtensionTotalComparison Z ⋙ Pseudofunctor.CoGrothendieck.map j)
    (hd : ∀ z, (∃ h, (d.hom.app z).base = eqToHom h) ∧ ∃ h, (d.inv.app z).base = eqToHom h)
    {V : Scheme.{u}} (x y : (sliceExtension Z).obj ⟨op V⟩) {Γ : Type*}
    (m : Γ → ((q.app ⟨op V⟩).toFunctor.obj x ⟶ (q.app ⟨op V⟩).toFunctor.obj x))
    (hmiso : ∀ v, IsIso (m v).1)
    (τ : Γ → ((Pseudofunctor.CoGrothendieck.map j).obj x.1 ⟶
      (Pseudofunctor.CoGrothendieck.map j).obj x.1))
    (hm : ∀ v, (m v).1 ≫ d.hom.app ⟨V, x⟩ = d.hom.app ⟨V, x⟩ ≫ τ v)
    (huniq : (∀ v, IsIso (τ v)) → (∀ v, (τ v).base = 𝟙 _) → ∀ K : (Pseudofunctor.CoGrothendieck.map j).obj x.1 ⟶
        (Pseudofunctor.CoGrothendieck.map j).obj y.1,
      ∃! v : Γ × (x.1 ⟶ y.1), τ v.1 ≫ (Pseudofunctor.CoGrothendieck.map j).map v.2 = K) :
    Function.Bijective fun p : Γ × (x ⟶ y) => m p.1 ≫ (q.app ⟨op V⟩).toFunctor.map p.2 := by
  have nat (f : x ⟶ y) : ((q.app ⟨op V⟩).toFunctor.map f).1 ≫ d.hom.app ⟨V, y⟩ =
      d.hom.app ⟨V, x⟩ ≫ (Pseudofunctor.CoGrothendieck.map j).map f.1 := by
    have h₁ := d.hom.naturality ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) V).map f)
    have h₂ : (sliceExtensionTotalComparison Z).map
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) V).map f) = f.1 :=
      sliceExtensionTotalComparison_map_vertical Z f
    have h₃ : (sliceExtensionTotalComparison W).map
        ((Pseudofunctor.CoGrothendieck.map q).map
          ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) V).map f)) =
        ((q.app ⟨op V⟩).toFunctor.map f).1 := by
      refine (congrArg (sliceExtensionTotalComparison W).map
        (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι q V f)).trans ?_
      exact sliceExtensionTotalComparison_map_vertical W ((q.app ⟨op V⟩).toFunctor.map f)
    exact ((congrArg (fun n => n ≫ d.hom.app ⟨V, y⟩) h₃).symm.trans h₁).trans
      (congrArg (fun n => d.hom.app ⟨V, x⟩ ≫ (Pseudofunctor.CoGrothendieck.map j).map n) h₂)
  have hiso (v : Γ) : IsIso (τ v) := by
    have := hmiso v
    have h : τ v = (d.app ⟨V, x⟩).inv ≫ (m v).1 ≫ (d.app ⟨V, x⟩).hom :=
      (Iso.eq_inv_comp (d.app ⟨V, x⟩)).mpr (hm v).symm
    rw [h]
    infer_instance
  have hτb (v : Γ) : (τ v).base = 𝟙 _ := by
    have h₀ : (m v).1.base = 𝟙 _ := by
      ext
      have h₄ : (m v).1.base.left = eqToHom _ ≫ 𝟙 V ≫ eqToHom _ :=
        haveI := (m v).property
        IsHomLift.fac' (totalProj W) (𝟙 V) (m v).1
      rw [h₄]
      simp
    obtain ⟨r, hr⟩ := (hd ⟨V, x⟩).1
    have h₁ : (m v).1.base ≫ (d.hom.app ⟨V, x⟩).base = (d.hom.app ⟨V, x⟩).base ≫ (τ v).base :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base (hm v)
    rw [h₀, hr, Category.id_comp] at h₁
    exact (cancel_epi (eqToHom r)).mp (h₁.symm.trans (Category.comp_id _).symm)
  have comp (v : Γ) (f : x ⟶ y)
      (K : (q.app ⟨op V⟩).toFunctor.obj x ⟶ (q.app ⟨op V⟩).toFunctor.obj y) :
      m v ≫ (q.app ⟨op V⟩).toFunctor.map f = K ↔
        τ v ≫ (Pseudofunctor.CoGrothendieck.map j).map f.1 =
          (d.app ⟨V, x⟩).inv ≫ K.1 ≫ (d.app ⟨V, y⟩).hom := by
    have h₁ : ((m v).1 ≫ ((q.app ⟨op V⟩).toFunctor.map f).1) ≫ (d.app ⟨V, y⟩).hom =
        (d.app ⟨V, x⟩).hom ≫ τ v ≫ (Pseudofunctor.CoGrothendieck.map j).map f.1 := by
      change ((m v).1 ≫ ((q.app ⟨op V⟩).toFunctor.map f).1) ≫ d.hom.app ⟨V, y⟩ =
        d.hom.app ⟨V, x⟩ ≫ τ v ≫ (Pseudofunctor.CoGrothendieck.map j).map f.1
      rw [Category.assoc, nat, ← Category.assoc, hm, Category.assoc]
    rw [Iso.eq_inv_comp, ← h₁, cancel_mono]
    exact ⟨fun h => congrArg (fun n => n.1) h, fun h => Functor.Fiber.hom_ext h⟩
  rw [Function.bijective_iff_existsUnique]
  intro K
  obtain ⟨⟨v, h⟩, hv, huniq'⟩ := huniq hiso hτb ((d.app ⟨V, x⟩).inv ≫ K.1 ≫ (d.app ⟨V, y⟩).hom)
  have hb : (Over.forget _).IsHomLift (𝟙 V) h.base := by
    have h₁ : h.base = (d.inv.app ⟨V, x⟩).base ≫ K.1.base ≫ (d.hom.app ⟨V, y⟩).base := by
      refine Eq.trans ?_ (congrArg Pseudofunctor.CoGrothendieck.Hom.base hv)
      exact ((congrArg (fun n => n ≫ h.base) (hτb v)).trans (Category.id_comp _)).symm
    obtain ⟨r₁, h₂⟩ := (hd ⟨V, x⟩).2
    obtain ⟨r₂, h₃⟩ := (hd ⟨V, y⟩).1
    have h₄ : K.1.base.left = eqToHom _ ≫ 𝟙 V ≫ eqToHom _ :=
      haveI := K.property
      IsHomLift.fac' (totalProj W) (𝟙 V) K.1
    refine IsHomLift.of_fac' (Over.forget _) (𝟙 V) h.base x.2 y.2 ?_
    change h.base.left = _
    rw [h₁, Over.comp_left, Over.comp_left, h₄, h₂, h₃]
    simp only [Over.eqToHom_left, eqToHom_trans, Category.id_comp]
  let f : x ⟶ y := ⟨h, totalProj_vertical_of_base h hb⟩
  refine ⟨(v, f), (comp v f K).mpr hv, ?_⟩
  rintro ⟨v', f'⟩ h'
  have h₁ := huniq' (v', f'.1) ((comp v' f' K).mp h')
  have h₂ : v' = v := congrArg Prod.fst h₁
  have h₃ : f' = f := Functor.Fiber.hom_ext (congrArg Prod.snd h₁)
  rw [h₂, h₃]

end HodgeAtoms
