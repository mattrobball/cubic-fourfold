module

import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.category
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor

/-! # Trivial torsors in a quotient stack and their slice-extension objects

Two objects of the quotient stack `[C/G]` over `T` that are trivial `G`-torsors with the same
unit section are isomorphic; correspondingly their slice-extension objects are isomorphic.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

/-- Two objects of the quotient stack `[C/G]` over `T` that are trivial `G`-torsors
`q.E ≅ G ⊗ T` with the same unit section `x : T ⟶ C` are isomorphic. -/
theorem quotientStackObj_iso_of_trivializations {S : Scheme.{u}} {G C T : Over S} [GrpObj G] [ModObj G C]
    (x : T ⟶ C) (q₁ q₂ : QuotientStackObj G C T)
    (e₁ : q₁.E ≅ G ⊗ T) (e₂ : q₂.E ≅ G ⊗ T)
    (hπ₁ : q₁.π = e₁.hom ≫ CartesianMonoidalCategory.snd G T)
    (hπ₂ : q₂.π = e₂.hom ≫ CartesianMonoidalCategory.snd G T)
    (hγ₁ : γ[G, q₁.E] ≫ e₁.hom = MonoidalCategory.tensorHom (𝟙 G) e₁.hom ≫ (α_ G G T).inv ≫ MonoidalCategory.tensorHom μ[G] (𝟙 T))
    (hγ₂ : γ[G, q₂.E] ≫ e₂.hom = MonoidalCategory.tensorHom (𝟙 G) e₂.hom ≫ (α_ G G T).inv ≫ MonoidalCategory.tensorHom μ[G] (𝟙 T))
    (hε₁ : q₁.eps = e₁.hom ≫ MonoidalCategory.tensorHom (𝟙 G) x ≫ γ[G, C])
    (hε₂ : q₂.eps = e₂.hom ≫ MonoidalCategory.tensorHom (𝟙 G) x ≫ γ[G, C]) :
    Nonempty (q₁ ≅ q₂) := by
  letI : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
  have hm₁ : IsModHom G e₁.hom := by
    refine ⟨?_⟩
    rw [TauCeti.freeMod_smul]
    simpa only [MonoidalCategory.selfLeftAction_actionHomRight, id_tensorHom, tensorHom_id] using hγ₁
  have hm₂ : IsModHom G e₂.hom := by
    refine ⟨?_⟩
    rw [TauCeti.freeMod_smul]
    simpa only [MonoidalCategory.selfLeftAction_actionHomRight, id_tensorHom, tensorHom_id] using hγ₂
  haveI := hm₁
  haveI := hm₂
  refine ⟨asIso (⟨e₁.hom ≫ e₂.inv, ?_, inferInstance, inferInstance, ?_⟩ : QuotientStackHom q₁ q₂)⟩
  · rw [hπ₁, hπ₂]
    simp [Category.assoc]
  · rw [hε₁, hε₂]
    simp [Category.assoc]

/-- An isomorphism of fibre objects of a slice pseudofunctor induces an isomorphism of the
corresponding objects of the slice extension. -/
noncomputable def sliceExtension_mk_iso {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u+1}} {T : Scheme.{u}} {g : T ⟶ S}
    {x y : F.obj ⟨op (Over.mk g)⟩} (e : x ≅ y) :
    SliceExtension.mk (F := F) g x ≅ SliceExtension.mk (F := F) g y :=
  sliceExtension_iso_of_total_iso (yL := SliceExtension.mk g x) (yR := SliceExtension.mk g y)
    ((Pseudofunctor.CoGrothendieck.ι F (Over.mk g)).mapIso e) rfl

/-- The slice-extension objects of two trivial torsors in `[C/G]` over `T` with the same unit
section are isomorphic. -/
noncomputable def quotientStack_sliceExtension_mk_iso_of_trivializations {S : Scheme.{u}} {G C : Over S}
    [GrpObj G] [ModObj G C]
    (T : Over S) (x : T ⟶ C) (q₁ q₂ : QuotientStackObj G C T)
    (e₁ : q₁.E ≅ G ⊗ T) (e₂ : q₂.E ≅ G ⊗ T)
    (hπ₁ : q₁.π = e₁.hom ≫ CartesianMonoidalCategory.snd G T)
    (hπ₂ : q₂.π = e₂.hom ≫ CartesianMonoidalCategory.snd G T)
    (hγ₁ : γ[G, q₁.E] ≫ e₁.hom = MonoidalCategory.tensorHom (𝟙 G) e₁.hom ≫ (α_ G G T).inv ≫ MonoidalCategory.tensorHom μ[G] (𝟙 T))
    (hγ₂ : γ[G, q₂.E] ≫ e₂.hom = MonoidalCategory.tensorHom (𝟙 G) e₂.hom ≫ (α_ G G T).inv ≫ MonoidalCategory.tensorHom μ[G] (𝟙 T))
    (hε₁ : q₁.eps = e₁.hom ≫ MonoidalCategory.tensorHom (𝟙 G) x ≫ γ[G, C])
    (hε₂ : q₂.eps = e₂.hom ≫ MonoidalCategory.tensorHom (𝟙 G) x ≫ γ[G, C]) :
    SliceExtension.mk (F := quotientSlice G C) T.hom q₁ ≅
      SliceExtension.mk (F := quotientSlice G C) T.hom q₂ :=
  sliceExtension_mk_iso (quotientStackObj_iso_of_trivializations x q₁ q₂ e₁ e₂ hπ₁ hπ₂ hγ₁ hγ₂ hε₁ hε₂).some

end HodgeAtoms.Stack
