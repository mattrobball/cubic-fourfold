module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms_is_sheaf
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# Horizontal differential for the Dolbeault sheaves
The unsigned differential raises the holomorphic degree and preserves the antiholomorphic degree.
The open maps use the native differential and restriction law. The sheaf maps are transported
to the existing column objects by the public defining equation.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open TauCeti (SmoothForm)
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u

namespace HodgeAtoms

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]

/-- The casts of a form use the same degree transport over both scalar fields. -/
private theorem smoothForm_cast_apply_eq (U : Opens Y) {k l : ℕ} (h : k = l)
    (form : SmoothForm 𝓘(ℝ, E) ↥U ℂ k) :
    (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) ↥U ℂ n) h) form =
      (LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) ↥U ℂ n) h) form := by
  cases h
  rfl

/-- The native unsigned `∂`, restricted to forms of type `(p,q)` on an open. -/
noncomputable def dolbeaultHorizontalOnOpen (U : Opens Y) (p q : ℕ) :
    (ofComplexManifold E ↥U).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E ↥U).typeForms (F := ℂ) (p + 1) q := by
  let J := ofComplexManifold E ↥U
  let hDegree := Nat.add_right_comm p q 1
  let castComplex := LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) ↥U ℂ n) hDegree
  let L := castComplex.toLinearMap.comp (J.del (F := ℂ) (k := p + q))
  refine L.restrict ?_
  intro x hx
  change castComplex (J.del x) ∈ (ofComplexManifold E ↥U).typeForms (F := ℂ) (p + 1) q
  rw [← smoothForm_cast_apply_eq Y U hDegree (J.del x)]
  exact (J.mem_typeForms (p + 1) q _).2
    (((J.mem_typeForms p q _).1 hx).del.cast hDegree)

/-- The horizontal operator acts by the native holomorphic differential on underlying forms. -/
theorem dolbeaultHorizontalOnOpen_apply (U : Opens Y) (p q : ℕ)
    (α : (ofComplexManifold E ↥U).typeForms (F := ℂ) p q) :
    (dolbeaultHorizontalOnOpen (E := E) Y U p q α).1 =
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) ↥U ℂ n)
        (Nat.add_right_comm p q 1)) ((ofComplexManifold E ↥U).del α.1) := by
  rfl

variable [FiniteDimensional ℂ E]

private theorem restriction_eq_pullback (p q : ℕ) (U V : (Opens Y)ᵒᵖ) (i : U ⟶ V)
    (α : (ofComplexManifold E ↥U.unop).typeForms (F := ℂ) p q) :
    (((dolbeaultFormsPresheaf (E := E) Y p q).map i).hom α).1 =
      SmoothForm.mpullback (Opens.inclusion i.unop.le)
        (contMDiff_inclusion (I := 𝓘(ℝ, E)) i.unop.le) α.1 := by
  apply Subtype.ext
  funext y
  rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_inclusion_apply]
  have hi : (homOfLE i.unop.le).op = i := Subsingleton.elim _ _
  simpa only [hi] using dolbeaultFormsPresheaf_map_value (E := E) Y p q
    U.unop V.unop i.unop.le α y

/-- The native `∂` on smooth forms of type `(p,q)` commutes with open restriction. -/
theorem dolbeaultHorizontalOnOpen_naturality (p q : ℕ) (U V : (Opens Y)ᵒᵖ) (i : U ⟶ V) :
    (dolbeaultFormsPresheaf (E := E) Y p q).map i ≫
        ModuleCat.ofHom (dolbeaultHorizontalOnOpen (E := E) Y V.unop p q) =
      ModuleCat.ofHom (dolbeaultHorizontalOnOpen (E := E) Y U.unop p q) ≫
        (dolbeaultFormsPresheaf (E := E) Y (p + 1) q).map i := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  change dolbeaultHorizontalOnOpen (E := E) Y V.unop p q
      (((dolbeaultFormsPresheaf (E := E) Y p q).map i).hom α) =
    ((dolbeaultFormsPresheaf (E := E) Y (p + 1) q).map i).hom
      (dolbeaultHorizontalOnOpen (E := E) Y U.unop p q α)
  apply Subtype.ext
  let hDegree := Nat.add_right_comm p q 1
  let J_U := ofComplexManifold E ↥U.unop
  let J_V := ofComplexManifold E ↥V.unop
  let castU := LinearEquiv.cast (R := ℝ)
    (M := fun n ↦ SmoothForm 𝓘(ℝ, E) ↥U.unop ℂ n) hDegree
  let castV := LinearEquiv.cast (R := ℝ)
    (M := fun n ↦ SmoothForm 𝓘(ℝ, E) ↥V.unop ℂ n) hDegree
  let inc := Opens.inclusion i.unop.le
  let hSmooth := contMDiff_inclusion (I := 𝓘(ℝ, E)) (n := ∞) i.unop.le
  have hHolomorphic := TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) i.unop.le
  change castV (J_V.del (((dolbeaultFormsPresheaf (E := E) Y p q).map i).hom α).1) =
    (((dolbeaultFormsPresheaf (E := E) Y (p + 1) q).map i).hom
      (dolbeaultHorizontalOnOpen (E := E) Y U.unop p q α)).1
  rw [restriction_eq_pullback Y p q U V i α,
    restriction_eq_pullback Y (p + 1) q U V i (dolbeaultHorizontalOnOpen (E := E) Y U.unop p q α)]
  change castV (J_V.del (SmoothForm.mpullback inc hSmooth α.1)) =
    SmoothForm.mpullback inc hSmooth (castU (J_U.del α.1))
  calc
    _ = castV (SmoothForm.mpullback inc hSmooth (J_U.del α.1)) :=
      congrArg (fun β => castV β) (J_V.mpullback_del hSmooth hHolomorphic α.1).symm
    _ = _ := (TauCeti.SmoothForm.mpullback_cast hDegree inc hSmooth (J_U.del α.1)).symm

private noncomputable def formSheaf (p q : ℕ) :
    Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ) :=
  ⟨dolbeaultFormsPresheaf (E := E) Y p q, dolbeaultFormsPresheaf_isSheaf (E := E) Y p q⟩

private theorem dolbeaultX_eq (p q : ℕ) :
    (dolbeaultSheafComplex (E := E) Y p).X q = formSheaf (E := E) Y p q := by
  rw [dolbeaultSheafComplex.eq_def]
  rfl

/-- The unsigned horizontal morphism between the existing Dolbeault sheaves. -/
@[blueprint "dolbeault_sheaf_horizontal_differential"]
noncomputable def dolbeaultSheafHorizontalDifferential (p q : ℕ) :
    ((dolbeaultSheafComplex (E := E) Y p).X q) ⟶
      ((dolbeaultSheafComplex (E := E) Y (p + 1)).X q) :=
  let lift : formSheaf (E := E) Y p q ⟶ formSheaf (E := E) Y (p + 1) q :=
    ⟨⟨fun U => ModuleCat.ofHom (dolbeaultHorizontalOnOpen (E := E) Y U.unop p q),
      fun {U V} i => dolbeaultHorizontalOnOpen_naturality Y p q U V i⟩⟩
  eqToHom (dolbeaultX_eq Y p q) ≫ lift ≫ eqToHom (dolbeaultX_eq Y (p + 1) q).symm

/-- Evaluation of the horizontal sheaf map on an open is the unsigned `∂` there. -/
theorem dolbeaultSheafHorizontalDifferential_app (U : Opens Y) (p q : ℕ) :
    HEq ((dolbeaultSheafHorizontalDifferential (E := E) Y p q).hom.app (op U))
      (ModuleCat.ofHom (dolbeaultHorizontalOnOpen (E := E) Y U p q)) := by
  have transport_app
      {A A' B B' : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ)}
      (hA : A = A') (hB : B = B') (f : A' ⟶ B') :
      HEq ((eqToHom hA ≫ f ≫ eqToHom hB.symm).hom.app (op U)) (f.hom.app (op U)) := by
    subst A
    subst B
    simp
  exact transport_app (dolbeaultX_eq Y p q) (dolbeaultX_eq Y (p + 1) q) _

end HodgeAtoms
