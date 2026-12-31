module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.horizontal_differential
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold

/-!
# Horizontal relations for the Dolbeault sheaves

The unsigned horizontal differential squares to zero and anticommutes with the
vertical differential of the existing Dolbeault columns. Both identities are
checked on the modules of forms on each open.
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

/-- Transport of total form degree commutes with the unsigned holomorphic differential. -/
private theorem del_cast (U : Opens Y) {k l : ℕ} (h : k = l)
    (form : SmoothForm 𝓘(ℝ, E) ↥U ℂ k) :
    (ofComplexManifold E ↥U).del
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) ↥U ℂ n) h form) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) ↥U ℂ n)
        (congrArg (· + 1) h) ((ofComplexManifold E ↥U).del form) := by
  cases h
  rfl

/-- On each open, the published unsigned horizontal operator squares to zero. -/
theorem dolbeaultHorizontalOnOpen_sq (U : Opens Y) (p q : ℕ)
    (form : (ofComplexManifold E ↥U).typeForms (F := ℂ) p q) :
    dolbeaultHorizontalOnOpen (E := E) Y U (p + 1) q
      (dolbeaultHorizontalOnOpen (E := E) Y U p q form) = 0 := by
  apply Subtype.ext
  simp only [dolbeaultHorizontalOnOpen_apply, Submodule.coe_zero]
  rw [del_cast (E := E) Y U, TauCeti.SmoothAlmostComplexStructure.del_del_ofComplexManifold,
    map_zero, map_zero]

/-- On each open, the unsigned horizontal and vertical operators anticommute. -/
theorem dolbeaultHorizontalOnOpen_anticomm (U : Opens Y) (p q : ℕ)
    (form : (ofComplexManifold E ↥U).typeForms (F := ℂ) p q) :
    (ofComplexManifold E ↥U).delBarType (p + 1) q
        (dolbeaultHorizontalOnOpen (E := E) Y U p q form) =
      -dolbeaultHorizontalOnOpen (E := E) Y U p (q + 1)
        ((ofComplexManifold E ↥U).delBarType p q form) := by
  apply Subtype.ext
  simp only [dolbeaultHorizontalOnOpen_apply,
    TauCeti.SmoothAlmostComplexStructure.coe_delBarType, Submodule.coe_neg]
  rw [TauCeti.SmoothAlmostComplexStructure.delBar_cast,
    TauCeti.SmoothAlmostComplexStructure.delBar_del_ofComplexManifold, map_neg]

private theorem zero_heq {C : Type*} [Category* C] [Preadditive C]
    {A A' B B' : C} (hA : A = A') (hB : B = B') :
    HEq (0 : A ⟶ B) (0 : A' ⟶ B') := by
  cases hA
  cases hB
  exact HEq.rfl

private theorem neg_heq {C : Type*} [Category* C] [Preadditive C]
    {A A' B B' : C} (hA : A = A') (hB : B = B')
    {f : A ⟶ B} {g : A' ⟶ B'} (h : HEq f g) : HEq (-f) (-g) := by
  cases hA
  cases hB
  exact heq_of_eq (congrArg (fun k => -k) (eq_of_heq h))

variable [FiniteDimensional ℂ E]

/-- The coefficient module of the existing column on an open. -/
private theorem columnObjectOnOpen (U : Opens Y) (p q : ℕ) :
    ((dolbeaultSheafComplex (E := E) Y p).X q).obj.obj (op U) =
      ModuleCat.of ℂ ((ofComplexManifold E ↥U).typeForms (F := ℂ) p q) := by
  rw [dolbeaultSheafComplex.eq_def, CochainComplex.of_X]
  change (dolbeaultFormsPresheaf (E := E) Y p q).obj (op U) = _
  rw [dolbeaultFormsPresheaf.eq_def]

/-- Evaluation of the actual vertical column differential in adjacent degrees. -/
private theorem columnDifferentialOnOpen (U : Opens Y) (p q : ℕ) :
    HEq (((dolbeaultSheafComplex (E := E) Y p).d q (q + 1)).hom.app (op U))
      (ModuleCat.ofHom ((ofComplexManifold E ↥U).delBarType (F := ℂ) p q)) := by
  rw [dolbeaultSheafComplex.eq_def]
  dsimp only [CochainComplex.of]
  rw [CochainComplex.of_d, dolbeaultSheafDifferential.eq_def]
  rfl

/-- The unsigned horizontal sheaf morphisms square to zero and anticommute with the
vertical differential of the existing Dolbeault columns. -/
@[blueprint "dolbeault_horizontal_relations"]
theorem dolbeaultSheafHorizontalRelations (p q : ℕ) :
    (dolbeaultSheafHorizontalDifferential (E := E) Y p q ≫
      dolbeaultSheafHorizontalDifferential (E := E) Y (p + 1) q = 0) ∧
    (dolbeaultSheafHorizontalDifferential (E := E) Y p q ≫
        (dolbeaultSheafComplex (E := E) Y (p + 1)).d q (q + 1) =
      -((dolbeaultSheafComplex (E := E) Y p).d q (q + 1) ≫
        dolbeaultSheafHorizontalDifferential (E := E) Y p (q + 1))) := by
  constructor
  · apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext'
    funext U
    change
      (dolbeaultSheafHorizontalDifferential (E := E) Y p q).hom.app U ≫
        (dolbeaultSheafHorizontalDifferential (E := E) Y (p + 1) q).hom.app U = 0
    have hSource := columnObjectOnOpen (E := E) Y U.unop p q
    have hMiddle := columnObjectOnOpen (E := E) Y U.unop (p + 1) q
    have hTarget := columnObjectOnOpen (E := E) Y U.unop (p + 1 + 1) q
    have hComposition := CategoryTheory.heq_comp hSource hMiddle hTarget
      (dolbeaultSheafHorizontalDifferential_app (E := E) Y U.unop p q)
      (dolbeaultSheafHorizontalDifferential_app (E := E) Y U.unop (p + 1) q)
    have hLocal :
        ModuleCat.ofHom (dolbeaultHorizontalOnOpen (E := E) Y U.unop p q) ≫
          ModuleCat.ofHom (dolbeaultHorizontalOnOpen (E := E) Y U.unop (p + 1) q) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro form
      exact dolbeaultHorizontalOnOpen_sq (E := E) Y U.unop p q form
    exact eq_of_heq
      (hComposition.trans ((heq_of_eq hLocal).trans (zero_heq hSource hTarget).symm))
  · apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext'
    funext U
    change
      (dolbeaultSheafHorizontalDifferential (E := E) Y p q).hom.app U ≫
          ((dolbeaultSheafComplex (E := E) Y (p + 1)).d q (q + 1)).hom.app U =
        -(((dolbeaultSheafComplex (E := E) Y p).d q (q + 1)).hom.app U ≫
          (dolbeaultSheafHorizontalDifferential (E := E) Y p (q + 1)).hom.app U)
    have hSource := columnObjectOnOpen (E := E) Y U.unop p q
    have hHorizontalMiddle := columnObjectOnOpen (E := E) Y U.unop (p + 1) q
    have hVerticalMiddle := columnObjectOnOpen (E := E) Y U.unop p (q + 1)
    have hTarget := columnObjectOnOpen (E := E) Y U.unop (p + 1) (q + 1)
    have hHorizontalFirst := CategoryTheory.heq_comp hSource hHorizontalMiddle hTarget
      (dolbeaultSheafHorizontalDifferential_app (E := E) Y U.unop p q)
      (columnDifferentialOnOpen (E := E) Y U.unop (p + 1) q)
    have hVerticalFirst := CategoryTheory.heq_comp hSource hVerticalMiddle hTarget
      (columnDifferentialOnOpen (E := E) Y U.unop p q)
      (dolbeaultSheafHorizontalDifferential_app (E := E) Y U.unop p (q + 1))
    have hLocal :
        ModuleCat.ofHom (dolbeaultHorizontalOnOpen (E := E) Y U.unop p q) ≫
            ModuleCat.ofHom ((ofComplexManifold E ↥U.unop).delBarType (F := ℂ) (p + 1) q) =
          -(ModuleCat.ofHom ((ofComplexManifold E ↥U.unop).delBarType (F := ℂ) p q) ≫
            ModuleCat.ofHom (dolbeaultHorizontalOnOpen (E := E) Y U.unop p (q + 1))) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro form
      exact dolbeaultHorizontalOnOpen_anticomm (E := E) Y U.unop p q form
    exact eq_of_heq
      (hHorizontalFirst.trans ((heq_of_eq hLocal).trans
        (neg_heq hSource hTarget hVerticalFirst).symm))

end HodgeAtoms
