module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.LocalExactness
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms_is_sheaf

public section

open CategoryTheory TopologicalSpace Opposite TauCeti Set
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped Manifold ContDiff TauCeti.ComplexManifold

/-- The native model-space primitive restricts to a section of the project complex, and its
differential agrees with the prescribed section when their pointwise values agree. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.restrict_model_primitive"]
theorem HodgeAtoms.dolbeaultLocalExactness_restrictModelPrimitive
    (n p r : ℕ) (U : Opens (Fin n → ℂ))
    (α : ((HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) (Fin n → ℂ) p).X
      (r + 1)).obj.obj (op U))
    (V : Opens (Fin n → ℂ)) (hVU : V ≤ U)
    (f : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ (p + r))
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) p r)
    (heq : ∀ x : V, ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)).delBar f).val x =
      α.val.val ⟨x, hVU x.property⟩) :
    ∃ β : ((HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) (Fin n → ℂ) p).X r).obj.obj (op V),
      (∀ x : V, β.val.val x = f.val x) ∧
      ((HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) (Fin n → ℂ) p).d r (r + 1)).hom.app (op V) β =
        ((HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) (Fin n → ℂ) p).X (r + 1)).obj.map (homOfLE hVU).op α := by
  -- The sections are Tau Ceti's typed forms; restrict the typed form of `f` to `V`.
  let M := Fin n → ℂ
  let D := HodgeAtoms.dolbeaultSheafComplex (E := M) M p
  let J := SmoothAlmostComplexStructure.ofComplexManifold M M
  let JV := SmoothAlmostComplexStructure.ofComplexManifold M V
  let φ : J.typeForms (F := ℂ) p r := ⟨f, (J.mem_typeForms p r f).mpr hf⟩
  have hincl : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (Subtype.val : ↥V → M) := contMDiff_subtypeVal
  have hph : IsPseudoholomorphic JV J (Subtype.val : ↥V → M) :=
    isPseudoholomorphic_ofComplexManifold_subtype_val V
  let φV : JV.typeForms (F := ℂ) p r :=
    SmoothAlmostComplexStructure.mpullbackType (F := ℂ) hincl hph p r φ
  refine ⟨φV, ?_, ?_⟩
  · intro x
    change (φV.1.1 x : M [⋀^Fin (p + r)]→L[ℝ] ℂ) = f.val x
    rw [SmoothAlmostComplexStructure.coe_mpullbackType (F := ℂ) hincl hph p r φ]
    exact SmoothForm.coe_mpullback_subtype_val_apply (I := 𝓘(ℝ, M)) (F := ℂ) f x
  · have hD :
        (D.d r (r + 1)).hom.app (op V) φV =
          (ofComplexManifold M V).delBarType (F := ℂ) p r φV := by
      simp only [D, HodgeAtoms.dolbeaultSheafComplex, CochainComplex.of_d]
      rfl
    have hmap :
        (D.X (r + 1)).obj.map (homOfLE hVU).op α =
          ((HodgeAtoms.dolbeaultFormsPresheaf (E := M) M p (r + 1)).map
            (homOfLE hVU).op).hom α := by
      simp only [D, HodgeAtoms.dolbeaultSheafComplex]
      rfl
    rw [hD, hmap]
    apply Subtype.ext
    apply Subtype.ext
    funext x
    refine Eq.trans ?_
      (HodgeAtoms.dolbeaultFormsPresheaf_map_value (E := M) M p (r + 1) U V hVU α x).symm
    change ((JV.delBarType p r φV).1.1 x : M [⋀^Fin (p + r + 1)]→L[ℝ] ℂ) = α.1.1 ⟨x.1, hVU x.2⟩
    rw [SmoothAlmostComplexStructure.delBarType_mpullbackType JV hincl hph p r φ,
      SmoothAlmostComplexStructure.coe_mpullbackType (F := ℂ) hincl hph p (r + 1)
        (J.delBarType p r φ),
      SmoothAlmostComplexStructure.coe_delBarType,
      SmoothForm.coe_mpullback, TauCeti.mpullback_subtype_val_apply]
    exact heq x
