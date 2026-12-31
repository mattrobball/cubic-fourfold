module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.cycles
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Homology of the image of a complex under a functor exact on some objects
-/

public section

open CategoryTheory Limits

namespace HodgeAtoms

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- A left exact functor which is exact on the short exact sequences of objects in `P` preserves
the cokernels of maps between objects in `P`. -/
theorem preservesCokernel_of_exact_on (R : A ⥤ B) [R.PreservesZeroMorphisms]
    [PreservesFiniteLimits R] (P : ObjectProperty A) [P.IsClosedUnderKernels]
    [P.IsClosedUnderCokernels]
    (hR : ∀ E : ShortComplex A, E.ShortExact → P E.X₁ → P E.X₂ → P E.X₃ → Epi (R.map E.g))
    {X Y : A} (f : X ⟶ Y) (hX : P X) (hY : P Y) : PreservesColimit (parallelPair f 0) R := by
  let π := cokernel.π f
  let i := kernel.ι π
  let e : X ⟶ kernel π := kernel.lift π f (cokernel.condition f)
  have he : e ≫ i = f := kernel.lift_ι _ _ _
  have hC : P (cokernel f) := P.prop_cokernel f hX hY
  have hI : P (kernel π) := P.prop_kernel π hY hC
  have hK : P (kernel e) := P.prop_kernel e hX hI
  have hee : Epi e := inferInstanceAs (Epi (Abelian.factorThruImage f))
  -- the two short exact sequences
  have h₁ : (ShortComplex.mk (kernel.ι e) e (kernel.condition e)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel e) }
  have h₂ : (ShortComplex.mk i π (kernel.condition π)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
  have hRe : Epi (R.map e) := hR _ h₁ hK hX hI
  have hRπ : Epi (R.map π) := hR _ h₂ hI hY hC
  have hx := h₂.exact.map_of_mono_of_preservesKernel R (inferInstanceAs (Mono i)) inferInstance
  have w : R.map f ≫ R.map π = 0 := by
    rw [← R.map_comp, cokernel.condition, R.map_zero]
  have hx' : (ShortComplex.mk (R.map f) (R.map π) w).Exact := by
    let φ : ShortComplex.mk (R.map f) (R.map π) w ⟶
        (ShortComplex.mk i π (kernel.condition π)).map R :=
      { τ₁ := R.map e
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := ((R.map_comp e i).symm.trans (congrArg R.map he)).trans (Category.comp_id _).symm
        comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
    have : Epi φ.τ₁ := hRe
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hx
  have : Epi (ShortComplex.mk (R.map f) (R.map π) w).g := hRπ
  exact preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
    ((CokernelCofork.isColimitMapCoconeEquiv _ R).symm hx'.gIsCokernel)

/-- A left exact functor which is exact on the short exact sequences of objects in `P` preserves
the homology of complexes with terms in `P`. -/
theorem preservesLeftHomologyOf_of_exact_on (R : A ⥤ B) [R.PreservesZeroMorphisms]
    [PreservesFiniteLimits R] (P : ObjectProperty A) [P.IsClosedUnderKernels]
    [P.IsClosedUnderCokernels]
    (hR : ∀ E : ShortComplex A, E.ShortExact → P E.X₁ → P E.X₂ → P E.X₃ → Epi (R.map E.g))
    (S : ShortComplex A) (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃) :
    R.PreservesLeftHomologyOf S := by
  let h := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel S
  have hK : P h.K := P.prop_kernel S.g h₂ h₃
  have : h.IsPreservedBy R :=
    { g := inferInstance
      f' := preservesCokernel_of_exact_on R P hR h.f' h₁ hK }
  exact Functor.PreservesLeftHomologyOf.mk' R h

/-- Let `F` have the right adjoint `R` and let `D` be a complex. If `L` preserves homology and `R`
preserves the homology of `L D`, then the homology of `R L D` is `R L` of the homology of `D`, and
the counit at the homology of `D` is induced by the counits at the terms of `D`. -/
theorem exists_homology_iso_of_adjunction {X U : Type*} [Category* X] [Category* U] [Abelian X]
    [Abelian U] (F L : X ⥤ U) (R : U ⥤ X) (adj : F ⊣ R) [L.Additive] [R.Additive]
    [L.PreservesHomology] (D : CochainComplex X ℤ) (n : ℤ)
    [R.PreservesLeftHomologyOf (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj D).sc n)] :
    let J := (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj D)
    ∃ χ : J.homology n ≅ R.obj (L.obj (D.homology n)),
      IsInducedOnHomology F L J D n (adj.counit.app (L.obj (D.X n)))
        (F.map χ.hom ≫ adj.counit.app (L.obj (D.homology n))) := by
  intro J
  let C := (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj D
  let z : J.cycles n ≅ R.obj (L.obj (D.cycles n)) :=
    (C.sc n).mapCyclesIso R ≪≫ R.mapIso ((D.sc n).mapCyclesIso L)
  let χ : J.homology n ≅ R.obj (L.obj (D.homology n)) :=
    (C.sc n).mapHomologyIso R ≪≫ R.mapIso ((D.sc n).mapHomologyIso L)
  have hz : z.hom ≫ R.map (L.map (D.iCycles n)) = J.iCycles n := by
    have h₁ : R.map ((D.sc n).mapCyclesIso L).hom ≫ R.map (L.map (D.iCycles n)) =
        R.map (C.iCycles n) :=
      (R.map_comp _ _).symm.trans (congrArg R.map ((D.sc n).mapCyclesIso_hom_iCycles L))
    exact (Category.assoc _ _ _).trans ((congrArg (((C.sc n).mapCyclesIso R).hom ≫ ·) h₁).trans
      ((C.sc n).mapCyclesIso_hom_iCycles R))
  have hχ : J.homologyπ n ≫ χ.hom = z.hom ≫ R.map (L.map (D.homologyπ n)) := by
    have h₁ : R.map (C.homologyπ n) ≫ R.map ((D.sc n).mapHomologyIso L).hom =
        R.map ((D.sc n).mapCyclesIso L).hom ≫ R.map (L.map (D.homologyπ n)) :=
      (R.map_comp _ _).symm.trans ((congrArg R.map
        (homologyπ_comp_mapHomologyIso_hom (D.sc n) L)).trans (R.map_comp _ _))
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ R.map ((D.sc n).mapHomologyIso L).hom)
        (homologyπ_comp_mapHomologyIso_hom (C.sc n) R)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (((C.sc n).mapCyclesIso R).hom ≫ ·) h₁).trans
      (Category.assoc _ _ _).symm)
  refine ⟨χ, isInducedOnHomology_iff.mpr
    ⟨F.map z.hom ≫ adj.counit.app (L.obj (D.cycles n)), ?_, ?_⟩⟩
  · have h := adj.counit.naturality (L.map (D.iCycles n))
    dsimp only [Functor.comp_map, Functor.id_map] at h
    rw [Category.assoc]
    refine (congrArg (F.map z.hom ≫ ·) h.symm).trans ?_
    rw [← Category.assoc, ← F.map_comp, hz]
  · have h := adj.counit.naturality (L.map (D.homologyπ n))
    dsimp only [Functor.comp_map, Functor.id_map] at h
    rw [← Category.assoc, ← F.map_comp, hχ, F.map_comp, Category.assoc, Category.assoc]
    exact congrArg (F.map z.hom ≫ ·) h

end HodgeAtoms
