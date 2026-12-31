module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Faithfully flat reflection of zero, epimorphisms, and exactness for quasi-coherent modules

Using `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_isStack_fpqcTopology`, pullback along an
fpqc covering morphism `f : Y ⟶ X` reflects `IsZero`, `Epi`, and (when `Flat f`) exactness of
short complexes of quasi-coherent `𝒪_X`-modules.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A quasi-coherent module whose pullback along an fpqc covering morphism `f : Y ⟶ X` is zero
is itself zero. -/
theorem isZero_of_pullback_fpqc {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : Sieve.ofArrows (fun _ : PUnit.{1} => Y) (fun _ => f) ∈ Scheme.fpqcTopology X)
    (M : X.Modules) [M.IsQuasicoherent]
    (h0 : IsZero ((Scheme.Modules.pullback f).obj M)) :
    IsZero M := by
  haveI := Descent.qcohPseudofunctor.isEquivalence_toDescentData
    (f := fun _ : PUnit.{1} => f) hf
  let F := Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => f)
  let Mq : ObjectProperty.FullSubcategory (SheafOfModules.isQuasicoherent X.ringCatSheaf) :=
    ⟨M, inferInstance⟩
  have hId : (𝟙 Mq : Mq ⟶ Mq) = 0 := by
    apply F.map_injective
    ext i
    have hObj : ((F.obj Mq).obj i).obj = (Scheme.Modules.pullback f).obj M :=
      Descent.qcohPseudofunctor_map_toFunctor_obj_obj f.op.toLoc Mq
    apply ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι).map_injective
    have h0' : IsZero ((F.obj Mq).obj i).obj := h0.of_iso (eqToIso hObj)
    exact h0'.eq_of_src _ _
  rw [IsZero.iff_id_eq_zero]
  exact congrArg (fun φ => ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι).map φ) hId

/-- A morphism `g : M ⟶ N` of quasi-coherent modules on `X` whose pullback along an fpqc covering
morphism `f : Y ⟶ X` is an epimorphism is itself an epimorphism. -/
theorem epi_of_pullback_fpqc {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : Sieve.ofArrows (fun _ : PUnit.{1} => Y) (fun _ => f) ∈ Scheme.fpqcTopology X)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N)
    (hEpi : Epi ((Scheme.Modules.pullback f).map g)) :
    Epi g := by
  haveI : (cokernel g).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_cokernel g
  have h0pb : IsZero ((Scheme.Modules.pullback f).obj (cokernel g)) := by
    have hIso : (Scheme.Modules.pullback f).obj (cokernel g) ≅
        cokernel ((Scheme.Modules.pullback f).map g) :=
      PreservesCokernel.iso (Scheme.Modules.pullback f) g
    exact (Limits.isZero_cokernel_of_epi ((Scheme.Modules.pullback f).map g)).of_iso hIso
  have h0 : IsZero (cokernel g) := isZero_of_pullback_fpqc f hf (cokernel g) h0pb
  exact Preadditive.epi_of_isZero_cokernel g h0

/-- A short complex `S` of quasi-coherent modules on `X` whose pullback along a flat fpqc covering
morphism `f : Y ⟶ X` is exact is itself exact. -/
theorem shortComplex_exact_of_pullback_fpqc {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    (hf : Sieve.ofArrows (fun _ : PUnit.{1} => Y) (fun _ => f) ∈ Scheme.fpqcTopology X)
    (S : ShortComplex X.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (hEx : (S.map (Scheme.Modules.pullback f)).Exact) :
    S.Exact := by
  haveI : (kernel S.g).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_kernel S.g
  haveI : S.homology.IsQuasicoherent := by
    -- `S.homology` is the cokernel of `S.toCycles : S.X₁ ⟶ kernel S.g` (up to canonical iso).
    have hIso : S.homology ≅ cokernel (kernel.lift S.g S.f S.zero) :=
      (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel S).homologyIso
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso hIso.symm
      (AlgebraicGeometry.Scheme.Modules.isQuasicoherent_cokernel (kernel.lift S.g S.f S.zero))
  have h0pb : IsZero ((Scheme.Modules.pullback f).obj S.homology) := by
    have hIso : (Scheme.Modules.pullback f).obj S.homology ≅
        (S.map (Scheme.Modules.pullback f)).homology :=
      (S.mapHomologyIso (Scheme.Modules.pullback f)).symm
    exact ((ShortComplex.exact_iff_isZero_homology _).1 hEx).of_iso hIso
  have h0 : IsZero S.homology := isZero_of_pullback_fpqc f hf S.homology h0pb
  exact (ShortComplex.exact_iff_isZero_homology S).2 h0

end HodgeAtoms
