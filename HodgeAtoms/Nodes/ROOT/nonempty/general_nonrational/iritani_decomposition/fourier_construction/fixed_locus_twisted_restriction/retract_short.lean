module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import StacksFrontier.CategoryTheory.Triangulated.ZeroRetract
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms
universe w v u

/-- A two-term retract of a derived object with vanishing negative first homology
resolves the image of the induced degree-zero idempotent. -/
theorem bigJFixed_retract_shortExact {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A]
    (C : CochainComplex A ℤ) (hm : IsZero (C.X (-2))) (hp : IsZero (C.X 1))
    (K : DerivedCategory A) (hv : IsZero ((DerivedCategory.homologyFunctor A (-1)).obj K))
    (e : K ⟶ K) (i : DerivedCategory.Q.obj C ⟶ K) (p : K ⟶ DerivedCategory.Q.obj C)
    (hi : i ≫ p = 𝟙 _) (he : p ≫ i = e) :
    ∃ (f : C.X (-1) ⟶ C.X 0)
      (g : C.X 0 ⟶ image ((DerivedCategory.homologyFunctor A 0).map e))
      (h : f ≫ g = 0), (ShortComplex.mk f g h).ShortExact := by
  let H := DerivedCategory.homologyFunctor A 0
  let r : Retract (DerivedCategory.Q.obj C) K := ⟨i, p, hi⟩
  have hx : C.ExactAt (-1) := by
    apply (C.exactAt_iff_isZero_homology (-1)).mpr
    have h := Stacks.CategoryTheory.Limits.IsZero.of_retract hv
      (r.map (DerivedCategory.homologyFunctor A (-1)))
    exact h.of_iso (((DerivedCategory.homologyFunctorFactors A (-1)).app C).symm)
  have hs := C.shortExact_mk_fromOpcycles_pOpcycles (-1) 0 (by decide) hx
  have ht : H.map i ≫ H.map p = 𝟙 _ := by rw [← H.map_comp, hi, H.map_id]
  have : Epi (H.map p) := epi_of_epi_fac ht
  have : Mono (H.map i) := mono_of_mono_fac ht
  have : StrongEpi (H.map p) := strongEpi_of_epi _
  let a := image.isoStrongEpiMono (H.map p) (H.map i)
    (show H.map p ≫ H.map i = H.map e by rw [← H.map_comp, he])
  exact exists_shortExact_of_iso hs
    (C.pOpcyclesIso (-2) (-1) (by simp) (hm.eq_of_src _ _)) (Iso.refl _)
    (a.symm ≪≫ (DerivedCategory.homologyFunctorFactors A 0).app C ≪≫
      C.isoHomologyι 0 1 (by simp) (hp.eq_of_tgt _ _))

end HodgeAtoms
