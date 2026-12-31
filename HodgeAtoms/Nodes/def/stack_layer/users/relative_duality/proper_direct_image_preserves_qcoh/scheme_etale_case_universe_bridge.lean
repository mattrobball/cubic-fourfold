module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe w p

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- Quasi-coherent cohomology of the class of a cochain complex in a derived
category depends only on the homology of the underlying complex, for any choice
of `HasDerivedCategory` instance. -/
theorem homologyIn_Q_iff_complexHomology
    {A : Type (w + 1)} [Category.{w, w + 1} A] [Abelian A]
    (i : HasDerivedCategory.{p} A) (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    (X : CochainComplex A ℤ) :
    @DerivedCategory.homologyIn _ _ _ i P ((@DerivedCategory.Q _ _ _ i).obj X) ↔
      ∀ n : ℤ, P ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n).obj X) := by
  constructor
  · intro h n
    exact P.prop_of_iso
      ((@DerivedCategory.homologyFunctorFactors A _ _ i n).app X)
      ((@DerivedCategory.homologyIn_iff A _ _ i P _).mp h n)
  · intro h
    apply (@DerivedCategory.homologyIn_iff A _ _ i P _).mpr
    intro n
    exact P.prop_of_iso
      ((@DerivedCategory.homologyFunctorFactors A _ _ i n).app X).symm
      (h n)

/-- The homology at a fixed degree of the unbounded total direct image of the
class of a cochain complex does not depend, up to isomorphism in the target
module category, on the `HasDerivedCategory` instances chosen on source and
target: the `.{w}` instances and the standard `.{w + 1}` instances give
isomorphic homology objects. -/
theorem unboundedTotalDirectImage_homology_Q_obj_iso
    (φ : Sheaf.RingedToposMorphism R S)
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (iS : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)))
    (iR : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (jS : HasDerivedCategory.{w + 1} (SheafOfModules.{w} (ringCatSheaf S)))
    (jR : HasDerivedCategory.{w + 1} (SheafOfModules.{w} (ringCatSheaf R)))
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) (n : ℤ) :
    Nonempty
      ((@DerivedCategory.homologyFunctor _ _ _ jR n).obj
          ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ jS jR hAdd).obj
            ((@DerivedCategory.Q _ _ _ jS).obj X)) ≅
        (@DerivedCategory.homologyFunctor _ _ _ iR n).obj
          ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iS iR hAdd).obj
            ((@DerivedCategory.Q _ _ _ iS).obj X))) := by
  obtain ⟨_, _, I, i, hi, hI, h₁⟩ := @kinjective_computation _ _ _ _ _ _ _ _ φ iS iR X
  obtain ⟨_, _, _, _, _, _, h₂⟩ := @kinjective_computation _ _ _ _ _ _ _ _ φ jS jR X
  obtain ⟨_, c₁, _⟩ := h₁ I i hi hI
  obtain ⟨_, c₂, _⟩ := h₂ I i hi hI
  exact ⟨((@DerivedCategory.homologyFunctor _ _ _ jR n).mapIso c₂ ≪≫
      (@DerivedCategory.homologyFunctorFactors _ _ _ jR n).app _) ≪≫
    ((@DerivedCategory.homologyFunctor _ _ _ iR n).mapIso c₁ ≪≫
      (@DerivedCategory.homologyFunctorFactors _ _ _ iR n).app _).symm⟩

/-- If the unbounded total direct image of a morphism of small ringed topoi in
`Type w` preserves quasi-coherent cohomology for the `HasDerivedCategory.{w}`
instances on source and target, then it also does so for the standard
`HasDerivedCategory` instances, which live in universe `w + 1`. -/
theorem unboundedTotalDirectImage_homologyIn_std_of_small
    (φ : Sheaf.RingedToposMorphism R S)
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (iS : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)))
    (iR : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (hpres : ∀ M : @DerivedCategory _ _ _ iS,
      @DerivedCategory.homologyIn _ _ _ iS
          (SheafOfModules.isQuasicoherent (ringCatSheaf S)) M →
        @DerivedCategory.homologyIn _ _ _ iR
          (SheafOfModules.isQuasicoherent (ringCatSheaf R))
          ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iS iR hAdd).obj M)) :
    letI : HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf S)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf R)) :=
      HasDerivedCategory.standard _
    ∀ M : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)),
      DerivedCategory.homologyIn
          (SheafOfModules.isQuasicoherent (ringCatSheaf S)) M →
        DerivedCategory.homologyIn
          (SheafOfModules.isQuasicoherent (ringCatSheaf R))
          ((unboundedTotalDirectImage φ).obj M) := by
  intro M hM
  letI jS : HasDerivedCategory.{w + 1} (SheafOfModules.{w} (ringCatSheaf S)) :=
    HasDerivedCategory.standard _
  letI jR : HasDerivedCategory.{w + 1} (SheafOfModules.{w} (ringCatSheaf R)) :=
    HasDerivedCategory.standard _
  have hess : (@DerivedCategory.Q _ _ _ jS).EssSurj :=
    Localization.essSurj _ (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  obtain ⟨X, ⟨e⟩⟩ := hess.mem_essImage M
  have hQM : @DerivedCategory.homologyIn _ _ _ jS
      (SheafOfModules.isQuasicoherent (ringCatSheaf S))
      ((@DerivedCategory.Q _ _ _ jS).obj X) :=
    (@DerivedCategory.homologyIn _ _ _ jS
      (SheafOfModules.isQuasicoherent (ringCatSheaf S))).prop_of_iso e.symm hM
  have hX : ∀ n : ℤ, (SheafOfModules.isQuasicoherent (ringCatSheaf S))
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).obj X) :=
    (homologyIn_Q_iff_complexHomology jS _ X).mp hQM
  have hQX : @DerivedCategory.homologyIn _ _ _ iS
      (SheafOfModules.isQuasicoherent (ringCatSheaf S))
      ((@DerivedCategory.Q _ _ _ iS).obj X) :=
    (homologyIn_Q_iff_complexHomology iS _ X).mpr hX
  have hOut := hpres _ hQX
  apply (@DerivedCategory.homologyIn_iff _ _ _ jR
    (SheafOfModules.isQuasicoherent (ringCatSheaf R)) _).mpr
  intro n
  have hnout := (@DerivedCategory.homologyIn_iff _ _ _ iR
    (SheafOfModules.isQuasicoherent (ringCatSheaf R)) _).mp hOut n
  obtain ⟨eIso⟩ := unboundedTotalDirectImage_homology_Q_obj_iso φ iS iR jS jR X n
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
    (((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ jS jR hAdd).mapIso e) |>
        (@DerivedCategory.homologyFunctor _ _ _ jR n).mapIso)
    ((SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso eIso.symm hnout)

end HodgeAtoms.Stack
