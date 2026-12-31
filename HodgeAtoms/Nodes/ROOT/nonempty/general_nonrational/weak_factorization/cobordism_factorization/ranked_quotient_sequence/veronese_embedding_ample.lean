module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import Oka.AlgebraicGeometry.Modules.Coherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.symmetric_power_is_coherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.immersion_projective_bundle_ample
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms

/-- For a closed immersion of `W` into `P(E)` over the base, the composite with the quadratic
Veronese map is a closed immersion into the relative `Proj` of `Sym (Sym² E)` over the base, and
the pullback of `𝒪(1)` along it is relatively ample. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.veronese_embedding_ample"]
theorem exists_relativelyAmple_of_veronese_embedding {S W : Scheme.{0}}
    [SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf S.sheaf))]
    (E : S.Modules) [SheafOfModules.IsCoherent E] [E.IsQuasicoherent]
    (w : W ⟶ S) [QuasiCompact w] (f : W ⟶ E.projectiveBundle) [IsClosedImmersion f]
    (hf : f ≫ E.projectiveBundleπ = w) :
    let D₀ : QuasicoherentSheaf S := ⟨E, ‹E.IsQuasicoherent›⟩
    let D₂ : QuasicoherentSheaf S :=
      ⟨(SheafOfModules.symmetricPower S.sheaf 2).obj E, inferInstance⟩
    let A := ((gradedSymmetricAlgebra S).obj D₂).obj
    let i : W ⟶ A.relativeProj :=
      (f ≫ quadraticVeroneseMap D₀) ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
    IsClosedImmersion i ∧ i ≫ A.relativeProjToBase = w ∧
      ∃ L : InvertibleSheaf W,
        Nonempty (L.obj ≅ (Scheme.Modules.pullback i).obj (A.relativeProjTwistingSheaf 1)) ∧
          IsSheafRelativelyAmple w L := by
  intro D₀ D₂ A i
  have : IsClosedImmersion (quadraticVeroneseMap D₀) :=
    quadraticVeroneseMap_isClosedImmersion D₀
  have : IsClosedImmersion (f ≫ quadraticVeroneseMap D₀) := inferInstance
  have hi : IsClosedImmersion i := inferInstance
  have hover : i ≫ A.relativeProjToBase = w := by
    change ((f ≫ quadraticVeroneseMap D₀) ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom) ≫
      ((gradedSymmetricAlgebra S).obj D₂).obj.relativeProjToBase = w
    rw [Category.assoc, Stack.projectiveBundleIsoRelativeProj_toBase, Category.assoc,
      quadraticVeroneseMap_overBase D₀]
    exact hf
  have : SheafOfModules.IsCoherent D₂.obj := symmetricPower_isCoherent E 2
  have : D₂.obj.IsFiniteType := inferInstance
  let j : W ⟶ projectiveBundle S D₂.obj := i
  have : IsImmersion j := inferInstanceAs (IsImmersion i)
  let L : InvertibleSheaf W :=
    (InvertibleSheaf.pullback j).obj (projectiveBundle.twistingSheaf S D₂.obj 1)
  have e : L.obj ≅ (Scheme.Modules.pullback j).obj
      (projectiveBundle.twistingSheaf S D₂.obj 1).obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj j _)
  refine ⟨hi, hover, L, ⟨e⟩, ?_⟩
  exact isSheafRelativelyAmple_of_immersion_projectiveBundle D₂ w j hover L e

end HodgeAtoms
