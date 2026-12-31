module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry (QuasicoherentSheaf FiniteLocallyFreeSheaf)
open TauCeti.AlgebraicGeometry.Descent (qcohPseudofunctor)

namespace HodgeAtoms.VectorGroupScheme

/-- For actual `O_X`-modules `M` and `N` that are finite locally free, morphisms between their
pullbacks satisfy descent for the fppf topology on schemes over `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sheaf_of_modules.sections_is_sheaf.finite_locally_free_morphism_descent"]
theorem finiteLocallyFree_presheafHom_isSheaf (X : Scheme)
    (M N : X.Modules) (hM : Scheme.Modules.isFiniteLocallyFree X M)
    (hN : Scheme.Modules.isFiniteLocallyFree X N) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over X)
      ((Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁).presheafHom
        (S := X) M N) := by
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨M, hM⟩
  let F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨N, hN⟩
  let E' : QuasicoherentSheaf X :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
  let F' : QuasicoherentSheaf X :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj F
  have hTopology : Scheme.fppfTopology.over X ≤ Scheme.fpqcTopology.over X := by
    intro T R hR
    rw [GrothendieckTopology.mem_over_iff] at hR ⊢
    exact Scheme.fppfTopology_le_fpqcTopology T.left hR
  have hQ : Presheaf.IsSheaf (Scheme.fpqcTopology.over X)
      (qcohPseudofunctor.presheafHom E' F') :=
    Pseudofunctor.IsPrestack.isSheaf (F := qcohPseudofunctor)
      (J := Scheme.fpqcTopology) E' F'
  have hQ' : Presheaf.IsSheaf (Scheme.fppfTopology.over X)
      (qcohPseudofunctor.presheafHom E' F') :=
    Presheaf.IsSheaf.of_le hTopology hQ
  let η : ((Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁).presheafHom
        (S := X) M N) ≅ qcohPseudofunctor.presheafHom E' F' :=
    NatIso.ofComponents
      (fun _ ↦ Equiv.toIso {
        toFun := fun φ ↦ ObjectProperty.homMk φ
        invFun := fun φ ↦ φ.hom
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
      }) (by intros; rfl)
  rw [isSheaf_iff_isSheaf_of_type] at hQ'
  rw [isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_iso (Scheme.fppfTopology.over X) η.symm hQ'

end HodgeAtoms.VectorGroupScheme
