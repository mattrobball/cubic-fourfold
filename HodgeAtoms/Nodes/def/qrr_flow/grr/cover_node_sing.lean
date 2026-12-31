module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_pullback_ker
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.relativeSingularIdeal_eq_singularLocus
import StacksFrontier.AlgebraicGeometry.Curves.NodalLocality
import StacksFrontier.AlgebraicGeometry.Curves.NodalEtaleComposition
import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.Full
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

/-- On a prestable chart the inverse image of the ambient node centre is defined by the
relative singular ideal, including its scheme structure. -/
theorem qrrCoverNodeSing {C M : StackOver (Spec (CommRingCat.of ℂ))} {π : StackOver.Hom C M}
    (B : GWSmoothingAmbient π) (A : NodalSchemeChart π.left)
    {Z : Scheme.{0}} (j : Z ⟶ A.curve) [AlgebraicGeometry.IsClosedImmersion j]
    (u : StackInGroupoids.Hom (schemeStack Z) (StackOver.twoFibreProduct B.toTotal B.inc).X)
    (sq : IsTwoCartesian u (schemeStackMap j)
      (StackOver.twoFibreProductFst B.toTotal B.inc).left A.toCurve) :
    j.ker = Stacks.AlgebraicGeometry.relativeSingularIdeal A.family := by
  let := A.prestable
  let U : A.base.affineOpens → A.curve.Opens := fun V => A.family ⁻¹ᵁ V.val
  have hU : TopologicalSpace.IsOpenCover U :=
    Stacks.AffineAlgebraEquivalence.isOpenCover_preimage_affineOpens (Over.mk A.family)
  apply Scheme.IdealSheafData.ext_of_comap_openCover (A.curve.openCoverOfIsOpenCover U hU)
  intro V
  change A.base.affineOpens at V
  change j.ker.comap (U V).ι = (Stacks.AlgebraicGeometry.relativeSingularIdeal A.family).comap (U V).ι
  rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback j (isPullback_morphismRestrict j (U V)),
      Stacks.AlgebraicGeometry.relativeSingularIdeal_comap_etale]
  let T : Scheme.{0} := (U V).toScheme
  let f : T ⟶ Spec (.of Γ(A.base, V)) := (A.family ∣_ V.val) ≫ V.property.isoSpec.hom
  let : T.Over (Spec (.of Γ(A.base, V))) := OverClass.ofHom f
  have : AtWorstNodalOfRelativeDimensionOne (T ↘ Spec (.of Γ(A.base, V))) :=
    (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
      V.property.isoSpec.hom).mpr
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := A.family ∣_ V.val))
  have : SyntomicOfRelativeDimension 1 (T ↘ Spec (.of Γ(A.base, V))) :=
    (‹AtWorstNodalOfRelativeDimensionOne (T ↘ Spec (.of Γ(A.base, V)))›).syntomic
  refine (gwSmoothingAmbient_nodalChart_pullback_ker_eq_singularLocus B A j u sq V).trans ?_
  refine (relativeSingularIdeal_eq_singularLocus Γ(A.base, V) T).symm.trans ?_
  change Stacks.AlgebraicGeometry.relativeSingularIdeal ((A.family ∣_ V.val) ≫ V.property.isoSpec.hom) =
    Stacks.AlgebraicGeometry.relativeSingularIdeal ((A.family ⁻¹ᵁ V.val).ι ≫ A.family)
  rw [← morphismRestrict_ι, Stacks.AlgebraicGeometry.relativeSingularIdeal_comp_etale_base,
    Stacks.AlgebraicGeometry.relativeSingularIdeal_comp_etale_base]

end HodgeAtoms
