module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.conormal_atlas_flat_membership
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Changing the source by an equivalence keeps the immersion and its cone points. -/
theorem markedAtlasMembership
    {B : Scheme.{0}} {X Y S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y S}
    {u : StackInGroupoids.Hom X (schemeStack B)} {v : StackInGroupoids.Hom Y (schemeStack B)}
    {M : CotangentNormalSheafCharts p u} {N : CotangentNormalSheafCharts q v}
    (I : RelativeConeLocalInclusions M) (J : RelativeConeLocalInclusions N)
    (e : Bicategory.Equivalence X.toSchPseudofunctor Y.toSchPseudofunctor)
    (a : @CategoryTheory.Iso (X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := X.toSchPseudofunctor) (G := S.toSchPseudofunctor))
      p (Pseudofunctor.StrongTrans.vcomp e.hom q)) (c : RelativeConeEmbeddingChart p) :
    let l : (schemeStack c.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := c.toSource
    let w : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor := q
    let d : RelativeConeEmbeddingChart q :=
      { U := c.U
        toSource := l ≫ e.hom
        etale := (isRepresentableWith_vcomp_equivalence_hom_iff _ e c.toSource).mp c.etale
        P := c.P
        toTarget := c.toTarget
        smooth := c.smooth
        i := c.i
        isClosedImmersion := c.isClosedImmersion
        overTarget := c.overTarget ≪≫ Bicategory.whiskerLeftIso l a ≪≫ (α_ l e.hom w).symm }
    letI := c.isClosedImmersion
    ∀ (T : Scheme.{0}) (t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X.left),
      (saturatedImage (I.j c).φ).prop ⟨op T⟩
        (((M.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
          (((M.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))) ↔
      (saturatedImage (J.j d).φ).prop ⟨op T⟩
        (((N.equivariant d).φ.app ⟨op T⟩).toFunctor.obj
          (((N.atlas d).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))) := by
  intro l w d
  let := c.isClosedImmersion
  intro T t
  let A := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X
  let r : Over.mk (t ≫ A.hom) ⟶ A := Over.homMk t rfl
  exact (I.atlas_mem_iff_degreeOne c _ r).trans (J.atlas_mem_iff_degreeOne d _ r).symm

end HodgeAtoms.Stack
