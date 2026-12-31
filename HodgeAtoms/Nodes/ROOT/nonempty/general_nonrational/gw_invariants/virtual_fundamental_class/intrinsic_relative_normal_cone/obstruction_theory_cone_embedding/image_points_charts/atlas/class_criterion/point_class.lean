module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points_charts.atlas.class_criterion
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of

/-!
# Points of an embedded cone through classes of points of the Picard stack
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe t

variable {Base : Scheme.{0}} {X S C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
  {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
  {chartModel : CotangentNormalSheafCharts p baseMap}
  {localInclusions : RelativeConeLocalInclusions chartModel}
  {πC : StackInGroupoids.Hom C X} {ι : StackInGroupoids.Hom C chartModel.normal}
  {actC : HodgeAtoms.Cones.PointedContractingA1Action X C πC baseMap}

/-- Let an intrinsic normal cone be embedded, as a closed substack `V` over `X`, in a stack `W` over `X`, and
let `M` be a full functor from the total category of `W` to that of the Picard stack of an object `P` of the
derived category of sheaves on a big flat site, over the underlying schemes. Let `N` be objects isomorphic to
the images under `M` of the points of `W` given by the points of the normal sheaves of the embedding charts.
Let `z` be a point of `W` whose image in `X` comes, flat locally, from embedding charts with a given property.
Then `z` lies in `V` if and only if, flat locally, there are an embedding chart with this property and a point
of its normal cone, such that the class of the object `N` given by this point is the class of the image of
`z`, up to an isomorphism of the underlying points of the site. -/
theorem realizesIntrinsicConeDescent.prop_iff_exists_conePoint_pointClass
    (h : realizesIntrinsicConeDescent chartModel localInclusions πC ι actC)
    {S₀ : Scheme.{0}} (W : StackOver S₀) (V : ClosedSubstack W.X)
    (d : StackInGroupoids.Hom chartModel.normal W.X)
    (e : Bicategory.Equivalence C.toSchPseudofunctor V.toStack.toSchPseudofunctor)
    (comm : Nonempty ((e.hom ≫ (V.inclusionOver W).left :
      C.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor) ≅ ι ≫ d))
    (πW : StackInGroupoids.Hom W.X X)
    (over : Nonempty ((d ≫ πW : chartModel.normal.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
      chartModel.projection))
    (iCone : ∀ c : RelativeConeEmbeddingChart p,
      letI := c.isClosedImmersion
      Over.mk c.i.normalConeToBase ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj
        (op (⟨(Scheme.Hom.conormal c.i).obj, chartModel.conormalQC c⟩ : QuasicoherentSheaf c.U))).X)
    (hcone : ∀ (c : RelativeConeEmbeddingChart p) (T : Scheme.{0}) (t : T ⟶ _),
      (saturatedImage (localInclusions.j c).φ).prop ⟨op T⟩
          (((chartModel.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
            (((chartModel.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))) ↔
        ∃ z, z ≫ (iCone c).left = t)
    (Good : RelativeConeEmbeddingChart p → Prop)
    {S₁ : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S₁)ᵒᵖ) Cat.{0, 1}}
    [∀ T : Over S₁, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S₁ F)
    {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
    (hJ : J = (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
    [HasSheafify J AddCommGrpCat.{1}]
    [∀ U, HasWeakSheafify (J.over U) (Type 1)] [∀ U, (J.over U).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{1})]
    (P : DerivedCategory (Sheaf J AddCommGrpCat.{1}))
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat}
    (hP : IsPicardStackOf P Pic)
    (M : W.X.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck) [M.Full]
    (hM : M ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S₁ ≅
      Pseudofunctor.CoGrothendieck.forget W.X.toSchPseudofunctor)
    (N : ∀ (c : RelativeConeEmbeddingChart p) (T : Scheme.{0}),
      letI := c.isClosedImmersion
      (T ⟶ (((relativeSpecSymmetricAlgebraAddGrp c.U).obj
        (op (⟨(Scheme.Hom.conormal c.i).obj, chartModel.conormalQC c⟩ : QuasicoherentSheaf c.U))).X).left) →
        Pic.CoGrothendieck)
    (κ : ∀ (c : RelativeConeEmbeddingChart p) (T : Scheme.{0}) (t : T ⟶ _),
      Nonempty (M.obj ⟨T, (d.app ⟨op T⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection c.toSource).app
          ⟨op T⟩).toFunctor.obj (((chartModel.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
            (((chartModel.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))))⟩ ≅ N c T t))
    {T : Scheme.{0}} (z : W.X.toSchPseudofunctor.obj ⟨op T⟩)
    (hgood : ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃T' : Scheme.{0}⦄ (f : T' ⟶ T), R f →
      ∃ (c : RelativeConeEmbeddingChart p), Good c ∧ ∃ u : T' ⟶ c.U,
        Nonempty ((πW.app ⟨op T'⟩).toFunctor.obj ((W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z) ≅
          (c.toSource.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk u)))) :
    V.objects.prop ⟨op T⟩ z ↔ ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃T' : Scheme.{0}⦄ (f : T' ⟶ T), R f →
      let z' : W.X.toSchPseudofunctor.CoGrothendieck :=
        ⟨T', (W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z⟩
      ∃ (c : RelativeConeEmbeddingChart p), Good c ∧
        letI := c.isClosedImmersion
        ∃ (ν : T' ⟶ (Over.mk c.i.normalConeToBase).left)
          (ρ : (N c T' (ν ≫ (iCone c).left)).base ≅ (M.obj z').base),
          picardPointClass P hP (N c T' (ν ≫ (iCone c).left)) =
            ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.hom.op
              (picardPointClass P hP (M.obj z')) := by
  simp only [picardPointClass_eq]
  with_reducible
    exact h.prop_iff_exists_conePoint W V d e comm πW over iCone hcone Good site hJ P ((isPicardStackOf_iff _ _).1 hP) M
      hM N κ z hgood

end HodgeAtoms.Stack
