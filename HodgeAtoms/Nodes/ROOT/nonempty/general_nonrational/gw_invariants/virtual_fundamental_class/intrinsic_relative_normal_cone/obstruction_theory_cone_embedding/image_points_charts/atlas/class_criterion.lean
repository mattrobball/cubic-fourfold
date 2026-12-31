module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points_charts.atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class.derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class.derived.iff_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points_charts

/-!
# Points of an embedded cone through classes of the points of the normal cones of charts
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
theorem realizesIntrinsicConeDescent.prop_iff_exists_conePoint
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
    (hP : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{1})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{1})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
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
          derivedPicardStackClass P hP (N c T' (ν ≫ (iCone c).left)).base (N c T' (ν ≫ (iCone c).left)).fiber =
            ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.hom.op
              (derivedPicardStackClass P hP (M.obj z').base (M.obj z').fiber) := by
  have key := V.prop_iff_exists_derivedPicardStackClass_eq site hJ P hP M hM
    (I := fun T' => Σ c : {c : RelativeConeEmbeddingChart p // Good c},
      letI := c.1.isClosedImmersion
      T' ⟶ (Over.mk c.1.i.normalConeToBase).left)
    (fun T' i => (d.app ⟨op T'⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection i.1.1.toSource).app
          ⟨op T'⟩).toFunctor.obj (((chartModel.equivariant i.1.1).φ.app ⟨op T'⟩).toFunctor.obj
            (((chartModel.atlas i.1.1).app ⟨op T'⟩).toFunctor.obj
              (ULift.up (Discrete.mk (i.2 ≫ (iCone i.1.1).left)))))))
    (fun T' i => (V.mem_iff_of_equivalence_image W ι d e comm T' _).mpr
      ⟨_, (h.chart_mem_iff i.1.1 T' _).mp ((hcone i.1.1 T' _).mpr ⟨i.2, rfl⟩), ⟨Iso.refl _⟩⟩)
    (fun T' i => N i.1.1 T' (i.2 ≫ (iCone i.1.1).left)) (fun T' i => κ i.1.1 T' _) z ?_
  · refine key.trans ⟨fun ⟨R, hR, H⟩ => ⟨R, hR, fun T' f hf => ?_⟩, fun ⟨R, hR, H⟩ => ⟨R, hR, fun T' f hf => ?_⟩⟩
    · obtain ⟨⟨⟨c, hc⟩, ν⟩, ρ, hρ⟩ := H f hf
      exact ⟨c, hc, ν, ρ, hρ⟩
    · obtain ⟨c, hc, ν, ρ, hρ⟩ := H f hf
      exact ⟨⟨⟨c, hc⟩, ν⟩, ρ, hρ⟩
  · intro hz
    obtain ⟨R, hR, hc⟩ := hgood
    have hloc : ∀ ⦃T' : Scheme.{0}⦄ (f : T' ⟶ T), R f → ∃ R' ∈ Scheme.fppfTopology T',
        ∀ ⦃T'' : Scheme.{0}⦄ (g : T'' ⟶ T'), R' g → ∃ i : (Σ c : {c : RelativeConeEmbeddingChart p // Good c},
          letI := c.1.isClosedImmersion
          T'' ⟶ (Over.mk c.1.i.normalConeToBase).left), Nonempty ((d.app ⟨op T''⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection i.1.1.toSource).app
          ⟨op T''⟩).toFunctor.obj (((chartModel.equivariant i.1.1).φ.app ⟨op T''⟩).toFunctor.obj
            (((chartModel.atlas i.1.1).app ⟨op T''⟩).toFunctor.obj
              (ULift.up (Discrete.mk (i.2 ≫ (iCone i.1.1).left)))))) ≅
                (W.X.toSchPseudofunctor.map (g ≫ f).op.toLoc).toFunctor.obj z) := by
      intro T' f hf
      obtain ⟨c, hgc, u, hu⟩ := hc f hf
      have := V.isClosedUnderMapObj
      have hz' := V.objects.map_obj hz f.op.toLoc
      obtain ⟨R', hR', H⟩ := (h.image_mem_iff_atlas W V d e comm πW over c (iCone c) (hcone c) T' _ u hu).mp hz'
      refine ⟨R', hR', fun T'' g hg => ?_⟩
      obtain ⟨ν, -, ⟨j⟩⟩ := H g hg
      exact ⟨⟨⟨c, hgc⟩, ν⟩, ⟨j ≪≫ ((Cat.Hom.toNatIso
        (W.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc)).app z).symm⟩⟩
    choose! R' hR' H using hloc
    refine ⟨Sieve.bind R.1 fun _ f _ => R' f, Scheme.fppfTopology.bind_covering hR fun _ f hf => hR' f hf, ?_⟩
    rintro T'' _ ⟨T', g, f, hf, hg, rfl⟩
    exact H f hf g hg

end HodgeAtoms.Stack
