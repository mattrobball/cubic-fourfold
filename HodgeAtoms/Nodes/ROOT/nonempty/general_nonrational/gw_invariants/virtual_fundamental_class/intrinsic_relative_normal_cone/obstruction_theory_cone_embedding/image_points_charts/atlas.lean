module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.atlas_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points_charts

/-!
# Points of an embedded cone and points of the normal cone of one chart
-/

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A map to `T'` over `U` which is the identity on the underlying schemes. -/
private theorem hom_eq_of_isHomLift {U T : Scheme.{0}} (B : Over U) (g g' : T ⟶ U) (hB : B = Over.mk g)
    (φ : B ⟶ Over.mk g') [h : Functor.IsHomLift (Over.forget U) (𝟙 T) φ] : g = g' := by
  subst hB
  have h₁ : (𝟙 T : T ⟶ T) = φ.left :=
    IsHomLift.eq_of_isHomLift (Over.forget U) (a := Over.mk g) (b := Over.mk g') (𝟙 T) φ
  have h₂ : φ.left ≫ g' = g := Over.w φ
  exact ((Category.id_comp g').symm.trans ((congrArg (· ≫ g') h₁).trans h₂)).symm

/-- Isomorphic points of a scheme are equal. -/
private theorem schemePoint_eq_of_iso {Z T : Scheme.{0}} {x y : (schemeStack Z).toSchPseudofunctor.obj ⟨op T⟩}
    (i : x ≅ y) : x.down.as = y.down.as :=
  Discrete.eq_of_hom (X := x.down) (Y := y.down) i.hom

variable {Base : Scheme.{0}} {X S C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
  {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
  {chartModel : CotangentNormalSheafCharts p baseMap}
  {localInclusions : RelativeConeLocalInclusions chartModel}
  {πC : StackInGroupoids.Hom C X} {ι : StackInGroupoids.Hom C chartModel.normal}
  {actC : HodgeAtoms.Cones.PointedContractingA1Action X C πC baseMap}

/-- The atlas of the quotient of a chart lies over the chart: the point of the quotient given by a point `t` of
the normal sheaf lies over the projection of `t`. -/
private theorem atlas_toBase (localInclusions : RelativeConeLocalInclusions chartModel)
    (c : RelativeConeEmbeddingChart p) :
    letI := c.isClosedImmersion
    let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, chartModel.conormalQC c⟩
    let N : Over c.U := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X
    ∀ (T : Scheme.{0}) (t : T ⟶ N.left),
      (((chartModel.quotient c).toBase.app ⟨op T⟩).toFunctor.obj
        (((chartModel.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))).down.as = t ≫ N.hom := by
  letI := c.isClosedImmersion
  intro I N T t
  have hdata := (chartClosedImmersionData_iff chartModel c (localInclusions.chartQ c) (localInclusions.Q c)
    (localInclusions.eQ c) (localInclusions.inclusion c)).mp (localInclusions.chartClosedImmersion c)
  dsimp only at hdata
  obtain ⟨hA, hB, hQ, eG, iCone, -, hbase, -, -, -, -, -, -, aC, hAtlas, -⟩ := hdata
  obtain ⟨q, e, -, hlift⟩ := hAtlas (Over.mk (t ≫ N.hom)) (Over.homMk t rfl)
  exact hom_eq_of_isHomLift (h := hlift) _ _ _
    (hbase ⟨T, ((chartModel.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t))⟩) e.hom.base

/-- The saturated image of a map of stacks is closed under restriction. -/
private theorem saturatedImage_map {Y Z : StackInGroupoids.{0}} (f : StackInGroupoids.Hom Y Z)
    {T T' : Scheme.{0}} (g : T' ⟶ T) (z : Z.toSchPseudofunctor.obj ⟨op T⟩)
    (hz : (saturatedImage f).prop ⟨op T⟩ z) :
    (saturatedImage f).prop ⟨op T'⟩ ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj z) := by
  rw [saturatedImage_prop_iff] at hz ⊢
  obtain ⟨y, ⟨i⟩⟩ := hz
  exact ⟨(Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y,
    ⟨(Cat.Hom.toNatIso (f.naturality g.op.toLoc)).app y ≪≫
      (Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso i⟩⟩

/-- Membership in the saturated image is invariant under isomorphism. -/
private theorem saturatedImage_of_iso {Y Z : StackInGroupoids.{0}} (f : StackInGroupoids.Hom Y Z)
    {T : Scheme.{0}} {z z' : Z.toSchPseudofunctor.obj ⟨op T⟩} (i : z ≅ z')
    (hz : (saturatedImage f).prop ⟨op T⟩ z) : (saturatedImage f).prop ⟨op T⟩ z' := by
  rw [saturatedImage_prop_iff] at hz ⊢
  obtain ⟨y, ⟨j⟩⟩ := hz
  exact ⟨y, ⟨j ≪≫ i⟩⟩

/-- Let `ι : C ⟶ N` realize the descent of the local normal cones of the embedding charts, and let `d : N ⟶ W` be a
map of stacks over `X` such that `C` is equivalent to a closed substack `V` of `W` by an equivalence which followed
by the inclusion is isomorphic to `ι` followed by `d`. Fix one embedding chart `U ⟶ P` and an object `z` of `W` over
a scheme `T` which lies over a point `u` of the chart. Then `z` lies in `V` exactly when, fppf-locally on `T`, it is
isomorphic to the image under `d` of the point of `N` given by a point of the normal cone of the chart over `u`. -/
theorem realizesIntrinsicConeDescent.image_mem_iff_atlas
    (h : realizesIntrinsicConeDescent chartModel localInclusions πC ι actC)
    {S₀ : Scheme.{0}} (W : StackOver S₀) (V : ClosedSubstack W.X)
    (d : StackInGroupoids.Hom chartModel.normal W.X)
    (e : Bicategory.Equivalence C.toSchPseudofunctor V.toStack.toSchPseudofunctor)
    (comm : Nonempty ((e.hom ≫ (V.inclusionOver W).left :
      C.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor) ≅ ι ≫ d))
    (πW : StackInGroupoids.Hom W.X X)
    (over : Nonempty ((d ≫ πW : chartModel.normal.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
      chartModel.projection))
    (c : RelativeConeEmbeddingChart p) :
    letI := c.isClosedImmersion
    let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, chartModel.conormalQC c⟩
    let N : Over c.U := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X
    let K : Over c.U := Over.mk c.i.normalConeToBase
    ∀ (iCone : K ⟶ N)
      (_ : ∀ (T : Scheme.{0}) (t : T ⟶ N.left),
        (saturatedImage (localInclusions.j c).φ).prop ⟨op T⟩
            (((chartModel.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
              (((chartModel.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))) ↔
          ∃ z : T ⟶ K.left, z ≫ iCone.left = t)
      (T : Scheme.{0}) (z : W.X.toSchPseudofunctor.obj ⟨op T⟩) (u : T ⟶ c.U)
      (_ : Nonempty ((πW.app ⟨op T⟩).toFunctor.obj z ≅
        (c.toSource.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk u)))),
      V.objects.prop ⟨op T⟩ z ↔ ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃T' : Scheme.{0}⦄ (f : T' ⟶ T), R f →
        ∃ ν : T' ⟶ K.left, ν ≫ K.hom = f ≫ u ∧
          Nonempty ((d.app ⟨op T'⟩).toFunctor.obj
              (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection c.toSource).app
                ⟨op T'⟩).toFunctor.obj (((chartModel.equivariant c).φ.app ⟨op T'⟩).toFunctor.obj
                  (((chartModel.atlas c).app ⟨op T'⟩).toFunctor.obj
                    (ULift.up (Discrete.mk (ν ≫ iCone.left)))))) ≅
            (W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z) := by
  letI := c.isClosedImmersion
  intro I N K iCone hcone T z u hu
  constructor
  · intro hz
    obtain ⟨n, hn, ⟨k⟩⟩ := (V.mem_iff_of_equivalence_image W ι d e comm T z).mp hz
    obtain ⟨o⟩ := over
    obtain ⟨hu⟩ := hu
    let oi : (πW.app ⟨op T⟩).toFunctor.obj ((d.app ⟨op T⟩).toFunctor.obj n) ≅
        (chartModel.projection.app ⟨op T⟩).toFunctor.obj n :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp o ⟨op T⟩)).app n
    let r : (twoFibreProductStack chartModel.projection c.toSource).toSchPseudofunctor.obj ⟨op T⟩ :=
      ⟨n, ULift.up (Discrete.mk u), oi.symm ≪≫ (πW.app ⟨op T⟩).toFunctor.mapIso k ≪≫ hu⟩
    have hr : (saturatedImage (localInclusions.j c).φ).prop ⟨op T⟩ r := (h.chart_mem_iff c T r).mpr hn
    obtain ⟨R, hR, hlift⟩ := chartModel.exists_atlas_lift c T r
    refine ⟨R, hR, fun T' f hf => ?_⟩
    obtain ⟨t, ⟨i⟩⟩ := hlift f hf
    obtain ⟨ν, rfl⟩ := (hcone T' t).mp (saturatedImage_of_iso _ i.symm (saturatedImage_map _ f r hr))
    refine ⟨ν, ?_, ⟨?_⟩⟩
    · have h₁ := atlas_toBase localInclusions c T' (ν ≫ iCone.left)
      have h₂ := schemePoint_eq_of_iso ((Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp (chartModel.equivariant c).overX ⟨op T'⟩)).app
          (((chartModel.atlas c).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (ν ≫ iCone.left)))))
      have h₃ := schemePoint_eq_of_iso (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} chartModel.projection
        c.toSource).app ⟨op T'⟩).toFunctor.mapIso i)
      refine Eq.trans ?_ (h₁.symm.trans (h₂.symm.trans h₃))
      rw [Category.assoc, Over.w iCone]
    · exact (d.app ⟨op T'⟩).toFunctor.mapIso (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection
        c.toSource).app ⟨op T'⟩).toFunctor.mapIso i) ≪≫
          (Cat.Hom.toNatIso (d.naturality f.op.toLoc)).app n ≪≫
            (W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso k
  · rintro ⟨R, hR, hloc⟩
    refine V.prop_of_fppf_sieve z R hR fun T' f hf => ?_
    obtain ⟨ν, -, hν⟩ := hloc f hf
    refine (V.mem_iff_of_equivalence_image W ι d e comm T' _).mpr ⟨_, ?_, hν⟩
    exact (h.chart_mem_iff c T' _).mp ((hcone T' _).mpr ⟨ν, rfl⟩)

end HodgeAtoms.Stack
