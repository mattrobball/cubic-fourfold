module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.atlas_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points_charts

/-!
# Points of the intrinsic cone are locally atlas points of the charts
-/

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {Base : Scheme.{0}} {X S C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
  {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
  {chartModel : CotangentNormalSheafCharts p baseMap}
  {localInclusions : RelativeConeLocalInclusions chartModel}
  {πC : StackInGroupoids.Hom C X} {ι : StackInGroupoids.Hom C chartModel.normal}
  {actC : HodgeAtoms.Cones.PointedContractingA1Action X C πC baseMap}

/-- Let `ι : C ⟶ N` realize the descent of the local normal cones of the embedding charts. A point `z`
of `N` in the image of `ι` is covered in the flat topology by maps from points of `N` given by atlas points
of the local cones of the charts. -/
theorem realizesIntrinsicConeDescent.exists_atlas_sieve
    (h : realizesIntrinsicConeDescent chartModel localInclusions πC ι actC)
    (T : Scheme.{0}) (z : chartModel.normal.toSchPseudofunctor.obj ⟨op T⟩)
    (hz : (saturatedImage ι).prop ⟨op T⟩ z) :
    ∃ V : Sieve T, V ∈ Scheme.fppfTopology T ∧ ∀ (T' : Scheme.{0}) (f : T' ⟶ T), V f →
      ∃ (c : RelativeConeEmbeddingChart p) (W : Scheme.{0}),
        letI := c.isClosedImmersion
        ∃ t : W ⟶ (((relativeSpecSymmetricAlgebraAddGrp c.U).obj
            (op (⟨(Scheme.Hom.conormal c.i).obj, chartModel.conormalQC c⟩ :
              QuasicoherentSheaf c.U))).X).left,
          let r := ((chartModel.equivariant c).φ.app ⟨op W⟩).toFunctor.obj
            (((chartModel.atlas c).app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
          (saturatedImage (localInclusions.j c).φ).prop ⟨op W⟩ r ∧
          ∃ (m : (⟨W, ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection
              c.toSource).app ⟨op W⟩).toFunctor.obj r⟩ :
                chartModel.normal.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, z⟩) (e : T' ⟶ W),
            e ≫ m.base = f := by
  let N := chartModel.normal.toSchPseudofunctor
  have hmap : ∀ {A A' : Scheme.{0}} (g : A' ⟶ A) (w : N.obj ⟨op A⟩),
      (saturatedImage ι).prop ⟨op A⟩ w →
        (saturatedImage ι).prop ⟨op A'⟩ ((N.map g.op.toLoc).toFunctor.obj w) := by
    intro A A' g w hw
    rw [saturatedImage_prop_iff] at hw ⊢
    obtain ⟨y, ⟨i⟩⟩ := hw
    exact ⟨(C.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y,
      ⟨(Cat.Hom.toNatIso (ι.naturality g.op.toLoc)).app y ≪≫
        (N.map g.op.toLoc).toFunctor.mapIso i⟩⟩
  have hiso : ∀ {A : Scheme.{0}} {w w' : N.obj ⟨op A⟩}, (w ≅ w') →
      (saturatedImage ι).prop ⟨op A⟩ w → (saturatedImage ι).prop ⟨op A⟩ w' := by
    intro A w w' i hw
    rw [saturatedImage_prop_iff] at hw ⊢
    exact hw.ofIso i
  have h' := h
  obtain ⟨-, -, -, hcl, -⟩ := h'
  obtain ⟨R, hR⟩ := (hcl T z).mp hz
  let V : Sieve T :=
    { arrows := fun T' f => ∃ (c : RelativeConeEmbeddingChart p) (W : Scheme.{0}),
        letI := c.isClosedImmersion
        ∃ t : W ⟶ (((relativeSpecSymmetricAlgebraAddGrp c.U).obj
            (op (⟨(Scheme.Hom.conormal c.i).obj, chartModel.conormalQC c⟩ :
              QuasicoherentSheaf c.U))).X).left,
          let r := ((chartModel.equivariant c).φ.app ⟨op W⟩).toFunctor.obj
            (((chartModel.atlas c).app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
          (saturatedImage (localInclusions.j c).φ).prop ⟨op W⟩ r ∧
          ∃ (m : (⟨W, ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection
              c.toSource).app ⟨op W⟩).toFunctor.obj r⟩ :
                chartModel.normal.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, z⟩) (e : T' ⟶ W),
            e ≫ m.base = f
      downward_closed := by
        rintro A A' f ⟨c, W, t, hr, m, e, he⟩ g
        exact ⟨c, W, t, hr, m, g ≫ e, by rw [Category.assoc, he]⟩ }
  have hcov : Sieve.generate R.presieve₀ ∈ Scheme.fppfTopology T :=
    Scheme.etaleTopology_le_fppfTopology _ (Precoverage.generate_mem_toGrothendieck R.mem₀)
  refine ⟨V, Scheme.fppfTopology.transitive hcov V ?_, fun _ _ hf => hf⟩
  rintro Y _ ⟨_, g, _, ⟨i⟩, rfl⟩
  obtain ⟨c, y, e, -⟩ := hR i
  let := c.isClosedImmersion
  obtain ⟨K, hK, hlift⟩ := chartModel.exists_atlas_lift c (R.X i) ⟨_, y, e⟩
  refine Scheme.fppfTopology.superset_covering ?_ (Scheme.fppfTopology.pullback_stable g hK)
  intro W f hf
  obtain ⟨t, ⟨θ⟩⟩ := hlift (f ≫ g) hf
  let θ₁ := ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection
    c.toSource).app ⟨op W⟩).toFunctor.mapIso θ
  let m₁ : (⟨W, ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection
      c.toSource).app ⟨op W⟩).toFunctor.obj (((chartModel.equivariant c).φ.app ⟨op W⟩).toFunctor.obj
        (((chartModel.atlas c).app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk t))))⟩ :
        N.CoGrothendieck) ⟶ ⟨R.X i, (N.map (R.f i).op.toLoc).toFunctor.obj z⟩ := ⟨f ≫ g, θ₁.hom⟩
  refine ⟨c, W, t, (h.chart_mem_iff c W _).mpr (hiso θ₁.symm (hmap (f ≫ g) _ (hmap (R.f i) z hz))),
    m₁ ≫ Pseudofunctor.CoGrothendieck.cartesianLift z (R.f i), 𝟙 W, ?_⟩
  exact (Category.id_comp _).trans (Category.assoc f g (R.f i))

end HodgeAtoms.Stack
