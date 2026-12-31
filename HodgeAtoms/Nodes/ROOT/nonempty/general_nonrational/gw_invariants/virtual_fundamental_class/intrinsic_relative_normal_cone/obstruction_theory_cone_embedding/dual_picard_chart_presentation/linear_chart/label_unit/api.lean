module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_vertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.family_total

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Cones
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
variable {D : Type 1} [Category.{1} D] {K : GrothendieckTopology D}
    {O : Sheaf K CommRingCat.{1}} {Y : D}
    [(K.over Y).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2}}
    (L : StructureSheafLinearPicardStack K O P)
    {N : SheafOfModules.{1} (ringCatSheaf (O.over Y))}
    {x : ∀ U : Over Y, N.val.obj (op U) → (P.over Y).obj ⟨op U⟩}
    {res : ∀ {U V : Over Y} (f : V ⟶ U) (b : N.val.obj (op U)) (b' : N.val.obj (op V)),
      b' = N.val.map f.op b → (x V b' ⟶ ((P.over Y).map f.op.toLoc).toFunctor.obj (x U b))}
    (A : ChartScalarFamily (chartPicardRestrictedLinear Y P L) N x @res)
    (U : Over Y) (b : N.val.obj (op U))

/-- The origin of a labelled family commutes with every restriction of the zero label. -/
theorem chartLabelUnitSquare {V : Over Y} (f : V ⟶ U)
    (h : (0 : N.val.obj (op V)) = N.val.map f.op 0) :
    let M := chartPicardRestrictedLinear Y P L
    letI := M.monoidal
    letI := (M.restrictionMonoidal : ∀ {c d : LocallyDiscrete (Over Y)ᵒᵖ} (g : c ⟶ d),
      ((P.over Y).map g).toFunctor.Monoidal)
    let i : (ι (P.over Y) V).obj (x V 0) ⟶ (ι (P.over Y) U).obj (x U 0) :=
      ⟨f, res f 0 0 h⟩
    i ≫ (ι (P.over Y) U).map (A.origin U).hom =
      (ι (P.over Y) V).map (A.origin V).hom ≫
        (⟨f, CategoryTheory.Functor.LaxMonoidal.ε ((P.over Y).map f.op.toLoc).toFunctor⟩ :
          (ι (P.over Y) V).obj (M.monoidal V).tensorUnit ⟶
            (ι (P.over Y) U).obj (M.monoidal U).tensorUnit) := by
  intro M i
  have h0 (B : Over Y) :
      (0 : N.val.obj (op B)) = (0 : (ringCatSheaf (O.over Y)).obj.obj (op B)) •
        (0 : N.val.obj (op B)) := (zero_smul _ _).symm
  have hz (B : Over Y) : (ι (P.over Y) B).map ((M.scalarZero B).hom.app (x B 0)) =
      (ι (P.over Y) B).map (A.scale B 0 0 0 (h0 B)).hom ≫
        (ι (P.over Y) B).map (A.origin B).hom :=
    (congrArg (ι (P.over Y) B).map (A.zero B 0 (h0 B)).symm).trans
      ((ι (P.over Y) B).map_comp _ _)
  have hs := chartScalarFamily_total_res M N x (@res) A f 0 0
    (map_zero ((O.over Y).obj.map f.op).hom).symm 0 0 0 0 h h (h0 U) (h0 V)
  have hk := normalPicardScaledArrowFrom_zero M i
  apply (cancel_epi ((ι (P.over Y) V).map (A.scale V 0 0 0 (h0 V)).hom)).mp
  erw [hz U, hz V, ← Category.assoc, hs, Category.assoc, Category.assoc] at hk
  exact hk

/-- The origin square descends to any total unit section after transport of its endpoints. -/
theorem chartLabelUnitNatural {V : Over Y} (f : V ⟶ U)
    (h : (0 : N.val.obj (op V)) = N.val.map f.op 0)
    (y z y' z' : P.CoGrothendieck)
    (hy : y = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U 0⟩ : (P.over Y).CoGrothendieck))
    (hz : z = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨V, x V 0⟩ : (P.over Y).CoGrothendieck))
    (hy' : y' = ⟨U.left, (L.monoidal U.left).tensorUnit⟩)
    (hz' : z' = ⟨V.left, (L.monoidal V.left).tensorUnit⟩)
    (i : z ⟶ y) (j : z' ⟶ y') (g : y ⟶ y') (k : z ⟶ z')
    (hi : HEq i ((coGrothendieckPrecomp (Over.forget Y) P).map
      (show (⟨V, x V 0⟩ : (P.over Y).CoGrothendieck) ⟶ ⟨U, x U 0⟩ from ⟨f, res f 0 0 h⟩)))
    (hj : letI := L.monoidal
          letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete Dᵒᵖ} (g : c ⟶ d),
            (P.map g).toFunctor.Monoidal)
          HEq j (Pseudofunctor.CoGrothendieck.Hom.mk (F := P)
            (X := ⟨V.left, (L.monoidal V.left).tensorUnit⟩)
            (Y := ⟨U.left, (L.monoidal U.left).tensorUnit⟩) f.left
            (CategoryTheory.Functor.LaxMonoidal.ε (P.map f.left.op.toLoc).toFunctor)))
    (hg : HEq g ((coGrothendieckPrecomp (Over.forget Y) P).map
      ((ι (P.over Y) U).map (A.origin U).hom)))
    (hk : HEq k ((coGrothendieckPrecomp (Over.forget Y) P).map
      ((ι (P.over Y) V).map (A.origin V).hom))) :
    i ≫ g = k ≫ j := by
  subst y z y' z'
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hj
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hk
  let F := coGrothendieckPrecomp (Over.forget Y) P
  have law := chartLabelUnitSquare L A U f h
  exact (F.map_comp _ _).symm.trans ((congrArg F.map law).trans (F.map_comp _ _))

/-- A diagram of zero labels over any test category is naturally the unit section. -/
theorem chartLabelOriginOnBase {J : Type*} [Category* J] (B : J ⥤ Over Y)
    (V : J ⥤ P.CoGrothendieck) (R : D ⥤ P.CoGrothendieck)
    (hR : CotangentLocal.IsPicardUnitSection L R)
    (hy : ∀ w, V.obj w = (coGrothendieckPrecomp (Over.forget Y) P).obj
      (⟨B.obj w, x (B.obj w) 0⟩ : (P.over Y).CoGrothendieck))
    (hf : ∀ {w v} (f : w ⟶ v), ∃ h : (0 : N.val.obj (op (B.obj w))) = N.val.map (B.map f).op 0,
      HEq (V.map f) ((coGrothendieckPrecomp (Over.forget Y) P).map
        (show (⟨B.obj w, x (B.obj w) 0⟩ : (P.over Y).CoGrothendieck) ⟶ ⟨B.obj v, x (B.obj v) 0⟩ from
          ⟨B.map f, res (B.map f) 0 0 h⟩))) :
    ∃ δ : V ≅ B ⋙ Over.forget Y ⋙ R, ∀ w,
      HEq (δ.hom.app w) ((coGrothendieckPrecomp (Over.forget Y) P).map
        ((ι (P.over Y) (B.obj w)).map (A.origin (B.obj w)).hom)) := by
  let F := coGrothendieckPrecomp (Over.forget Y) P
  have aux (U : Over Y) (y z : P.CoGrothendieck)
      (e : y = F.obj (⟨U, x U 0⟩ : (P.over Y).CoGrothendieck))
      (k : z = ⟨U.left, (L.monoidal U.left).tensorUnit⟩) :
      ∃ i : y ≅ z, HEq i.hom (F.map ((ι (P.over Y) U).map (A.origin U).hom)) := by
    subst y z
    exact ⟨F.mapIso ((ι (P.over Y) U).mapIso (A.origin U)), HEq.rfl⟩
  choose i hi using fun w => aux (B.obj w) (V.obj w) (R.obj (B.obj w).left) (hy w) (hR.obj _)
  refine ⟨NatIso.ofComponents i ?_, hi⟩
  intro w v f
  obtain ⟨h, hf'⟩ := hf f
  exact chartLabelUnitNatural L A (B.obj v) (B.map f) h _ _ _ _ (hy v) (hy w)
    (hR.obj _) (hR.obj _) (V.map f) (R.map (B.map f).left) (i v).hom (i w).hom
    hf' (hR.map _) (hi v) (hi w)

end HodgeAtoms.Stack
