module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map

public section

open CategoryTheory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of normal cones for a smooth ambient map, evaluated on
linear forms with values in the structure sheaf of the test scheme. -/
@[blueprint "HodgeAtoms.Stack.normalConeFunctorialMap_degreeOne"]
theorem normalConeFunctorialMap_degreeOne {U U' P P' : Scheme.{0}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]
    (eq : i' ≫ q = h ≫ i) :
    let C := Over.mk i.normalConeToBase
    let C' := Over.mk i'.normalConeToBase
    let D := (Over.pullback h).obj C
    ∃ α : C' ⟶ D, Smooth α.left ∧ Surjective α.left ∧
      ∀ (T : Over U') (c : T ⟶ C'),
        normalConeDegreeOneForm i ((Over.map h).obj T)
          (((Over.mapPullbackAdj h).homEquiv T C).symm (c ≫ α)) =
        (Scheme.Modules.pullbackComp T.hom h).inv.app i.conormal.obj ≫
          (Scheme.Modules.pullback T.hom).map (conormalSquareMap eq) ≫
            normalConeDegreeOneForm i' T c := by
  intro C C' D
  obtain ⟨α, _, he, hsm, hsur⟩ := SmoothAmbientConeGeometry.normalConeFunctorialMap eq
    (isNormalConeDegreeOneEmbedding_canonical i) (isNormalConeDegreeOneEmbedding_canonical i')
  refine ⟨α, hsm, hsur, ?_⟩
  intro T c
  let z := ((Over.mapPullbackAdj h).homEquiv T C).symm (c ≫ α)
  let v := normalConeDegreeOneForm i ((Over.map h).obj T) z
  let v' := normalConeDegreeOneForm i' T c
  let a := (Scheme.Modules.pullbackComp T.hom h).app i.conormal.obj
  let d := (Scheme.Modules.pullback T.hom).map (conormalSquareMap eq)
  have e := he T c
  dsimp only at e
  rw [normalConeCanonicalDegreeOne_app, normalConeCanonicalDegreeOne_app, ← normalConeDegreeOneForm_def, ← normalConeDegreeOneForm_def] at e
  change a.hom ≫ (v ≫ (Scheme.Modules.pullbackObjUnitIso (T.hom ≫ h)).inv) ≫
      (Scheme.Modules.pullbackComp T.hom h).inv.app _ ≫
      (Scheme.Modules.pullback T.hom).map (Scheme.Modules.pullbackObjUnitIso h).hom =
    d ≫ v' ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv at e
  have e' := congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) e
  simp only [Category.assoc, Scheme.Modules.pullbackObjUnitIso_comp, Iso.inv_hom_id,
    Category.comp_id] at e'
  exact (Iso.eq_inv_comp a).mpr e'

set_option backward.isDefEq.respectTransparency false in
/-- The point of the relative spectrum induced by a map out of a pulled-back
module has the functional obtained by precomposition. -/
@[blueprint "HodgeAtoms.Stack.relativeSpecSymmetricAlgebraPoint_transition"]
theorem relativeSpecSymmetricAlgebraPoint_transition {U V : Scheme.{0}} (h : V ⟶ U)
    (E : QuasicoherentSheaf U) (E' : QuasicoherentSheaf V)
    (f : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj) (T : Over V)
    (t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X) :
    let a : (QuasicoherentSheaf.pullback h).obj E ⟶ E' :=
      ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩
    let m := ((relativeSpecSymmetricAlgebraAddGrp V).map a.op).hom.hom.left ≫
      (relativeSpecSymmetricAlgebraPullbackFst h E).left
    ∃ s : (Over.map h).obj T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X,
      s.left = t.left ≫ m ∧ relativeSpecSymmetricAlgebraPullbackHomEquiv E ((Over.map h).obj T) s =
        (Scheme.Modules.pullbackComp T.hom h).inv.app E.obj ≫
          (Scheme.Modules.pullback T.hom).map f ≫ relativeSpecSymmetricAlgebraPullbackHomEquiv E' T t := by
  intro a m
  let u := t ≫ ((relativeSpecSymmetricAlgebraAddGrp V).map a.op).hom.hom
  refine ⟨(Over.map h).map u ≫ relativeSpecSymmetricAlgebraPullbackFst h E, Category.assoc _ _ _, ?_⟩
  rw [relativeSpecSymmetricAlgebraPullbackHomEquiv_map_comp_relativeSpecSymmetricAlgebraPullbackFst]
  dsimp only [u]
  rw [relativeSpecSymmetricAlgebraAddGrp_map_hom_hom,
    relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map]
  dsimp only [a, Quiver.Hom.unop_op]
  rw [QuasicoherentSheaf.pullbackCompιIso_hom_app, ← Category.assoc ((Scheme.Modules.pullback T.hom).map _) ((Scheme.Modules.pullback T.hom).map _) _,
    ← Functor.map_comp, ← Category.assoc (eqToHom _) (eqToHom _) f, eqToHom_trans, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The conormal square induces a smooth surjection of normal cones after
base change, compatible with the native embeddings into normal sheaves. -/
@[blueprint "HodgeAtoms.Stack.normalConeSmooth_atlasSquare"]
theorem normalConeSmooth_atlasSquare {U U' P P' : Scheme.{0}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]
    (eq : i' ≫ q = h ≫ i) :
    let C := Over.mk i.normalConeToBase
    let C' := Over.mk i'.normalConeToBase
    let D := (Over.pullback h).obj C
    let A := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op i.conormal)).X
    let A' := ((relativeSpecSymmetricAlgebraAddGrp U').obj (op i'.conormal)).X
    let j := (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver
    let j' := (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver
    let a : (QuasicoherentSheaf.pullback h).obj i.conormal ⟶ i'.conormal :=
      ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app i.conormal ≫ conormalSquareMap eq⟩
    let m := ((relativeSpecSymmetricAlgebraAddGrp U').map a.op).hom.hom.left ≫
      (relativeSpecSymmetricAlgebraPullbackFst h i.conormal).left
    m ≫ A.hom = A'.hom ≫ h ∧
      ∃ α : C' ⟶ D, Smooth α.left ∧ Surjective α.left ∧
        j'.left ≫ m = α.left ≫ pullback.fst C.hom h ≫ j.left := by
  intro C C' D A A' j j' a m
  constructor
  · let v := (Over.map h).map ((relativeSpecSymmetricAlgebraAddGrp U').map a.op).hom.hom ≫
      relativeSpecSymmetricAlgebraPullbackFst h i.conormal
    exact Over.w v
  obtain ⟨α, hsm, hsur, ev⟩ := normalConeFunctorialMap_degreeOne eq
  refine ⟨α, hsm, hsur, ?_⟩
  obtain ⟨s, hs, eval⟩ := relativeSpecSymmetricAlgebraPoint_transition h i.conormal i'.conormal
    (conormalSquareMap eq) C' j'
  let y := ((Over.mapPullbackAdj h).homEquiv C' C).symm α
  have ey := ev C' (𝟙 C')
  rw [Category.id_comp, normalConeDegreeOneForm_def, normalConeDegreeOneForm_def,
    Category.id_comp] at ey
  have es : s = y ≫ j :=
    (relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map h).obj C')).injective
      (eval.trans ey.symm)
  rw [← hs, es]
  change (α.left ≫ pullback.fst C.hom h) ≫ j.left = _
  exact Category.assoc _ _ _

end HodgeAtoms.Stack
