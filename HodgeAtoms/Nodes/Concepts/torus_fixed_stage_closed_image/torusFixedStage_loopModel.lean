module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.FractionRing
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.EssentialImage
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.group_extension
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise

import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_torus
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_diagram
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_forward
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_backward

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj Obj

universe u

namespace HodgeAtoms

open Stack.StacksBridge

/-- For a split torus stage and an object over U, there is a smooth affine commutative group over U with geometrically connected fibres and a restriction diagram with natural vertical group labels. Any fixed lift on a monic test supplies compatible multiplicative loops over those labels, trivial at the identity. A multiplicative natural family of such loops on the whole base gives a fixed lift. -/
theorem torusFixedStage_loopModel
    {S : Scheme.{u}} [IsLocallyNoetherian S] {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i : TorusReparametrizations T) {U : Scheme.{u}} (b : U ⟶ S)
    (x : X.val.obj ⟨op (Over.mk b)⟩) :
    ∃ (H : Grp (Over U)) (_ : IsCommMonObj H.X)
      (_ : IsAffineHom H.X.hom) (_ : Smooth H.X.hom) (_ : GeometricallyConnected H.X.hom)
    (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
    (label : ∀ D : Over U, (D ⟶ H.X) →
      ((Z.obj (op D)).base ⟶ (Z.obj (op D)).base)),
      (Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
        (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor) ∧
      (∀ D a, (label D a).base = 𝟙 _) ∧
      (∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
        label D a ≫ (Z.map f.op).base = (Z.map f.op).base ≫ label E (f ≫ a)) ∧
      (∀ D, label D 1 = 𝟙 _) ∧
      (∀ D a b, label D (a * b) = label D a ≫ label D b) ∧
    let M (D : Over U) (a : D ⟶ H.X) :=
      {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a}
    (∀ {V : Scheme.{u}} (j : V ⟶ U) [Mono j],
      let u : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (j ≫ b))).essImage
        ((X.val.map u.op.toLoc).toFunctor.obj x) →
      ∃ m : ∀ (D : Over U), ∀ v : D.left ⟶ V, v ≫ j = D.hom → ∀ a, M D a,
        (m (Over.mk j) (𝟙 V) (Category.id_comp _) 1).val = 𝟙 _ ∧
        (∀ (D : Over U) (v : D.left ⟶ V) (hv : v ≫ j = D.hom),
          ∀ a b, (m D v hv (a*b)).val = (m D v hv a).val ≫ (m D v hv b).val) ∧
        ∀ {D E : Over U} (f : E ⟶ D) (v : D.left ⟶ V) (hv : v ≫ j = D.hom),
          ∀ a, (m D v hv a).val ≫ Z.map f.op = Z.map f.op ≫ (m E (f.left ≫ v) (by rw [Category.assoc, hv, Over.w]) (f ≫ a)).val) ∧
    ∀ m : ∀ D a, M D a,
      (∀ D a b, (m D (a*b)).val = (m D a).val ≫ (m D b).val) →
      (∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
        (m D a).val ≫ Z.map f.op = Z.map f.op ≫ (m E (f ≫ a)).val) →
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk b)).essImage x := by
  have _ := hT
  obtain ⟨H, hH_comm, hH_aff, hH_smooth, hH_geom, pts, pts_nat, hi_mul_comm⟩ :=
    torusReparametrization_baseChange_loopSetup i b
  obtain ⟨Z, label, hbase, hZobj, hlabel, hvert, hnat_lbl, hone_lbl, hmul_lbl⟩ :=
    torusFixedStage_loopModel_diagram X A i b x H hH_comm pts pts_nat
  exact ⟨H, hH_comm, hH_aff, hH_smooth, hH_geom, Z, label, hbase, hvert, hnat_lbl,
    hone_lbl, hmul_lbl,
    fun {_} j _ hx => torusFixedStage_loopModel_forward X A i b x H pts pts_nat hi_mul_comm
      Z hZobj hbase label hlabel j hx,
    fun m hmul hnat => torusFixedStage_loopModel_backward X A i b x H pts pts_nat hi_mul_comm
      Z hZobj hbase label hlabel hone_lbl m hmul hnat⟩

end HodgeAtoms
