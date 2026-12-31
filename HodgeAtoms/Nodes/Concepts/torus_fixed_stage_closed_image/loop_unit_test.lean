module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_diagram
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.equivariant_rigidity
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.unit_section

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Obj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false

/-- The unit test for the source torus, expressed in the restriction diagram. -/
theorem torusFixedStage_loopModel_unit_test
    {S : Scheme.{u}} {T : Grp (Over S)} (X : FppfSliceStack S)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i : TorusReparametrizations T) {U : Scheme.{u}} (b : U ⟶ S)
    (H : Grp (Over U))
    (pts : ∀ D : Over U, (D ⟶ H.X) ≃* i.presheaf.obj (op ((Over.map b).obj D)))
    (pts_nat : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
      pts E (f ≫ a) = (i.presheaf.map ((Over.map b).map f).op).hom (pts D a))
    (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
    (hbase : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor)
    (D : Over U) :
    ∃ (E : Over U) (π : E ⟶ D) (e : D ⟶ E) (t : E ⟶ H.X),
      e ≫ π = 𝟙 _ ∧ e ≫ t = 1 ∧
      (∀ a : D ⟶ H.X, ∃ v : D ⟶ E, v ≫ π = 𝟙 _ ∧ v ≫ t = a) ∧
      (A.action.map (Z.map e.op).base.toLoc).toFunctor.Faithful := by
  obtain ⟨W, p, s, g, hs, hg, all, hf⟩ := splitTorus_faithful_unit_test X hDM
    (isSeparatedHom_isomToBase_of_isSeparatedStack _ hSep) i.source_isSplitTorusOver
    ((Over.map b).obj D)
  rcases W with ⟨V, ⟨⟩, w⟩
  rcases p with ⟨p, ⟨⟩, hp⟩
  change V ⟶ D.left at p
  change p ≫ D.hom ≫ b = w at hp
  rw [← Category.assoc] at hp
  subst w
  let E : Over U := Over.mk (p ≫ D.hom)
  let π : E ⟶ D := Over.homMk p rfl
  have hsp : s.left ≫ p = 𝟙 D.left := congrArg Over.Hom.left hs
  let e : D ⟶ E := Over.homMk s.left (by
    change s.left ≫ p ≫ D.hom = _
    rw [← Category.assoc, hsp]; exact Category.id_comp D.hom)
  let t := (pts E).symm ((i.presheafIso.inv.app (op ((Over.map b).obj E))).hom g)
  have res (v : D ⟶ E) : pts D (v ≫ t) =
      (i.presheafIso.inv.app (op ((Over.map b).obj D))).hom
        (((yonedaGrp.obj i.source).map ((Over.map b).map v).op).hom g) := by
    rw [pts_nat, show pts E t = _ from (pts E).apply_symm_apply _]
    exact (ConcreteCategory.congr_hom (i.presheafIso.inv.naturality ((Over.map b).map v).op) g).symm
  refine ⟨E, π, e, t, Over.OverMorphism.ext hsp, (pts D).injective ?_, ?_, ?_⟩
  · rw [res, show ((yonedaGrp.obj i.source).map ((Over.map b).map e).op).hom g = 1 from hg,
      map_one, map_one]
  · intro a
    obtain ⟨v, hv, ha⟩ := all _ (𝟙 _) ((i.presheafIso.hom.app _).hom (pts D a))
    have hvp : v.left ≫ p = 𝟙 D.left := congrArg Over.Hom.left hv
    let v' : D ⟶ E := Over.homMk v.left (by
      change v.left ≫ p ≫ D.hom = _
      rw [← Category.assoc, hvp]; exact Category.id_comp D.hom)
    refine ⟨v', Over.OverMorphism.ext hvp, (pts D).injective ?_⟩
    rw [res, show ((yonedaGrp.obj i.source).map ((Over.map b).map v').op).hom g = _ from ha]
    exact ConcreteCategory.congr_hom (i.presheafIso.hom_inv_id_app _) (pts D a)
  · change (A.action.map ((Z ⋙ Pseudofunctor.Grothendieck.forget A.action).map e.op).toLoc).toFunctor.Faithful
    rw [hbase]
    rw [← A.restrict] at hf
    exact hf

end HodgeAtoms
