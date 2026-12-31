module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.exists_identityEvaluationCocone

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

/-- Transport of trivial bundle action across an intertwining isomorphism. -/
theorem bigJFixed_label_transport {D : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule D)
    {x y : D.toSchPseudofunctor.CoGrothendieck} (e : x ≅ y)
    (a : x ⟶ x) (b : y ⟶ y) (h : a ≫ e.hom = e.hom ≫ b)
    (ha : ∀ s, L.carrier.val.map a.op s = s) : ∀ t, L.carrier.val.map b.op t = t := by
  intro t
  have eq : e.hom.op ≫ a.op ≫ e.inv.op = b.op := by
    rw [← Category.assoc,← op_comp,h,op_comp,Category.assoc,← op_comp,e.inv_hom_id]
    simp
  erw [← eq, L.carrier.val.map_comp_apply, L.carrier.val.map_comp_apply,ha,
    ← L.carrier.val.map_comp_apply,show e.hom.op ≫ e.inv.op = 𝟙 (op y) from congrArg Quiver.Hom.op e.inv_hom_id]
  change L.carrier.val.map (𝟙 (op y)) t = _
  rw [L.carrier.val.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An invertible modification gives one comparison for all loops,
including the arrows carrying nonidentity group labels. -/
theorem bigJFixed_label_natural {C : Type*} [Bicategory C] {F G : C ⥤ᵖ Cat}
    {p q : F ⟶ G} (e : p ≅ q) (v : C) (x : F.obj v) :
    ∃ i : (p.app v).toFunctor.obj x ≅ (q.app v).toFunctor.obj x,
      ∀ (g : v ⟶ v) (a : x ⟶ (F.map g).toFunctor.obj x),
        ((p.app v).toFunctor.map a ≫ (p.naturality g).hom.toNatTrans.app x) ≫
          (G.map g).toFunctor.map i.hom =
        i.hom ≫ (q.app v).toFunctor.map a ≫ (q.naturality g).hom.toNatTrans.app x := by
  refine ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e v)).app x,?_⟩
  intro g a
  have h := congrArg (fun m => m.toNatTrans.app x) (e.hom.as.naturality g)
  change (e.hom.as.app v).toNatTrans.app _ ≫ (q.naturality g).hom.toNatTrans.app x =
    (p.naturality g).hom.toNatTrans.app x ≫
      (G.map g).toFunctor.map ((e.hom.as.app v).toNatTrans.app x) at h
  have hi : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e v)).app x).hom =
      (e.hom.as.app v).toNatTrans.app x := by
    rw [Iso.app_hom,Cat.Hom.toNatIso_hom,Pseudofunctor.StrongTrans.isoApp_hom]
  rw [hi]
  erw [Category.assoc,← h,← Category.assoc,(e.hom.as.app v).toNatTrans.naturality a,Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A descended quotient map agrees with the given restricted cocone
on all labelled automorphisms, simultaneously at each object. -/
theorem bigJFixed_label_comparison {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val)
    (hd : IsTorsorQuotientCoconeEvaluation ρ X Z A c d) :
    let B := A.restrictGroup (yonedaGrp.map ρ)
    let P := stackActionQuotientSlicePresentation H X B
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
    let q := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
              (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c ≫
            eqToHom (congrArg CoherentGroupPresheafAction.action
              (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z.val))
    ∃ r : B.action ⟶ π.comp P.1,
      IsTorsorQuotientCoconeEvaluationId H X
        ⟨P.1,stackActionQuotient_isStack H X B _ _ P.2.property⟩ B r (𝟙 _) ∧
      ∀ v (x : B.action.obj v),
        let p := r ≫ π.whiskerLeft d
        ∃ i : (p.app v).toFunctor.obj x ≅ (q.app v).toFunctor.obj x,
          ∀ (g : v ⟶ v) (a : x ⟶ (B.action.map g).toFunctor.obj x),
            ((p.app v).toFunctor.map a ≫ (p.naturality g).hom.toNatTrans.app x) ≫
              ((π.comp Z.val).map g).toFunctor.map i.hom =
            i.hom ≫ (q.app v).toFunctor.map a ≫ (q.naturality g).hom.toNatTrans.app x := by
  intro B P π q
  obtain ⟨r,hr⟩ := exists_identityEvaluationCocone H X B
  obtain ⟨e⟩ := quotientEvaluation_coconeIso H r hr Z q d
    ((IsTorsorQuotientCoconeEvaluation.iff_restrictGroup ρ X Z A c d).mp hd)
  exact ⟨r,hr,bigJFixed_label_natural e⟩

end HodgeAtoms
