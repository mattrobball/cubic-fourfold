module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chartmap.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.quotient_square
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.op_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.label_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.point
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- A comparison over an identity of labels remains vertical on the
opposite chart after applying the quotient projection. -/
theorem labelledPrecomp_vertical {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] (M : Aᵒᵖ ⥤ B) (q : B ⥤ C) (P : A ⥤ D)
    (r : Dᵒᵖ ⥤ C) (h : M ⋙ q = P.op ⋙ r) {x y : A} (e : x ≅ y)
    (he : ∃ a, P.map e.hom = eqToHom a) :
    ∃ b, q.map (M.map e.inv.op) = eqToHom b := by
  obtain ⟨a, ha⟩ := he
  have hi : P.map e.inv = eqToHom a.symm := by
    apply (cancel_epi (P.map e.hom)).mp
    rw [← P.map_comp, e.hom_inv_id, P.map_id, ha, eqToHom_trans, eqToHom_refl]
  have hi' : P.op.map e.inv.op = eqToHom (congrArg op a.symm).symm := by
    change (P.map e.inv).op = _
    rw [hi, eqToHom_op]
  have l := Functor.congr_hom h e.inv.op
  refine ⟨(Functor.congr_obj h _).trans ((congrArg r.obj (congrArg op a.symm).symm).trans
    (Functor.congr_obj h _).symm), ?_⟩
  change (M ⋙ q).map _ = _
  rw [l, Functor.comp_map, hi', eqToHom_map, eqToHom_trans, eqToHom_trans]

set_option quotPrecheck false in
local notation "Q(" G "," X "," A ")" => stackActionQuotientSliceStack G X A
local notation "P" => Pseudofunctor.Grothendieck.forget
local notation "N" => Pseudofunctor.Grothendieck.map

/-- The opposite labelled square of an action mapping to the point has a vertical comparison satisfying both lifting criteria. -/
theorem labelledPrecomp_point {C D V W : Type*} [Category* C] [Category* D]
    [Category* V] [Category* W] {F G : LocallyDiscrete C ⥤ᵖ Cat}
    (K : D ⥤ C) (t : F ⟶ G) (s : K.toPseudofunctor.comp F ⟶ K.toPseudofunctor.comp G)
    [(P G).Full] [(P G).Faithful] [(P (K.toPseudofunctor.comp G)).Full]
    [(P (K.toPseudofunctor.comp G)).Faithful] (hF : ∀ x, IsGroupoid (F.obj ⟨x⟩))
    (M : G.Grothendieckᵒᵖ ⥤ V) (q : V ⥤ W) (r : Cᵒᵖ ⥤ W)
    (pm : M ⋙ q = (P G).op ⋙ r) :
    let k := (grothendieckPrecomp K F).op
    let p := (N s).op
    let f := (N t).op
    let g := (grothendieckPrecomp K G).op
    ∃ i : k ⋙ f ≅ p ⋙ g,
      (∀ x, ∃ h, q.map (M.map (i.hom.app x)) = eqToHom h) ∧
      (∀ {x y} (n : k.obj x ⟶ k.obj y) (m : p.obj x ⟶ p.obj y),
        f.map n ≫ i.hom.app y = i.hom.app x ≫ g.map m →
        ∃! h : x ⟶ y, k.map h = n ∧ p.map h = m) ∧
      (∀ y z (e : f.obj y ≅ g.obj z), ∃ x, ∃ (l : y ≅ k.obj x) (w : z ≅ p.obj x),
        f.map l.hom ≫ i.hom.app x = e.hom ≫ g.map w.hom) := by
  intro k p f g
  obtain ⟨i, hi⟩ := labelledPrecomp_square K t s
  obtain ⟨H, E⟩ := labelledPrecomp_op (grothendieckPrecomp K F) (N s) (N t)
    (grothendieckPrecomp K G) i (labelledPrecomp_hom K t s i hi)
    (labelledPrecomp_obj K t s hF i hi)
  refine ⟨NatIso.op i.symm, ?_, H, E⟩
  intro x
  exact labelledPrecomp_vertical M q (P G) r pm (i.app x.unop) ⟨rfl, hi x.unop⟩

/-- A quotient square computed by precomposition on fully faithful
covering charts over a point is Cartesian. -/
theorem labelledPrecomp_descent {S : Scheme.{u}} {C D : Type (u+1)}
    [Category.{u} C] [Category.{u} D] {F G : LocallyDiscrete C ⥤ᵖ Cat.{u,u+1}}
    (K : D ⥤ C) (t : F ⟶ G) (l : K.toPseudofunctor.comp F ⟶ K.toPseudofunctor.comp G)
    (hF : ∀ x, IsGroupoid (F.obj ⟨x⟩))
    (fb : (P G).Full) (gb : (P G).Faithful)
    (ft : (P (K.toPseudofunctor.comp G)).Full) (gt : (P (K.toPseudofunctor.comp G)).Faithful)
    (X Y Z W : FppfSliceStack S)
    (a : X.val ⟶ Y.val) (b : X.val ⟶ Z.val) (c : Y.val ⟶ W.val) (d : Z.val ⟶ W.val)
    (I : (K.toPseudofunctor.comp F).Grothendieckᵒᵖ ⥤ X.val.CoGrothendieck) (J : F.Grothendieckᵒᵖ ⥤ Y.val.CoGrothendieck)
    (L : (K.toPseudofunctor.comp G).Grothendieckᵒᵖ ⥤ Z.val.CoGrothendieck) (M : G.Grothendieckᵒᵖ ⥤ W.val.CoGrothendieck)
    [I.Full] [I.Faithful] [J.Full] [J.Faithful] [L.Full] [L.Faithful] [M.Full] [M.Faithful]
    (hf : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (I ⋙ Pseudofunctor.CoGrothendieck.forget X.val))
    (hI : ∀ U (t : (Pseudofunctor.CoGrothendieck.forget X.val).Fiber U), ∃ R ∈ (Scheme.fppfTopology.over S) U, ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l →
      ∃ x, ∃ m : I.obj x ⟶ t.val, (Pseudofunctor.CoGrothendieck.forget X.val).IsHomLift l m)
    (hJ : ∀ U (t : (Pseudofunctor.CoGrothendieck.forget Y.val).Fiber U), ∃ R ∈ (Scheme.fppfTopology.over S) U, ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l →
      ∃ x, ∃ m : J.obj x ⟶ t.val, (Pseudofunctor.CoGrothendieck.forget Y.val).IsHomLift l m)
    (hL : ∀ U (t : (Pseudofunctor.CoGrothendieck.forget Z.val).Fiber U), ∃ R ∈ (Scheme.fppfTopology.over S) U, ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l →
      ∃ x, ∃ m : L.obj x ⟶ t.val, (Pseudofunctor.CoGrothendieck.forget Z.val).IsHomLift l m)
    (u : (grothendieckPrecomp K F).op ⋙ J ≅ I ⋙ Pseudofunctor.CoGrothendieck.map a) (v : (N l).op ⋙ L ≅ I ⋙ Pseudofunctor.CoGrothendieck.map b)
    (r : (N t).op ⋙ M ≅ J ⋙ Pseudofunctor.CoGrothendieck.map c) (s : (grothendieckPrecomp K G).op ⋙ M ≅ L ⋙ Pseudofunctor.CoGrothendieck.map d)
    (hu : ∀ x, ∃ h, (u.hom.app x).base = eqToHom h)
    (hv : ∀ x, ∃ h, (v.hom.app x).base = eqToHom h)
    (hr : ∀ y, ∃ h, (r.hom.app y).base = eqToHom h)
    (hs : ∀ z, ∃ h, (s.hom.app z).base = eqToHom h)
    (q : Cᵒᵖ ⥤ Over S)
    (pm : M ⋙ Pseudofunctor.CoGrothendieck.forget W.val = (P G).op ⋙ q) :
    Nonempty (TwoCartesianSquareAt c d a b) := by
  obtain ⟨i, hi, H, E⟩ := labelledPrecomp_point K t l hF M
    (Pseudofunctor.CoGrothendieck.forget W.val) q pm
  exact markedChart_quotient_square X Y Z W
    (grothendieckPrecomp K F).op (N l).op (N t).op (grothendieckPrecomp K G).op
    a b c d I J L M hf hI hJ hL i u v r s hi hu hv hr hs H E

end HodgeAtoms.Stack
