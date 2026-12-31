module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_fibre_product_universal_comm_app

/-!
# The value of a pulled back lift in the base-changed stack

Let `Yᵢ = X ×_S T'` and `Yⱼ = X ×_S U'`, with the morphism `m : Yⱼ ⟶ Yᵢ` induced by `b : U' ⟶ T'`. A point
`Pⱼ` of `Yⱼ` over `U'` and a point `Pᵢ` of `Yᵢ` over `T'` whose components in `X` correspond under `b` are
identified by `m`, compatibly with given identifications over `U`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))

set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor

set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option hygiene false in
set_option quotPrecheck false in
local notation "Pr₁" p:max h:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h

set_option hygiene false in
set_option quotPrecheck false in
local notation "Pr₂" p:max h:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h

set_option quotPrecheck false in
/-- The value of a 2-cell at a point. -/
local notation "ValueAt[" α "," T "]" z:max =>
  Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app
    (Pseudofunctor.StrongTrans.Hom.as (Iso.hom α)) ⟨op T⟩) |>.app z

set_option backward.isDefEq.respectTransparency false in
/-- A strong transformation carries the comparison of the two restrictions along a commutative square to
the comparison for its values. -/
theorem squareZeroRestrictionSquareIso_map {X Y : StackInGroupoids.{u}}
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'} {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    (P : Fibre Y T') :
    (f.naturality a.op.toLoc).hom.toNatTrans.app ((restrict Y i).obj P) ≫
        (restrict X a).map ((f.naturality i.op.toLoc).hom.toNatTrans.app P) ≫
          (squareZeroRestrictionSquareIso X w).hom.app ((component f T').obj P) =
      (component f U).map ((squareZeroRestrictionSquareIso Y w).hom.app P) ≫
        (f.naturality j.op.toLoc).hom.toNatTrans.app ((restrict Y b).obj P) ≫
          (restrict X j).map ((f.naturality b.op.toLoc).hom.toNatTrans.app P) := by
  let sq : CommSq i.op.toLoc b.op.toLoc a.op.toLoc j.op.toLoc :=
    ⟨congrArg (fun k : U ⟶ T' => k.op.toLoc) w⟩
  have hiso : ∀ (Z : StackInGroupoids.{u}) (z : Fibre Z T'),
      (Z.toSchPseudofunctor.isoMapOfCommSq sq).hom.toNatTrans.app z =
        (squareZeroRestrictionSquareIso Z w).hom.app z := by
    intro Z z
    simp only [Pseudofunctor.isoMapOfCommSq, Pseudofunctor.mapComp',
      squareZeroRestrictionSquareIso, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_eqToIso, eqToIso.hom, Cat.Hom₂.comp_app, Cat.eqToHom_app,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, NatTrans.comp_app, eqToHom_app]
  have h := f.naturality_isoMapOfCommSq_app sq P
  simp only [Category.assoc] at h
  rw [hiso, hiso] at h
  exact h

/-- Two morphisms between points of a scheme are equal. -/
private theorem schemeStack_hom_eq {V Z : Scheme.{u}} {x y : Fibre (schemeStack V) Z} (f g : x ⟶ y) :
    f = g :=
  Subsingleton.elim (α := (x.down : Discrete (Z ⟶ V)) ⟶ (y.down : Discrete (Z ⟶ V))) f g

section PulledPoint

variable {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
  {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
  (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
  (hu : Rep U' ⟶ S.toSchPseudofunctor)
  (m : (twoFibreProductStack p hu).toSchPseudofunctor ⟶ (twoFibreProductStack p h').toSchPseudofunctor)
  (eFst : m ≫ (Pr₁ p h') ≅ (Pr₁ p hu))

set_option backward.isDefEq.respectTransparency false in
/-- Two points of the base-changed stacks with corresponding components in `X` are identified by the
induced morphism. -/
theorem exists_pulledPoint_iso (B : (twoFibreProductStack p hu).toSchPseudofunctor ⟶ Rep T')
    (θ : (Pr₁ p hu) ≫ p ≅ B ≫ h') (eSnd : m ≫ (Pr₂ p h') ≅ B)
    (hm : eFst.hom ▷ p ≫ θ.hom = (α_ m (Pr₁ p h') p).hom ≫ m ◁ (twoFibreProductComm.{u, u + 1} p h').hom ≫
      (α_ m (Pr₂ p h') h').inv ≫ eSnd.hom ▷ h')
    (Pj : Fibre (twoFibreProductStack p hu) U') (Pi : Fibre (twoFibreProductStack p h') T')
    (μ : (component (Pr₁ p hu) U').obj Pj ≅ (restrict X b).obj ((component (Pr₁ p h') T').obj Pi))
    (d : (component B U').obj Pj ≅ (component (Pr₂ p h') U').obj ((restrict (twoFibreProductStack p h') b).obj Pi))
    (hS : (ValueAt[θ, U'] Pj) ≫ (component h' U').map d.hom =
      (component p U').map μ.hom ≫
        (CategoricalPullback.iso (F := component p U') (G := component h' U')
          ((restrict (twoFibreProductStack p h') b).obj Pi)).hom) :
    ∃ l : (component m U').obj Pj ≅ (restrict (twoFibreProductStack p h') b).obj Pi,
      (component (Pr₁ p h') U').map l.hom = (ValueAt[eFst, U'] Pj) ≫ μ.hom := by
  have h := twoFibreProduct_universal_comm_app p h' _ θ m eFst eSnd hm ⟨op U'⟩ Pj
  let e₁ : (component (m ≫ (Pr₁ p h')) U').obj Pj ≅ (component (Pr₁ p hu) U').obj Pj :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eFst ⟨op U'⟩)).app Pj
  let e₂ : (component (m ≫ (Pr₂ p h')) U').obj Pj ≅ (component B U').obj Pj :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eSnd ⟨op U'⟩)).app Pj
  have he₁ : e₁.hom = ValueAt[eFst, U'] Pj :=
    congrArg (fun t => t.toNatTrans.app Pj) (Pseudofunctor.StrongTrans.isoApp_hom eFst ⟨op U'⟩)
  have he₂ : e₂.hom = ValueAt[eSnd, U'] Pj :=
    congrArg (fun t => t.toNatTrans.app Pj) (Pseudofunctor.StrongTrans.isoApp_hom eSnd ⟨op U'⟩)
  refine ⟨CategoricalPullback.mkIso (F := component p U') (G := component h' U')
    (e₁ ≪≫ μ) (e₂ ≪≫ d) ?_, ?_⟩
  · change (component p U').map (e₁.hom ≫ μ.hom) ≫ _ = _ ≫ (component h' U').map (e₂.hom ≫ d.hom)
    rw [he₁, he₂]
    refine (congrArg (· ≫ _) ((component p U').map_comp _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((component h' U').map_comp _ _)).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hS.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (component h' U').map d.hom) h).trans ?_)
    exact Category.assoc _ _ _
  · exact congrArg (· ≫ μ.hom) he₁

set_option backward.isDefEq.respectTransparency false in
/-- The identification of `exists_pulledPoint_iso` is compatible with identifications of the restrictions
over `U` when its component in `X` is. -/
theorem pulledPoint_iso_restrict
    (tj : Rep U ⟶ (twoFibreProductStack p hu).toSchPseudofunctor)
    (ti : Rep T ⟶ (twoFibreProductStack p h').toSchPseudofunctor)
    (A : Rep U ⟶ (twoFibreProductStack p h').toSchPseudofunctor) (Θ : tj ≫ m ≅ A)
    (Pj : Fibre (twoFibreProductStack p hu) U') (Pi : Fibre (twoFibreProductStack p h') T')
    (μ : (component (Pr₁ p hu) U').obj Pj ≅ (restrict X b).obj ((component (Pr₁ p h') T').obj Pi))
    (z : Fibre (schemeStack U) U) (z' : Fibre (schemeStack T) T)
    (rj : (restrict (twoFibreProductStack p hu) j).obj Pj ≅ (component tj U).obj z)
    (ri : (restrict (twoFibreProductStack p h') i).obj Pi ≅ (component ti T).obj z')
    (pa : (restrict (twoFibreProductStack p h') a).obj ((component ti T).obj z') ≅ (component A U).obj z)
    (hR : (ValueAt[eFst, U] ((component tj U).obj z)) ≫ (component (Pr₁ p hu) U).map rj.inv ≫
        (restrict X j).map μ.hom =
      (component (Pr₁ p h') U).map (ValueAt[Θ, U] z) ≫ (component (Pr₁ p h') U).map pa.inv ≫
        (restrict X a).map ((component (Pr₁ p h') T).map ri.inv) ≫
          (squareZeroRestrictionSquareIso X w).hom.app ((component (Pr₁ p h') T').obj Pi))
    (l : (component m U').obj Pj ≅ (restrict (twoFibreProductStack p h') b).obj Pi)
    (hl : (component (Pr₁ p h') U').map l.hom = (ValueAt[eFst, U'] Pj) ≫ μ.hom) :
    (component m U).map rj.inv ≫ (m.naturality j.op.toLoc).hom.toNatTrans.app Pj ≫
        (restrict (twoFibreProductStack p h') j).map l.hom =
      (ValueAt[Θ, U] z) ≫ pa.inv ≫ (restrict (twoFibreProductStack p h') a).map ri.inv ≫
        (squareZeroRestrictionSquareIso (twoFibreProductStack p h') w).hom.app Pi := by
  -- the component of the comparison of restrictions
  have hQ : (component (Pr₁ p h') U).map
        ((squareZeroRestrictionSquareIso (twoFibreProductStack p h') w).hom.app Pi) =
      (squareZeroRestrictionSquareIso X w).hom.app ((component (Pr₁ p h') T').obj Pi) := by
    have h := squareZeroRestrictionSquareIso_map (Pr₁ p h') w Pi
    refine Eq.trans ?_ (h.symm.trans ?_)
    · refine ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)).symm
      refine (Category.id_comp _).trans ((restrict X j).map_id _)
    · refine (Category.id_comp _).trans ?_
      exact (congrArg (· ≫ _) ((restrict X a).map_id _)).trans (Category.id_comp _)
  have hnat := (eFst.hom.as.app ⟨op U⟩).toNatTrans.naturality rj.inv
  have hmod := congrArg (fun t => t.toNatTrans.app Pj) (eFst.hom.as.naturality j.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hmod
  have hmod' : (component (Pr₁ p h') U).map ((m.naturality j.op.toLoc).hom.toNatTrans.app Pj) ≫
        (restrict X j).map (ValueAt[eFst, U'] Pj) =
      ValueAt[eFst, U] ((restrict (twoFibreProductStack p hu) j).obj Pj) := by
    refine Eq.trans ?_ (hmod.symm.trans (Category.comp_id _))
    refine congrArg (· ≫ (restrict X j).map (ValueAt[eFst, U'] Pj)) ?_
    symm
    change 𝟙 _ ≫ (component (Pr₁ p h') U).map ((m.naturality j.op.toLoc).hom.toNatTrans.app Pj) ≫ 𝟙 _ ≫
      𝟙 _ ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hleft : (component (Pr₁ p h') U).map ((component m U).map rj.inv ≫
        (m.naturality j.op.toLoc).hom.toNatTrans.app Pj ≫
          (restrict (twoFibreProductStack p h') j).map l.hom) =
      (ValueAt[eFst, U] ((component tj U).obj z)) ≫ (component (Pr₁ p hu) U).map rj.inv ≫
        (restrict X j).map μ.hom := by
    have h₁ : (component (Pr₁ p h') U).map ((restrict (twoFibreProductStack p h') j).map l.hom) =
        (restrict X j).map (ValueAt[eFst, U'] Pj) ≫ (restrict X j).map μ.hom :=
      (congrArg (restrict X j).map hl).trans ((restrict X j).map_comp _ _)
    refine ((component (Pr₁ p h') U).map_comp _ _).trans ?_
    refine (congrArg (_ ≫ ·) (((component (Pr₁ p h') U).map_comp _ _).trans
      ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (restrict X j).map μ.hom) hmod'))))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (restrict X j).map μ.hom) hnat).trans ?_)
    exact Category.assoc _ _ _
  have hright : (component (Pr₁ p h') U).map ((ValueAt[Θ, U] z) ≫ pa.inv ≫
        (restrict (twoFibreProductStack p h') a).map ri.inv ≫
          (squareZeroRestrictionSquareIso (twoFibreProductStack p h') w).hom.app Pi) =
      (component (Pr₁ p h') U).map (ValueAt[Θ, U] z) ≫ (component (Pr₁ p h') U).map pa.inv ≫
        (restrict X a).map ((component (Pr₁ p h') T).map ri.inv) ≫
          (squareZeroRestrictionSquareIso X w).hom.app ((component (Pr₁ p h') T').obj Pi) := by
    refine ((component (Pr₁ p h') U).map_comp _ _).trans (congrArg (_ ≫ ·) ?_)
    refine ((component (Pr₁ p h') U).map_comp _ _).trans (congrArg (_ ≫ ·) ?_)
    refine ((component (Pr₁ p h') U).map_comp _ _).trans (congrArg (_ ≫ ·) ?_)
    exact hQ
  exact CategoricalPullback.hom_ext (hleft.trans (hR.trans hright.symm)) (schemeStack_hom_eq _ _)

end PulledPoint

end HodgeAtoms.Stack
