module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_naturality
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_naturality.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_j_hom_laws

public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open _root_.CategoryTheory.Pseudofunctor.CoGrothendieck (ι forget cartesianLift)
open _root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck (forgetComp)

universe vc uc v u w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_zero_section_coherence_composition_fiber"]
theorem scalarZeroRestriction_composition_fiber
    {a b c : LocallyDiscrete Cᵒᵖ} (gOp : a ⟶ b) (hOp : b ⟶ c)
    (x : X.obj ⟨op (unop a.as)⟩)
    (hbase :
      (((Cat.Hom.isoMk (scalarZeroRestriction L (gOp ≫ hOp).as.unop)).hom ≫
        (scalarZeroApp L a.as.unop).toCatHom ◁ ((totalStack P).mapComp gOp hOp).hom).toNatTrans.app x).base =
      (((X.mapComp gOp hOp).hom ▷ (scalarZeroApp L c.as.unop).toCatHom ≫
        (α_ (X.map gOp) (X.map hOp) ((scalarZeroApp L c.as.unop).toCatHom)).hom ≫
        X.map gOp ◁ (Cat.Hom.isoMk (scalarZeroRestriction L hOp.as.unop)).hom ≫
        (α_ (X.map gOp) ((scalarZeroApp L b.as.unop).toCatHom) ((totalStack P).map hOp)).inv ≫
        (Cat.Hom.isoMk (scalarZeroRestriction L gOp.as.unop)).hom ▷ (totalStack P).map hOp ≫
        (α_ ((scalarZeroApp L a.as.unop).toCatHom) ((totalStack P).map gOp)
          ((totalStack P).map hOp)).hom).toNatTrans.app x).base) :
    (((Cat.Hom.isoMk (scalarZeroRestriction L (gOp ≫ hOp).as.unop)).hom ≫
        (scalarZeroApp L a.as.unop).toCatHom ◁ ((totalStack P).mapComp gOp hOp).hom).toNatTrans.app x).fiber =
      ((((X.mapComp gOp hOp).hom ▷ (scalarZeroApp L c.as.unop).toCatHom ≫
        (α_ (X.map gOp) (X.map hOp) ((scalarZeroApp L c.as.unop).toCatHom)).hom ≫
        X.map gOp ◁ (Cat.Hom.isoMk (scalarZeroRestriction L hOp.as.unop)).hom ≫
        (α_ (X.map gOp) ((scalarZeroApp L b.as.unop).toCatHom) ((totalStack P).map hOp)).inv ≫
        (Cat.Hom.isoMk (scalarZeroRestriction L gOp.as.unop)).hom ▷ (totalStack P).map hOp ≫
        (α_ ((scalarZeroApp L a.as.unop).toCatHom) ((totalStack P).map gOp)
          ((totalStack P).map hOp)).hom).toNatTrans.app x).fiber ≫
        eqToHom (hbase ▸ rfl)) := by
  let := L.monoidal
  let := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ} (f : c ⟶ d),
    (P.map f).toFunctor.Monoidal)
  let JP (t : C) := forgetComp P (ι X t)
  let L_P : ∀ {T S : C} (f : T ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)),
      (JP T).obj ((totalStackMap P f).obj e) ⟶ (JP S).obj e :=
    fun f e => cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base f)
  have J_mapHom : ∀ {T S : C} (f : T ⟶ S)
      {e e' : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)} (k : e ⟶ e'),
      (JP T).map ((totalStackMap P f).map k) ≫ L_P f e' = L_P f e ≫ (JP S).map k := by
    intro T S f e e' k
    rw [totalStackMap_map]
    exact totalStackJHom_mapHom f k
  have J_compHom : ∀ {S₂ S₁ S₀ : C} (f : S₁ ⟶ S₀) (h' : S₂ ⟶ S₁)
      (e : Pseudofunctor.CoGrothendieck ((ι X S₀).op.toPseudofunctor.comp P)),
      (JP S₂).map (totalStackMapCompHom P f h' e) ≫ L_P h' ((totalStackMap P f).obj e) ≫ L_P f e =
        L_P (h' ≫ f) e := by
    intro S₂ S₁ S₀ f h' e
    rw [totalStackMapCompHom_eq]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (cart_comp f h' e.base).symm ?_
    let p : P.obj ⟨op ⟨S₀, e.base⟩⟩ := e.fiber
    change (pbEq (cart_comp f h' e.base) p ≫
        (pbComp ((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp f.op.toLoc h'.op.toLoc)).hom.app e.base))
          (cartesianLift (F := X) ((X.map f.op.toLoc).toFunctor.obj e.base) h' ≫
            cartesianLift (F := X) e.base f) p).hom ≫
        (P.map (((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp f.op.toLoc h'.op.toLoc)).hom.app e.base)).op.toLoc)).toFunctor.map
          (pbComp (cartesianLift (F := X) ((X.map f.op.toLoc).toFunctor.obj e.base) h')
            (cartesianLift (F := X) e.base f) p).hom) ≫
        (P.map (((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp f.op.toLoc h'.op.toLoc)).hom.app e.base)).op.toLoc)).toFunctor.map
          (𝟙 _ ≫ (P.map (cartesianLift (F := X) ((X.map f.op.toLoc).toFunctor.obj e.base) h').op.toLoc).toFunctor.map (𝟙 _) ≫
            (pbComp (cartesianLift (F := X) ((X.map f.op.toLoc).toFunctor.obj e.base) h')
              (cartesianLift (F := X) e.base f) p).inv) ≫
        (pbComp ((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp f.op.toLoc h'.op.toLoc)).hom.app e.base))
          (cartesianLift (F := X) ((X.map f.op.toLoc).toFunctor.obj e.base) h' ≫
            cartesianLift (F := X) e.base f) p).inv =
      𝟙 _ ≫ eqToHom _
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    simp [pbEq]
  have J_compInv : ∀ {S₂ S₁ S₀ : C} (f : S₁ ⟶ S₀) (h' : S₂ ⟶ S₁)
      (e : Pseudofunctor.CoGrothendieck ((ι X S₀).op.toPseudofunctor.comp P)),
      (JP S₂).map (totalStackMapCompInv P f h' e) ≫ L_P (h' ≫ f) e =
        L_P h' ((totalStackMap P f).obj e) ≫ L_P f e := by
    intro S₂ S₁ S₀ f h' e
    rw [← J_compHom f h' e, ← Category.assoc, ← (JP S₂).map_comp,
      (totalStack_comparison_laws P).2.2.2.2.1 f h' e, (JP S₂).map_id, Category.id_comp]
  -- Over a morphism of X, the unit comparison defines an arrow of the total category.
  let Z : X.CoGrothendieck → P.CoGrothendieck :=
    fun t => ⟨t, MonoidalCategoryStruct.tensorUnit _⟩
  let unitArrow : ∀ {s t : X.CoGrothendieck}, (s ⟶ t) → (Z s ⟶ Z t) :=
    fun f => ⟨f, Functor.LaxMonoidal.ε (P.map f.op.toLoc).toFunctor⟩
  have unit_comp {s t u : X.CoGrothendieck} (f : s ⟶ t) (g : t ⟶ u) :
      unitArrow (f ≫ g) = unitArrow f ≫ unitArrow g := by
    let : (P.map g.op.toLoc ≫ P.map f.op.toLoc).toFunctor.LaxMonoidal :=
      Functor.LaxMonoidal.comp (P.map g.op.toLoc).toFunctor (P.map f.op.toLoc).toFunctor
    let : NatTrans.IsMonoidal (P.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans :=
      L.restrictionCompMonoidal g f
    have hu := NatTrans.IsMonoidal.unit
      (τ := (P.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change Functor.LaxMonoidal.ε (P.map (f ≫ g).op.toLoc).toFunctor =
      (Functor.LaxMonoidal.ε (P.map f.op.toLoc).toFunctor ≫
        (P.map f.op.toLoc).toFunctor.map (Functor.LaxMonoidal.ε (P.map g.op.toLoc).toFunctor) ≫
        (pbComp f g (MonoidalCategoryStruct.tensorUnit _)).inv) ≫ eqToHom rfl
    rw [eqToHom_refl, Category.comp_id, ← Category.assoc]
    apply (cancel_mono (pbComp f g (MonoidalCategoryStruct.tensorUnit _)).hom).mp
    rw [Category.assoc _ (pbComp f g _).inv, Iso.inv_hom_id, Category.comp_id]
    exact hu
  -- The vertical comparison followed by the lift gives the unit arrow over the base lift.
  have unit_lift {T S : C} (f : T ⟶ S) (y : X.obj ⟨op S⟩) :
      (JP T).map (scalarZeroRestrictionApp L f y).hom ≫
        L_P f (scalarZeroObj L S y) = unitArrow (cartesianLift (F := X) y f) := by
    let v := cartesianLift (F := X) y f
    let t := (ι X T).obj ((X.map f.op.toLoc).toFunctor.obj y)
    let m := unitArrow v
    have hv : (JP T).map (scalarZeroRestrictionApp L f y).hom =
        (ι P t).map m.fiber := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ((ι X T).map_id _) ?_
      let q := (P.map v.op.toLoc).toFunctor.obj (MonoidalCategoryStruct.tensorUnit _)
      change m.fiber ≫ ((P.mapId ⟨op t⟩).inv ≫
          P.map₂ (eqToHom (congrArg (fun k : t ⟶ t => k.op.toLoc)
            ((ι X T).map_id _).symm))).toNatTrans.app q =
        (m.fiber ≫ (P.mapId ⟨op t⟩).inv.toNatTrans.app q) ≫ eqToHom _
      rw [Cat.Hom₂.comp_app, Category.assoc]
      erw [PrelaxFunctor.map₂_eqToHom]
      simp only [Cat.Hom₂.eqToHom_toNatTrans, CategoryTheory.eqToHom_app]
    rw [hv]
    exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_fiber_comp_cartesianLift m
  -- The key equality in `P.CoGrothendieck`, after pushing the cartesian lifts through.
  have EqKey : (JP c.as.unop).map (scalarZeroRestrictionApp L (hOp.as.unop ≫ gOp.as.unop) x).hom ≫
        L_P (hOp.as.unop ≫ gOp.as.unop) (scalarZeroObj L (unop a.as) x) =
      (JP c.as.unop).map ((scalarZeroApp L (unop c.as)).map ((X.mapComp gOp hOp).hom.toNatTrans.app x)) ≫
        (JP c.as.unop).map (scalarZeroRestrictionApp L hOp.as.unop ((X.map gOp).toFunctor.obj x)).hom ≫
        L_P hOp.as.unop (scalarZeroObj L (unop b.as) ((X.map gOp).toFunctor.obj x)) ≫
        (JP b.as.unop).map (scalarZeroRestrictionApp L gOp.as.unop x).hom ≫
        L_P gOp.as.unop (scalarZeroObj L (unop a.as) x) := by
    rw [unit_lift, unit_lift, ← Category.assoc ((JP c.as.unop).map (scalarZeroRestrictionApp L
      hOp.as.unop ((X.map gOp).toFunctor.obj x)).hom), unit_lift]
    have h := congrArg (fun f => unitArrow f) (cart_comp gOp.as.unop hOp.as.unop x)
    rw [unit_comp, unit_comp] at h
    exact h
  -- Cancel both successive lifts by using the inverse composition comparison.
  have cancel_lifts {S₂ S₁ S₀ : C} (f : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
      (e : Pseudofunctor.CoGrothendieck ((ι X S₀).op.toPseudofunctor.comp P))
      {d : Pseudofunctor.CoGrothendieck ((ι X S₂).op.toPseudofunctor.comp P)}
      {p q : d ⟶ (totalStackMap P h).obj ((totalStackMap P f).obj e)}
      (he : (JP S₂).map p ≫ L_P h ((totalStackMap P f).obj e) ≫ L_P f e =
        (JP S₂).map q ≫ L_P h ((totalStackMap P f).obj e) ≫ L_P f e) : p = q := by
    have hh : p ≫ totalStackMapCompInv P f h e = q ≫ totalStackMapCompInv P f h e := by
      apply totalStackJHom_cancel (h ≫ f) e
      rw [(forgetComp P (ι X S₂)).map_comp, (forgetComp P (ι X S₂)).map_comp,
        Category.assoc, Category.assoc, J_compInv]
      exact he
    have hk := congrArg (· ≫ totalStackMapCompHom P f h e) hh
    rwa [Category.assoc, Category.assoc, (totalStack_comparison_laws P).2.2.2.2.1,
      Category.comp_id, Category.comp_id] at hk
  refine Pseudofunctor.CoGrothendieck.Hom.congr ?_
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.Hom.isoMk_hom, NatTrans.toCatHom₂, scalarZeroRestriction_hom_app,
    Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl, Category.id_comp]
  erw [Category.id_comp, Category.comp_id]
  apply cancel_lifts gOp.as.unop hOp.as.unop (scalarZeroObj L a.as.unop x)
  erw [(JP c.as.unop).map_comp, (JP c.as.unop).map_comp, (JP c.as.unop).map_comp]
  simp only [Category.assoc]
  erw [J_compHom, ← Category.assoc _ (L_P hOp.as.unop _) (L_P gOp.as.unop _),
    J_mapHom hOp.as.unop (scalarZeroRestrictionApp L gOp.as.unop x).hom]
  simp only [Category.assoc]
  exact EqKey

end HodgeAtoms.Stack
