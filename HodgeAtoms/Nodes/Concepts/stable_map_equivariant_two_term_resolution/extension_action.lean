module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.move_iso
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.from_labelled.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.unit_point
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.product_points

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (hG : ∀ X : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨X⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
variable {G : Grp (Over S)}
    {L : F.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}

/-- The product law of a torsor linearization, written with arbitrary equalities identifying the three vertices of the action triangle. -/
theorem framePointProduct (W : FrameTorsorLinearization act G L)
    (x y z : F.CoGrothendieck)
    (p g h : (yonedaGrp.obj T).obj (op x.base))
    (r : (yonedaGrp.obj T).obj (op y.base)) (b : (yonedaGrp.obj T).obj (op z.base))
    (hb : HEq b g) (hr : HEq r h) (hp : p = g * h)
    (e₁ : x = y) (e₂ : act.totalObj y r = z) (e₃ : act.totalObj z b = act.totalObj x p) :
    (W.iso x p).hom = eqToHom (congrArg L.obj e₁) ≫ (W.iso y r).hom ≫
      eqToHom (congrArg L.obj e₂) ≫ (W.iso z b).hom ≫ eqToHom (congrArg L.obj e₃) := by
  subst y
  obtain rfl : r = h := eq_of_heq hr
  subst z
  obtain rfl : b = g := eq_of_heq hb
  subst p
  simp only [eqToHom_refl, Category.id_comp, ← Category.assoc]
  exact eq_of_heq ((W.mul x _ _).symm.trans (CategoryTheory.comp_eqToHom_heq _ _).symm)

/-- A diagram of objects moved by compatible group points carries the induced natural isomorphism on torsors. Its identity and triangle laws can be tested on the group labels. -/
theorem frameTotalActionIso (W : FrameTorsorLinearization act G L)
    {Z : Type*} [Category* Z] (P R : Z ⥤ F.CoGrothendieck)
    (t : ∀ z, (yonedaGrp.obj T).obj (op (P.obj z).base))
    (h : ∀ z, R.obj z = act.totalObj (P.obj z) (t z))
    (hm : ∀ {x y : Z} (f : x ⟶ y), ∃ e : (yonedaGrp.obj T).map (P.map f).base.op (t y) = t x,
      R.map f ≫ eqToHom (h y) = eqToHom (h x) ≫ act.totalMap (P.map f) e) :
    ∃ i : P ⋙ L ≅ R ⋙ L,
      (∀ z, ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map (i.hom.app z) = eqToHom h) ∧
      (∀ z (e : P.obj z = R.obj z), t z = 1 → i.hom.app z = eqToHom (congrArg L.obj e)) ∧
      ∀ m r b (e₁ : P.obj m = P.obj r) (e₂ : R.obj r = P.obj b) (e₃ : R.obj b = R.obj m),
        (∃ g h : (yonedaGrp.obj T).obj (op (P.obj m).base),
          HEq (t b) g ∧ HEq (t r) h ∧ t m = g * h) →
        i.hom.app m = eqToHom (congrArg L.obj e₁) ≫ i.hom.app r ≫
          eqToHom (congrArg L.obj e₂) ≫ i.hom.app b ≫ eqToHom (congrArg L.obj e₃) := by
  let i : P ⋙ L ≅ R ⋙ L :=
    NatIso.ofComponents (fun z => W.iso (P.obj z) (t z) ≪≫ eqToIso (congrArg L.obj (h z).symm))
      (fun {x y} f => by
        obtain ⟨e,he⟩ := hm f
        have H := congrArg L.map he
        rw [L.map_comp, L.map_comp, eqToHom_map, eqToHom_map] at H
        change L.map (P.map f) ≫ (W.iso (P.obj y) (t y)).hom ≫ eqToHom (congrArg L.obj (h y).symm) =
          ((W.iso (P.obj x) (t x)).hom ≫ eqToHom (congrArg L.obj (h x).symm)) ≫ L.map (R.map f)
        apply (cancel_mono (eqToHom (congrArg L.obj (h y)))).mp
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rw [H, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
        exact W.natural _ e)
  have hi (z : Z) : i.hom.app z = (W.iso (P.obj z) (t z)).hom ≫ eqToHom (congrArg L.obj (h z).symm) := rfl
  refine ⟨i, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨e,he⟩ := W.base (P.obj z) (t z)
    have H := (congrArg (Over.forget S).map he).trans (eqToHom_map _ _)
    let π := totalProj (quotientSlice G.X (Over.mk (𝟙 S)))
    have H' : π.map (W.iso (P.obj z) (t z)).hom = eqToHom (congrArg (Over.forget S).obj e) := H
    change ∃ k, π.map _ = eqToHom k
    rw [hi, π.map_comp, H', eqToHom_map, eqToHom_trans]
    exact ⟨_,rfl⟩
  · intro z e ht
    have k : HEq (W.iso (P.obj z) (t z)).hom (𝟙 (L.obj (P.obj z))) := by
      rw [ht]
      exact W.unit _
    rw [hi]
    exact eq_of_heq ((CategoryTheory.comp_eqToHom_heq _ _).trans
      (k.trans (CategoryTheory.eqToHom_heq_id_dom _ _ _).symm))
  · rintro m r b e₁ e₂ e₃ ⟨g,k,hb,hr,hp⟩
    have H := framePointProduct act W (P.obj m) (P.obj r) (P.obj b) (t m) g k (t r) (t b)
      hb hr hp e₁ ((h r).symm.trans e₂) ((h b).symm.trans (e₃.trans (h m)))
    rw [hi, hi, hi, H]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- A linearization on the total category of a slice stack induces a vertical isomorphism on the total action product after slice extension. Its components satisfy the unit and multiplication equations on the given stack action faces. -/
theorem frameActionOnExtension
    (a : DmStackGroupAction (G := T.X) (StackOver.ofSlice F hG hs).X (StackOver.ofSlice F hG hs).toBase)
    (ha : a.smul = sliceExtensionActionMorphism hG hs act)
    (W : FrameTorsorLinearization act G L) :
    let M := StackOver.ofSlice F hG hs
    let q := groupSchemeActionProjectionPseudofunctor T.X M
    let C := sliceExtensionTotalComparison F ⋙ L
    let m := a.mulWhisker
    let r := a.faceDrop
    let b := a.assoc.vcomp a.actWhisker
    let u₀ := a.unitMap_snd.trans a.one_smul.symm
    let u₁ := a.mulWhisker_snd.trans a.faceDrop_snd.symm
    let u₂ := (equivariantLinearization_hbq S T.X a).symm
    let u₃ := a.mul_smul.symm
    ∃ i : map q ⋙ C ≅ map a.smul ⋙ C,
      (∀ z, ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map (i.hom.app z) = eqToHom h) ∧
      (∀ x : M.X.toSchPseudofunctor.CoGrothendieck, i.hom.app ((map a.unitMap).obj x) =
        eqToHom (congrArg (fun k => C.obj ((map k).obj x)) u₀)) ∧
      ∀ x : (tripDom (G := T.X) M.toBase).toSchPseudofunctor.CoGrothendieck,
        i.hom.app ((map m).obj x) =
        eqToHom (congrArg (fun k => C.obj ((map k).obj x)) u₁) ≫
        i.hom.app ((map r).obj x) ≫
        eqToHom (congrArg (fun k => C.obj ((map k).obj x)) u₂) ≫
        i.hom.app ((map b).obj x) ≫
        eqToHom (congrArg (fun k => C.obj ((map k).obj x)) u₃) := by
  intro M q C m r b u₀ u₁ u₂ u₃
  have hp := frameProductGroupPoints hG hs act a ha
  have ho := frameUnitGroupPoint hG hs (T := T) a
  let Z := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor
  let P := map q ⋙ sliceExtensionTotalComparison F
  let t : ∀ z : Z.CoGrothendieck, (yonedaGrp.obj T).obj (op (P.obj z).base) :=
    fun z => sliceExtensionActionGroupPoint hG hs z.base z.fiber
  let R := map a.smul ⋙ sliceExtensionTotalComparison F
  have H : ∀ z, R.obj z = act.totalObj (P.obj z) (t z) := by
    unfold R
    rw [ha]
    intro z
    rfl
  have Hm : ∀ {x y : Z.CoGrothendieck} (f : x ⟶ y),
      ∃ e : (yonedaGrp.obj T).map (P.map f).base.op (t y) = t x,
        R.map f ≫ eqToHom (H y) = eqToHom (H x) ≫ act.totalMap (P.map f) e := by
    intro x y f
    unfold R at H ⊢
    revert H
    rw [ha]
    intro H
    obtain ⟨e,he⟩ := sliceExtensionActionMorphism_totalComparison_map hG hs act f
    refine ⟨e, ?_⟩
    exact (Category.comp_id _).trans (he.trans (Category.id_comp _).symm)
  obtain ⟨i,hv,hu,hm⟩ := frameTotalActionIso act W P R t H Hm
  refine ⟨i,hv,fun x => ?_,fun x => ?_⟩
  · exact hu ((map a.unitMap).obj x)
      (congrArg (fun k => (sliceExtensionTotalComparison F).obj ((map k).obj x)) u₀) (ho x)
  · exact hm ((map m).obj x) ((map r).obj x) ((map b).obj x)
      (congrArg (fun k => (sliceExtensionTotalComparison F).obj ((map k).obj x)) u₁)
      (congrArg (fun k => (sliceExtensionTotalComparison F).obj ((map k).obj x)) u₂)
      (congrArg (fun k => (sliceExtensionTotalComparison F).obj ((map k).obj x)) u₃) (hp x)

end HodgeAtoms
