module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.helpers
import HodgeAtoms.Nodes.«def».stack_layer.prestack_cocone_descend_hom
import HodgeAtoms.Nodes.«def».stack_layer.torsor_label_comparison
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import TauCeti.CategoryTheory.FiberedCategory.Fiber
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
private lemma comp_alpha2
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {H G : C ⥤ D} (η : H ⟶ G) (forget : D ⥤ E)
    {j j' : E} (j_u : j' ⟶ j)
    (κ : ∀ l : C, j ⟶ forget.obj (H.obj l))
    (hκ : ∀ {l m : C} (a : l ⟶ m),
      κ l ≫ forget.map (H.map a) = κ m) :
    ∀ {l m : C} (a : l ⟶ m),
      (j_u ≫ κ l ≫ forget.map (η.app l)) ≫ forget.map (G.map a) =
        j_u ≫ κ m ≫ forget.map (η.app m) := by
  intro l m a
  have hnat := η.naturality a
  calc
    (j_u ≫ κ l ≫ forget.map (η.app l)) ≫ forget.map (G.map a)
        = j_u ≫ κ l ≫ forget.map (η.app l ≫ G.map a) := by
            simp only [Category.assoc, ← forget.map_comp]
    _ = j_u ≫ κ l ≫ forget.map (H.map a ≫ η.app m) := by rw [hnat]
    _ = j_u ≫ (κ l ≫ forget.map (H.map a)) ≫ forget.map (η.app m) := by
            simp only [Category.assoc, forget.map_comp]
    _ = j_u ≫ κ m ≫ forget.map (η.app m) := by rw [hκ a]

set_option backward.isDefEq.respectTransparency false in
private theorem sliceTotalEss_of_evaluation {S : Scheme.{u}} (G : Grp (Over S))
    {P Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hZ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    [Z.IsPrestack (Scheme.fppfTopology.over S)]
    (post : P.CoGrothendieck ⥤
      StackActionQuotientTotal G
        ((trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup (yonedaGrp.map (𝟙 G))))
    [post.IsEquivalence]
    (hpost : ∀ t : P.CoGrothendieck, (post.obj t).base.base = t.base)
    (d : P ⟶ Z)
    (χ : ∀ (t : P.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)),
      (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩ : Z.Grothendieck) ⟶
        (trivialActionForgetLabels G Z).obj ((post.obj t).fiber.val.obj l))
    (hχheq : ∀ (t : P.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)),
      HEq (χ t l).base
        ((show l.base.base.unop ⟶ ((torsorTotalSpace G).obj (post.obj t).base).X from
            l.fiber.down.as) ≫
          (post.obj t).base.fiber.π ≫ eqToHom (hpost t)).op)
    (hlabel : ∀ (t : P.CoGrothendieck)
      {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)} (a : l ⟶ l'),
      χ t l ≫ (trivialActionForgetLabels G Z).map ((post.obj t).fiber.val.map a) = χ t l')
    (y : Z.CoGrothendieck)
    (q : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (ζ : y.base ≅ q.base) :
    ∃ (t : P.CoGrothendieck)
      (k : y ≅ (Pseudofunctor.CoGrothendieck.map d).obj t)
      (l : q ≅ (post.obj t).base),
      k.hom.base ≫ eqToHom (hpost t).symm = ζ.hom ≫ l.hom.base := by
  have : ∀ b : LocallyDiscrete (Over S)ᵒᵖ, IsGroupoid (Z.obj b) := fun b => hZ b.as
  let A' := (trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup (yonedaGrp.map (𝟙 G))
  let Q := quotientSlice G.X (Over.mk (𝟙 S))
  let K' := Pseudofunctor.CoGrothendieck.map d
  have eq_comp_eqToHom_of_heq : ∀ {X Y Y' : (Over S)ᵒᵖ} {f : X ⟶ Y} {g : X ⟶ Y'}
      (h : HEq f g) (e : Y' = Y), f = g ≫ eqToHom e := by
    intro X Y Y' f g h e; subst e; simpa using eq_of_heq h
  let x : Z.obj ⟨op q.base⟩ := (Z.map ζ.inv.op.toLoc).toFunctor.obj y.fiber
  let m_ζ : (⟨q.base, x⟩ : Z.CoGrothendieck) ⟶ y := ⟨ζ.inv, 𝟙 x⟩
  have : IsIso m_ζ :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber m_ζ
      inferInstance inferInstance
  let ι_y : y ≅ (⟨q.base, x⟩ : Z.CoGrothendieck) := (asIso m_ζ).symm
  have hι_base : ι_y.hom.base = ζ.hom := by
    have h1 : (ι_y.hom ≫ m_ζ).base = 𝟙 y.base :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base ι_y.hom_inv_id
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base] at h1
    exact (cancel_mono ζ.inv).1 (h1.trans ζ.hom_inv_id.symm)
  obtain ⟨φ, κ, hκ_base, hκ_nat⟩ := trivialPullbackEquivariantMap G Z hZ q x
  let y_tot : StackActionQuotientTotal G A' := ⟨q, φ⟩
  let t : P.CoGrothendieck := post.objPreimage y_tot
  let i_tot : post.obj t ≅ y_tot := post.objObjPreimageIso y_tot
  let l_iso : q ≅ (post.obj t).base := (Pseudofunctor.CoGrothendieck.forget _).mapIso i_tot.symm
  let b_t : (post.obj t).base.base = t.base := hpost t
  let u_iso : q.base ≅ t.base :=
    (Pseudofunctor.CoGrothendieck.forget Q).mapIso l_iso ≪≫ eqToIso b_t
  let d_t : Z.obj ⟨op t.base⟩ := (K'.obj t).fiber
  let x_t : Z.obj ⟨op t.base⟩ := (Z.map u_iso.inv.op.toLoc).toFunctor.obj x
  let points_t := SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
  let E_t : points_t ⥤ Z.Grothendieck :=
    (post.obj t).fiber.val ⋙ trivialActionForgetLabels G Z
  let j_u : (⟨op t.base, x_t⟩ : Z.Grothendieck) ⟶ ⟨op q.base, x⟩ :=
    ⟨u_iso.hom.op,
      (Z.mapComp u_iso.inv.op.toLoc u_iso.hom.op.toLoc).inv.toNatTrans.app x ≫
      eqToHom (congrArg (fun f : op q.base ⟶ op q.base => (Z.map f.toLoc).toFunctor.obj x)
        (by
          change u_iso.inv.op ≫ u_iso.hom.op = 𝟙 (op q.base)
          rw [← op_comp, u_iso.hom_inv_id, op_id])) ≫
      (Z.mapId ⟨op q.base⟩).hom.toNatTrans.app x⟩
  let f_tot := (torsorTotalSpace G).map i_tot.hom.base
  let labMap_f : points_t ⥤ SchemeActionLabels G ((torsorTotalSpace G).obj q) :=
    schemeActionLabelsMap G f_tot
  have : IsIso i_tot.hom.fiber :=
    (coherentEquivariantMapFibreGroupoid G A' hZ _).all_isIso i_tot.hom.fiber
  let ξ₀ : (coherentEquivariantMapsPrecomp G A' f_tot).obj φ ⟶ (post.obj t).fiber :=
    eqToHom (stackActionQuotientTotal_fiber_eq G A' i_tot.hom.base φ).symm ≫ inv i_tot.hom.fiber
  let η_c : (labMap_f ⋙ φ.val) ⟶ (post.obj t).fiber.val :=
    Functor.Fiber.fiberInclusion.map ξ₀
  let w' (l : points_t) : φ.val.obj (labMap_f.obj l) ⟶ (post.obj t).fiber.val.obj l :=
    η_c.app l
  let α₂ (l : points_t) : (⟨op t.base, x_t⟩ : Z.Grothendieck) ⟶ E_t.obj l :=
    j_u ≫ κ (labMap_f.obj l) ≫ (trivialActionForgetLabels G Z).map (w' l)
  have ebase_t (l : points_t) : l.base.base = (E_t.obj l).base :=
    (congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).obj
      (Functor.congr_obj (post.obj t).fiber.property l)).symm
  have hα₂_base (l : points_t) : (α₂ l).base = (χ t l).base := by
    let l_y := labMap_f.obj l
    let h_obj : (φ.val.obj l_y).base = ((post.obj t).fiber.val.obj l).base :=
      (Functor.congr_obj φ.property l_y).trans
        (Functor.congr_obj (post.obj t).fiber.property l).symm
    have hw_base : (w' l).base = eqToHom h_obj :=
      PointedTorsorFamily.hom_app_base A' ξ₀ l h_obj
    have hW : ((trivialActionForgetLabels G Z).map (w' l)).base =
        eqToHom (congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).obj h_obj) :=
      (congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).map hw_base).trans
        (eqToHom_map _ _)
    have h_l_inv : i_tot.hom.base.base ≫ u_iso.hom = eqToHom b_t := by
      have hl : l_iso.inv.base ≫ l_iso.hom.base = 𝟙 _ :=
        congrArg Pseudofunctor.CoGrothendieck.Hom.base l_iso.inv_hom_id
      change l_iso.inv.base ≫ (l_iso.hom.base ≫ eqToHom b_t) = eqToHom b_t
      rw [← Category.assoc, hl, Category.id_comp]
    have hχl : (χ t l).base =
        (l.fiber.down.as ≫ (post.obj t).base.fiber.π ≫ eqToHom b_t).op ≫ eqToHom (ebase_t l) :=
      eq_comp_eqToHom_of_heq (hχheq t l) (ebase_t l)
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
      Pseudofunctor.Grothendieck.categoryStruct_comp_base, hκ_base l_y, hW, hχl]
    change u_iso.hom.op ≫ _ = _
    rw [Category.assoc, eqToHom_trans, ← Category.assoc]
    congr 1
    rw [← op_comp]
    congr 1
    change ((l.fiber.down.as ≫ f_tot.hom) ≫ q.fiber.π) ≫ u_iso.hom = _
    rw [Category.assoc l.fiber.down.as, torsorTotalSpace_map_π i_tot.hom.base,
      Category.assoc, Category.assoc, h_l_inv]
  have hcompα₂ : ∀ {l m : points_t} (a : l ⟶ m), α₂ l ≫ E_t.map a = α₂ m := by
    intro l m a
    have hκ : ∀ {l m : points_t} (a : l ⟶ m),
        κ (labMap_f.obj l) ≫ (trivialActionForgetLabels G Z).map
          ((labMap_f ⋙ φ.val).map a) = κ (labMap_f.obj m) := by
      intro l m a
      simpa only [Functor.comp_map] using hκ_nat (labMap_f.map a)
    have h := comp_alpha2 (H := labMap_f ⋙ φ.val) (G := (post.obj t).fiber.val)
      (η := η_c) (forget := trivialActionForgetLabels G Z) (j_u := j_u)
      (κ := fun l => κ (labMap_f.obj l)) hκ a
    dsimp only [α₂, E_t, Functor.comp_map]
    exact h
  let c' (l : points_t) :
      (Z.map (χ t l).base.toLoc).toFunctor.obj x_t ⟶ (E_t.obj l).fiber :=
    eqToHom (congrArg (fun u : op t.base ⟶ (E_t.obj l).base =>
      (Z.map u.toLoc).toFunctor.obj x_t) (hα₂_base l).symm) ≫ (α₂ l).fiber
  have hβ (l : points_t) : (⟨(χ t l).base, c' l⟩ : Pseudofunctor.Grothendieck.Hom
      (⟨op t.base, x_t⟩ : Z.Grothendieck) (E_t.obj l)) = α₂ l :=
    Pseudofunctor.Grothendieck.Hom.ext _ _ (hα₂_base l).symm (by simp [c'])
  have hfib_prop : (post.obj t).fiber.val ⋙ Pseudofunctor.Grothendieck.forget A'.action =
      Grothendieck.forget _ := (post.obj t).fiber.property
  have w_t : E_t ⋙ Pseudofunctor.Grothendieck.forget Z =
      Grothendieck.forget _ ⋙ Grothendieck.forget _ :=
    (congrArg ((post.obj t).fiber.val ⋙ ·) (trivialActionForgetLabels_forget G Z)).trans
      (congrArg (· ⋙ Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) hfib_prop)
  have hbχ (l : points_t) : (χ t l).base =
      ((show l.base.base.unop ⟶ ((torsorTotalSpace G).obj (post.obj t).base).X from
          l.fiber.down.as) ≫
        (show QuotientStackObj G.X (Over.mk (𝟙 S)) (post.obj t).base.base from
          (post.obj t).base.fiber).π ≫ eqToHom b_t).op ≫ (eqToIso w_t).inv.app l := by
    rw [eqToIso.inv, eqToHom_app]
    exact eq_comp_eqToHom_of_heq (hχheq t l) _
  have hcov := torsorLabels_mem_fppfTopology G
    (show QuotientStackObj G.X (Over.mk (𝟙 S)) (post.obj t).base.base from
      (post.obj t).base.fiber) b_t
    (E_t ⋙ Pseudofunctor.Grothendieck.forget Z) (eqToIso w_t) (fun l => (χ t l).base) hbχ
  have hover := torsorLabels_exists_comparison G
    (show QuotientStackObj G.X (Over.mk (𝟙 S)) (post.obj t).base.base from
      (post.obj t).base.fiber) b_t
    (E_t ⋙ Pseudofunctor.Grothendieck.forget Z) (eqToIso w_t) (fun l => (χ t l).base) hbχ
  obtain ⟨θ', -, -⟩ := prestack_cocone_existsUnique_hom
    (Scheme.fppfTopology.over S) hZ d_t x_t E_t
    (fun l => (χ t l).base) (fun l => (χ t l).fiber) c'
    (fun a => hlabel t a) (fun {l m} a => by rw [hβ l, hβ m]; exact hcompα₂ a) hcov hover
  have : IsIso θ' := (hZ (op t.base)).all_isIso θ'
  let m_k : K'.obj t ⟶ (⟨q.base, x⟩ : Z.CoGrothendieck) := ⟨u_iso.inv, θ'⟩
  have : IsIso m_k :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber m_k
      inferInstance inferInstance
  let k₀ : (⟨q.base, x⟩ : Z.CoGrothendieck) ≅ K'.obj t := (asIso m_k).symm
  have hk0_base : k₀.hom.base = u_iso.hom := by
    have h1 : (k₀.hom ≫ m_k).base = 𝟙 q.base :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base k₀.hom_inv_id
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base] at h1
    exact (cancel_mono u_iso.inv).1 (h1.trans u_iso.hom_inv_id.symm)
  let k_iso : y ≅ K'.obj t := ι_y ≪≫ k₀
  refine ⟨t, k_iso, l_iso, ?_⟩
  change (ι_y.hom ≫ k₀.hom).base ≫ eqToHom b_t.symm = ζ.hom ≫ l_iso.hom.base
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hι_base, hk0_base]
  change (ζ.hom ≫ (l_iso.hom.base ≫ eqToHom b_t)) ≫ eqToHom b_t.symm = ζ.hom ≫ l_iso.hom.base
  simp [Category.assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- Essential surjectivity of the slice total square for the trivial action quotient. -/
theorem trivialActionQuotient_sliceTotalEss {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S)
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc) :
    let A' := (trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup (yonedaGrp.map (𝟙 G))
    let P := stackActionQuotientSlicePresentation G F A'
    let Q := quotientSlice G.X (Over.mk (𝟙 S))
    let K' := Pseudofunctor.CoGrothendieck.map desc
    let p' := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
    let sq : K' ⋙ Pseudofunctor.CoGrothendieck.forget F.val =
        p' ⋙ Pseudofunctor.CoGrothendieck.forget Q := P.2.property.symm
    ∀ (y : F.val.CoGrothendieck) (q : Q.CoGrothendieck)
      (ζ : (Pseudofunctor.CoGrothendieck.forget F.val).obj y ≅
        (Pseudofunctor.CoGrothendieck.forget Q).obj q),
      ∃ (t : P.1.CoGrothendieck) (k : y ≅ K'.obj t) (l : q ≅ p'.obj t),
        (Pseudofunctor.CoGrothendieck.forget F.val).map k.hom ≫ eqToHom (Functor.congr_obj sq t) =
          ζ.hom ≫ (Pseudofunctor.CoGrothendieck.forget Q).map l.hom := by
  intro A' P Q K' p' sq y q ζ
  let A := trivialCoherentAction (yonedaGrp.obj G) F.val
  let post := P.2.val.functor ⋙ stackActionQuotientTotalMap G
    (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 G))
      (A := A) (A' := A) (𝟙 A.action))
  have : post.IsEquivalence := trivialActionPost_isEquivalence G F
  have : F.val.IsPrestack (Scheme.fppfTopology.over S) := F.property.2.toIsPrestack
  obtain ⟨χ, hχheq, hlabel, -⟩ := hdesc
  exact sliceTotalEss_of_evaluation (S := S) (G := G) (P := P.1) (Z := F.val)
    (hZ := F.property.1) (post := post)
    (hpost := fun x => Functor.congr_obj P.2.property x)
    (d := desc) (χ := χ) (hχheq := hχheq) (hlabel := hlabel)
    (y := y) (q := q) (ζ := ζ)

end HodgeAtoms.Stack
