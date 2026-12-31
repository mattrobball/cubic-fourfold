module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.helpers
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.prestack_cocone_descend_hom
import HodgeAtoms.Nodes.«def».stack_layer.torsor_label_comparison
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import TauCeti.CategoryTheory.FiberedCategory.Fiber
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


set_option backward.isDefEq.respectTransparency false in
private theorem sliceTotalFull_of_evaluation {S : Scheme.{u}} (G : Grp (Over S))
    {P Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    [hZ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩)]
    [Z.IsPrestack (Scheme.fppfTopology.over S)]
    (post : P.CoGrothendieck ⥤
      StackActionQuotientTotal G
        ((trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup (yonedaGrp.map (𝟙 G))))
    [post.IsEquivalence]
    (hpost : ∀ t : P.CoGrothendieck, (post.obj t).base.base = t.base)
    (hpost_hom : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t'),
      (post.map m).base.base = eqToHom (hpost t) ≫ m.base ≫ eqToHom (hpost t').symm)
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
    (hmor : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t')
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)),
      (⟨((Pseudofunctor.CoGrothendieck.map d).map m).base.op,
        inv ((Pseudofunctor.CoGrothendieck.map d).map m).fiber⟩ :
        (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t').base,
          ((Pseudofunctor.CoGrothendieck.map d).obj t').fiber⟩ : Z.Grothendieck) ⟶
          ⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
            ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩) ≫ χ t l ≫
        (trivialActionForgetLabels G Z).map
          ((Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l) =
        χ t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map (post.map m).base)).obj l))
    {t t' : P.CoGrothendieck}
    (β : (Pseudofunctor.CoGrothendieck.map d).obj t ⟶
      (Pseudofunctor.CoGrothendieck.map d).obj t')
    (gmap : (post.obj t).base ⟶ (post.obj t').base)
    (hcompat : β.base ≫ eqToHom (hpost t').symm = eqToHom (hpost t).symm ≫ gmap.base) :
    ∃ m : t ⟶ t',
      (Pseudofunctor.CoGrothendieck.map d).map m = β ∧ (post.map m).base = gmap := by
  have : ∀ b : LocallyDiscrete (Over S)ᵒᵖ, IsGroupoid (Z.obj b) := fun b => hZ b.as
  let A' := (trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup (yonedaGrp.map (𝟙 G))
  let K' := Pseudofunctor.CoGrothendieck.map d
  let z (x : P.CoGrothendieck) : Z.Grothendieck := ⟨op (K'.obj x).base, (K'.obj x).fiber⟩
  let reverse_β : z t' ⟶ z t := ⟨β.base.op, inv β.fiber⟩
  let points (x : P.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj x).base)
  let eval (x : P.CoGrothendieck) (l : points x) :=
    (trivialActionForgetLabels G Z).obj ((post.obj x).fiber.val.obj l)
  let labMap : points t ⥤ points t' :=
    schemeActionLabelsMap G ((torsorTotalSpace G).map gmap)
  let y₁ : CoherentEquivariantMaps G A' ((torsorTotalSpace G).obj (post.obj t).base) :=
    (post.obj t).fiber
  let y₂ : CoherentEquivariantMaps G A' ((torsorTotalSpace G).obj (post.obj t).base) :=
    (coherentEquivariantMapsPrecomp G A' ((torsorTotalSpace G).map gmap)).obj (post.obj t').fiber
  have hbase_obj (l : points t) : (y₁.val.obj l).base = (y₂.val.obj l).base :=
    (Functor.congr_obj y₁.property l).trans (Functor.congr_obj y₂.property l).symm
  have h_fbase (l : points t) : (eval t l).base = (eval t' (labMap.obj l)).base :=
    congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).obj (hbase_obj l)
  have ebase (x : P.CoGrothendieck) (l : points x) : l.base.base = (eval x l).base :=
    (congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).obj
      (Functor.congr_obj (post.obj x).fiber.property l)).symm
  have eq_comp_eqToHom_of_heq : ∀ {X Y Y' : (Over S)ᵒᵖ} {f : X ⟶ Y} {g : X ⟶ Y'}
      (h : HEq f g) (e : Y' = Y), f = g ≫ eqToHom e := by
    intro X Y Y' f g h e; subst e; simpa using eq_of_heq h
  have hrearr : eqToHom (hpost t) ≫ β.base = gmap.base ≫ eqToHom (hpost t') := by
    have h1 := congrArg (fun f => eqToHom (hpost t) ≫ f ≫ eqToHom (hpost t')) hcompat
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h1
  have hχbase (x : P.CoGrothendieck) (l : points x) :
      (χ x l).base =
        (l.fiber.down.as ≫ (post.obj x).base.fiber.π ≫ eqToHom (hpost x)).op ≫
          eqToHom (ebase x l) :=
    eq_comp_eqToHom_of_heq (hχheq x l) (ebase x l)
  have hfill_base (l : points t) :
      (reverse_β ≫ χ t l).base ≫ eqToHom (h_fbase l) = (χ t' (labMap.obj l)).base := by
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hχbase t l, hχbase t' (labMap.obj l)]
    rw [Category.assoc, Category.assoc, eqToHom_trans, ← Category.assoc]
    congr 1
    change β.base.op ≫ _ = _
    rw [← op_comp]
    congr 1
    have hπ : ((torsorTotalSpace G).map gmap).hom ≫ (post.obj t').base.fiber.π =
        (post.obj t).base.fiber.π ≫ gmap.base := torsorTotalSpace_map_π gmap
    rw [Category.assoc, Category.assoc, hrearr, ← Category.assoc (post.obj t).base.fiber.π,
      ← hπ, Category.assoc, ← Category.assoc]
    rfl
  have fillSpec (l : points t) := groth_existsUnique_vertical (P := Z)
    (reverse_β ≫ χ t l) (χ t' (labMap.obj l)) (h_fbase l) (hfill_base l)
  let u (l : points t) : eval t l ⟶ eval t' (labMap.obj l) := (fillSpec l).choose
  have hu_base (l : points t) : (u l).base = eqToHom (h_fbase l) := (fillSpec l).choose_spec.1.1
  have hu_comp (l : points t) : reverse_β ≫ χ t l ≫ u l = χ t' (labMap.obj l) := by
    rw [← Category.assoc]
    exact (fillSpec l).choose_spec.1.2
  have hu_unique (l : points t) (w : eval t l ⟶ eval t' (labMap.obj l))
      (hw1 : w.base = eqToHom (h_fbase l)) (hw2 : reverse_β ≫ χ t l ≫ w = χ t' (labMap.obj l)) :
      w = u l :=
    (fillSpec l).choose_spec.2 w ⟨hw1, by rwa [← Category.assoc] at hw2⟩
  have hlift (l : points t) := trivialActionForgetLabels_lift_hom G Z
    (eqToHom (hbase_obj l)) (u l)
    ((hu_base l).trans (eqToHom_map (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
      (hbase_obj l)).symm)
  let v (l : points t) : y₁.val.obj l ⟶ y₂.val.obj l := (hlift l).choose
  have hv_base (l : points t) : (v l).base = eqToHom (hbase_obj l) := (hlift l).choose_spec.1
  have hv_map (l : points t) : (trivialActionForgetLabels G Z).map (v l) = u l :=
    (hlift l).choose_spec.2
  have hnat : ∀ {l₁ l₂ : points t} (a : l₁ ⟶ l₂),
      v l₁ ≫ y₂.val.map a = y₁.val.map a ≫ v l₂ := by
    intro l₁ l₂ a
    have hy₁_a : (y₁.val.map a).base = eqToHom (Functor.congr_obj y₁.property l₁) ≫ a.base ≫
        eqToHom (Functor.congr_obj y₁.property l₂).symm := Functor.congr_hom y₁.property a
    have hy₂_a : (y₂.val.map a).base = eqToHom (Functor.congr_obj y₂.property l₁) ≫ a.base ≫
        eqToHom (Functor.congr_obj y₂.property l₂).symm := Functor.congr_hom y₂.property a
    have hbase_eq : (v l₁ ≫ y₂.val.map a).base = (y₁.val.map a ≫ v l₂).base := by
      rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
        Pseudofunctor.Grothendieck.categoryStruct_comp_base, hv_base l₁, hv_base l₂, hy₁_a, hy₂_a]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    refine trivialActionForgetLabels_hom_ext G Z hbase_eq ?_
    refine groth_cancel (P := Z) (reverse_β ≫ χ t l₁) _ _
      (congrArg Grothendieck.Hom.base hbase_eq) ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hv_map l₁, hv_map l₂,
      ← Category.assoc, Category.assoc reverse_β, hu_comp l₁]
    have hL : χ t' (labMap.obj l₁) ≫
        (trivialActionForgetLabels G Z).map (y₂.val.map a) = χ t' (labMap.obj l₂) :=
      hlabel t' (labMap.map a)
    rw [hL, ← Category.assoc, Category.assoc reverse_β, hlabel t a, Category.assoc, hu_comp l₂]
  let ν : y₁.val ⟶ y₂.val := { app := v, naturality := fun _ _ a => (hnat a).symm }
  have hν : ((Functor.whiskeringRight (points t) _ _).obj
      (Pseudofunctor.Grothendieck.forget A'.action)).IsHomLift
      (𝟙 (Grothendieck.forget (schemeActionPoints G
        ((torsorTotalSpace G).obj (post.obj t).base).X ⋙ discreteCat.{u, u}))) ν := by
    apply IsHomLift.of_fac' _ _ _ y₁.property y₂.property
    apply NatTrans.ext
    funext l
    refine (hv_base l).trans ?_
    simp
  let v_fib : y₁ ⟶ y₂ := ⟨ν, hν⟩
  let n : post.obj t ⟶ post.obj t' := ⟨gmap, v_fib⟩
  let m : t ⟶ t' := post.preimage n
  have hpm : post.map m = n := post.map_preimage n
  have hp_m : (post.map m).base = gmap := congrArg Pseudofunctor.CoGrothendieck.Hom.base hpm
  have hm_base : (K'.map m).base = β.base := by
    have hprop := hpost_hom m
    rw [hp_m] at hprop
    have h1 := congrArg (fun f => f ≫ eqToHom (hpost t')) hprop
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h1
    exact (cancel_epi (eqToHom (hpost t))).1 (h1.symm.trans hrearr.symm)
  let reverse_m : z t' ⟶ z t := ⟨(K'.map m).base.op, inv (K'.map m).fiber⟩
  have hhmor : ∀ (a : post.obj t ⟶ post.obj t'), post.map m = a →
      ∀ l : points t,
        reverse_m ≫ χ t l ≫ (trivialActionForgetLabels G Z).map
          ((Functor.Fiber.fiberInclusion.map a.fiber).app l) =
        χ t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map a.base)).obj l) := by
    rintro a rfl l
    exact hmor m l
  have hrev_eq : reverse_m = reverse_β := by
    let E_t := (post.obj t).fiber.val ⋙ trivialActionForgetLabels G Z
    have hfib_prop : (post.obj t).fiber.val ⋙ Pseudofunctor.Grothendieck.forget A'.action =
        Grothendieck.forget _ := (post.obj t).fiber.property
    have w_t : E_t ⋙ Pseudofunctor.Grothendieck.forget Z =
        Grothendieck.forget _ ⋙ Grothendieck.forget _ :=
      (congrArg ((post.obj t).fiber.val ⋙ ·) (trivialActionForgetLabels_forget G Z)).trans
        (congrArg (· ⋙ Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) hfib_prop)
    have hbχ (l : points t) : (χ t l).base =
        ((show l.base.base.unop ⟶ ((torsorTotalSpace G).obj (post.obj t).base).X from
            l.fiber.down.as) ≫
          (show QuotientStackObj G.X (Over.mk (𝟙 S)) (post.obj t).base.base from
            (post.obj t).base.fiber).π ≫ eqToHom (hpost t)).op ≫ (eqToIso w_t).inv.app l := by
      rw [eqToIso.inv, eqToHom_app]
      exact eq_comp_eqToHom_of_heq (hχheq t l) _
    have hcover_t := torsorLabels_mem_fppfTopology G
      (show QuotientStackObj G.X (Over.mk (𝟙 S)) (post.obj t).base.base from
        (post.obj t).base.fiber) (hpost t)
      (E_t ⋙ Pseudofunctor.Grothendieck.forget Z) (eqToIso w_t) (fun l => (χ t l).base) hbχ
    have hcov : Sieve.ofArrows (fun l : points t => (eval t' (labMap.obj l)).base.unop)
        (fun l => (χ t l ≫ u l).base.unop) ∈ Scheme.fppfTopology.over S t.base := by
      refine (Scheme.fppfTopology.over S).superset_covering ?_ hcover_t
      rintro V _ ⟨V', k, _, ⟨l⟩, rfl⟩
      have : IsIso (u l).base := by rw [hu_base l]; infer_instance
      refine ⟨_, k ≫ (inv (u l).base).unop, _, ⟨l⟩, ?_⟩
      have e₁ : (χ t l ≫ u l).base.unop = (u l).base.unop ≫ (χ t l).base.unop := rfl
      have e₂ : (inv (u l).base).unop ≫ (u l).base.unop = 𝟙 _ :=
        congrArg Quiver.Hom.unop (IsIso.hom_inv_id (u l).base)
      rw [e₁, Category.assoc, reassoc_of% e₂]
    refine prestack_grothendieck_hom_ext (C := Over S) (F := Z)
      (J := Scheme.fppfTopology.over S) hZ
      (p := z t') (q := z t) reverse_m reverse_β
      (congrArg Quiver.Hom.op hm_base) (L := points t)
      (e := fun l => eval t' (labMap.obj l))
      (r := fun l => χ t l ≫ u l) hcov fun l => ?_
    have hm_l := hhmor n hpm l
    have hn_app : (Functor.Fiber.fiberInclusion.map n.fiber).app l = v l := rfl
    rw [hn_app, hv_map l] at hm_l
    exact hm_l.trans (hu_comp l).symm
  have hK_m : K'.map m = β :=
    coGrothendieck_eq_of_reverse_eq (C := Over S) (Z := Z)
      (a := K'.obj t) (b := K'.obj t') (f := K'.map m) (g := β) hrev_eq
  exact ⟨m, hK_m, hp_m⟩

set_option backward.isDefEq.respectTransparency false in
private theorem sliceTotalFull_unique {S : Scheme.{u}} (G : Grp (Over S))
    {P Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    [hZ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩)]
    [Z.IsPrestack (Scheme.fppfTopology.over S)]
    (post : P.CoGrothendieck ⥤
      StackActionQuotientTotal G
        ((trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup (yonedaGrp.map (𝟙 G))))
    [post.IsEquivalence]
    (hpost : ∀ t : P.CoGrothendieck, (post.obj t).base.base = t.base)
    (hpost_hom : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t'),
      (post.map m).base.base = eqToHom (hpost t) ≫ m.base ≫ eqToHom (hpost t').symm)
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
    (hmor : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t')
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)),
      (⟨((Pseudofunctor.CoGrothendieck.map d).map m).base.op,
        inv ((Pseudofunctor.CoGrothendieck.map d).map m).fiber⟩ :
        (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t').base,
          ((Pseudofunctor.CoGrothendieck.map d).obj t').fiber⟩ : Z.Grothendieck) ⟶
          ⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
            ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩) ≫ χ t l ≫
        (trivialActionForgetLabels G Z).map
          ((Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l) =
        χ t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map (post.map m).base)).obj l))
    {t t' : P.CoGrothendieck}
    (β : (Pseudofunctor.CoGrothendieck.map d).obj t ⟶
      (Pseudofunctor.CoGrothendieck.map d).obj t')
    (gmap : (post.obj t).base ⟶ (post.obj t').base)
    (hcompat : β.base ≫ eqToHom (hpost t').symm = eqToHom (hpost t).symm ≫ gmap.base)
    (m₁ : t ⟶ t') (hK₁ : (Pseudofunctor.CoGrothendieck.map d).map m₁ = β)
    (hp₁ : (post.map m₁).base = gmap)
    (m : t ⟶ t') (hK_m : (Pseudofunctor.CoGrothendieck.map d).map m = β)
    (hp_m : (post.map m).base = gmap) :
    m₁ = m := by
  have : ∀ b : LocallyDiscrete (Over S)ᵒᵖ, IsGroupoid (Z.obj b) := fun b => hZ b.as
  let A' := (trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup (yonedaGrp.map (𝟙 G))
  let K' := Pseudofunctor.CoGrothendieck.map d
  let z (x : P.CoGrothendieck) : Z.Grothendieck := ⟨op (K'.obj x).base, (K'.obj x).fiber⟩
  let reverse_β : z t' ⟶ z t := ⟨β.base.op, inv β.fiber⟩
  let points (x : P.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj x).base)
  let eval (x : P.CoGrothendieck) (l : points x) :=
    (trivialActionForgetLabels G Z).obj ((post.obj x).fiber.val.obj l)
  let labMap : points t ⥤ points t' :=
    schemeActionLabelsMap G ((torsorTotalSpace G).map gmap)
  let y₁ : CoherentEquivariantMaps G A' ((torsorTotalSpace G).obj (post.obj t).base) :=
    (post.obj t).fiber
  let y₂ : CoherentEquivariantMaps G A' ((torsorTotalSpace G).obj (post.obj t).base) :=
    (coherentEquivariantMapsPrecomp G A' ((torsorTotalSpace G).map gmap)).obj (post.obj t').fiber
  have hbase_obj (l : points t) : (y₁.val.obj l).base = (y₂.val.obj l).base :=
    (Functor.congr_obj y₁.property l).trans (Functor.congr_obj y₂.property l).symm
  have h_fbase (l : points t) : (eval t l).base = (eval t' (labMap.obj l)).base :=
    congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).obj (hbase_obj l)
  have ebase (x : P.CoGrothendieck) (l : points x) : l.base.base = (eval x l).base :=
    (congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).obj
      (Functor.congr_obj (post.obj x).fiber.property l)).symm
  have eq_comp_eqToHom_of_heq : ∀ {X Y Y' : (Over S)ᵒᵖ} {f : X ⟶ Y} {g : X ⟶ Y'}
      (h : HEq f g) (e : Y' = Y), f = g ≫ eqToHom e := by
    intro X Y Y' f g h e; subst e; simpa using eq_of_heq h
  have hrearr : eqToHom (hpost t) ≫ β.base = gmap.base ≫ eqToHom (hpost t') := by
    have h1 := congrArg (fun f => eqToHom (hpost t) ≫ f ≫ eqToHom (hpost t')) hcompat
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h1
  have hχbase (x : P.CoGrothendieck) (l : points x) :
      (χ x l).base =
        (l.fiber.down.as ≫ (post.obj x).base.fiber.π ≫ eqToHom (hpost x)).op ≫
          eqToHom (ebase x l) :=
    eq_comp_eqToHom_of_heq (hχheq x l) (ebase x l)
  have hfill_base (l : points t) :
      (reverse_β ≫ χ t l).base ≫ eqToHom (h_fbase l) = (χ t' (labMap.obj l)).base := by
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hχbase t l, hχbase t' (labMap.obj l)]
    rw [Category.assoc, Category.assoc, eqToHom_trans, ← Category.assoc]
    congr 1
    change β.base.op ≫ _ = _
    rw [← op_comp]
    congr 1
    have hπ : ((torsorTotalSpace G).map gmap).hom ≫ (post.obj t').base.fiber.π =
        (post.obj t).base.fiber.π ≫ gmap.base := torsorTotalSpace_map_π gmap
    rw [Category.assoc, Category.assoc, hrearr, ← Category.assoc (post.obj t).base.fiber.π,
      ← hπ, Category.assoc, ← Category.assoc]
    rfl
  have fillSpec (l : points t) := groth_existsUnique_vertical (P := Z)
    (reverse_β ≫ χ t l) (χ t' (labMap.obj l)) (h_fbase l) (hfill_base l)
  have hcomp_eq : ∀ (a b : post.obj t ⟶ post.obj t'),
      a.base = gmap → b.base = gmap →
      (∀ l : points t,
        reverse_β ≫ χ t l ≫ (trivialActionForgetLabels G Z).map
          ((Functor.Fiber.fiberInclusion.map a.fiber).app l) =
        χ t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map a.base)).obj l)) →
      (∀ l : points t,
        reverse_β ≫ χ t l ≫ (trivialActionForgetLabels G Z).map
          ((Functor.Fiber.fiberInclusion.map b.fiber).app l) =
        χ t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map b.base)).obj l)) →
      a = b := by
    rintro ⟨ab, af⟩ ⟨bb, bf⟩ rfl rfl hca hcb
    congr 1
    apply Functor.Fiber.hom_ext
    apply NatTrans.ext
    funext l
    refine trivialActionForgetLabels_hom_ext G Z ?_ ?_
    · exact (PointedTorsorFamily.hom_app_base A' af l (hbase_obj l)).trans
        (PointedTorsorFamily.hom_app_base A' bf l (hbase_obj l)).symm
    · have hw_a_base : ((trivialActionForgetLabels G Z).map
          ((Functor.Fiber.fiberInclusion.map af).app l)).base = eqToHom (h_fbase l) := by
        change (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).map
          ((Functor.Fiber.fiberInclusion.map af).app l).base = eqToHom (h_fbase l)
        rw [PointedTorsorFamily.hom_app_base A' af l (hbase_obj l), eqToHom_map]
      have hw_b_base : ((trivialActionForgetLabels G Z).map
          ((Functor.Fiber.fiberInclusion.map bf).app l)).base = eqToHom (h_fbase l) := by
        change (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).map
          ((Functor.Fiber.fiberInclusion.map bf).app l).base = eqToHom (h_fbase l)
        rw [PointedTorsorFamily.hom_app_base A' bf l (hbase_obj l), eqToHom_map]
      have hw_a_comp : (reverse_β ≫ χ t l) ≫
          (trivialActionForgetLabels G Z).map
            ((Functor.Fiber.fiberInclusion.map af).app l) = χ t' (labMap.obj l) := by
        rw [Category.assoc]
        exact hca l
      have hw_b_comp : (reverse_β ≫ χ t l) ≫
          (trivialActionForgetLabels G Z).map
            ((Functor.Fiber.fiberInclusion.map bf).app l) = χ t' (labMap.obj l) := by
        rw [Category.assoc]
        exact hcb l
      exact ((fillSpec l).choose_spec.2 _ ⟨hw_a_base, hw_a_comp⟩).trans
        ((fillSpec l).choose_spec.2 _ ⟨hw_b_base, hw_b_comp⟩).symm
  have hrev₁ : (⟨(K'.map m₁).base.op, inv (K'.map m₁).fiber⟩ : z t' ⟶ z t) = reverse_β :=
    congrArg (fun k : K'.obj t ⟶ K'.obj t' => (⟨k.base.op, inv k.fiber⟩ : z t' ⟶ z t)) hK₁
  have hrev_m : (⟨(K'.map m).base.op, inv (K'.map m).fiber⟩ : z t' ⟶ z t) = reverse_β :=
    congrArg (fun k : K'.obj t ⟶ K'.obj t' => (⟨k.base.op, inv k.fiber⟩ : z t' ⟶ z t)) hK_m
  have hpost_eq : post.map m₁ = post.map m := hcomp_eq (post.map m₁) (post.map m) hp₁ hp_m
    (fun l => by rw [← hrev₁]; exact hmor m₁ l)
    (fun l => by rw [← hrev_m]; exact hmor m l)
  exact post.map_injective hpost_eq


set_option backward.isDefEq.respectTransparency false in
private theorem torsorEvaluationComponents {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S)
    [hZ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.val.obj ⟨U⟩)]
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc)
    (P : Sigma fun F0 : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} =>
      {e : F0.CoGrothendieck ≌
          StackActionQuotientTotal G
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G))) //
        e.functor ⋙ stackActionQuotientProjection G
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G))) =
          Pseudofunctor.CoGrothendieck.forget F0})
    (hP : P = stackActionQuotientSlicePresentation G F
      ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
        (yonedaGrp.map (𝟙 G))))
    (post : P.1.CoGrothendieck ⥤
      StackActionQuotientTotal G
        ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
          (yonedaGrp.map (𝟙 G))))
    (hpost : post = P.2.val.functor ⋙ stackActionQuotientTotalMap G
      (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 G))
        (A := trivialCoherentAction (yonedaGrp.obj G) F.val)
        (A' := trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _)))
    (hpostBase : ∀ t : P.1.CoGrothendieck, (post.obj t).base.base = t.base)
    (d : P.1 ⟶ F.val) (hd : HEq d desc) :
    ∃ χ : ∀ (t : P.1.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)),
      (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩ : F.val.Grothendieck) ⟶
        (trivialActionForgetLabels G F.val).obj ((post.obj t).fiber.val.obj l),
      (∀ (t : P.1.CoGrothendieck)
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)),
        HEq (χ t l).base
          ((show l.base.base.unop ⟶ ((torsorTotalSpace G).obj (post.obj t).base).X from
              l.fiber.down.as) ≫
            (post.obj t).base.fiber.π ≫ eqToHom (hpostBase t)).op) ∧
      (∀ (t : P.1.CoGrothendieck)
        {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)} (a : l ⟶ l'),
        χ t l ≫ (trivialActionForgetLabels G F.val).map ((post.obj t).fiber.val.map a) = χ t l') ∧
      ∀ {t t' : P.1.CoGrothendieck} (m : t ⟶ t')
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)),
        (⟨((Pseudofunctor.CoGrothendieck.map d).map m).base.op,
          inv ((Pseudofunctor.CoGrothendieck.map d).map m).fiber⟩ :
          (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t').base,
            ((Pseudofunctor.CoGrothendieck.map d).obj t').fiber⟩ : F.val.Grothendieck) ⟶
            ⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
              ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩) ≫ χ t l ≫
          (trivialActionForgetLabels G F.val).map
            ((Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l) =
          χ t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map (post.map m).base)).obj l) := by
  subst P
  subst post
  have hd' : d = desc := eq_of_heq hd
  subst d
  have hpb : ∀ t : (stackActionQuotientSlicePresentation G F
      ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
        (yonedaGrp.map (𝟙 G)))).1.CoGrothendieck,
      hpostBase t = Functor.congr_obj (stackActionQuotientSlicePresentation G F
        ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
          (yonedaGrp.map (𝟙 G)))).2.property t :=
    fun _ => Subsingleton.elim _ _
  simpa only [IsTorsorQuotientCoconeEvaluation, hpb] using hdesc

set_option backward.isDefEq.respectTransparency false in
/-- Full faithfulness of the slice total square for the trivial action quotient. -/
theorem trivialActionQuotient_sliceTotalFull {S : Scheme.{u}} (G : Grp (Over S))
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
    ∀ {t t' : P.1.CoGrothendieck}
      (β : K'.obj t ⟶ K'.obj t') (gmap : p'.obj t ⟶ p'.obj t'),
      (Pseudofunctor.CoGrothendieck.forget F.val).map β ≫ eqToHom (Functor.congr_obj sq t') =
        eqToHom (Functor.congr_obj sq t) ≫ (Pseudofunctor.CoGrothendieck.forget Q).map gmap →
      ∃! m : t ⟶ t', K'.map m = β ∧ p'.map m = gmap := by
  intro A' P Q K' p' sq t t' β gmap hcompat
  let A := trivialCoherentAction (yonedaGrp.obj G) F.val
  let post := P.2.val.functor ⋙ stackActionQuotientTotalMap G
    (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 G))
      (A := A) (A' := A) (𝟙 A.action))
  have : post.IsEquivalence := trivialActionPost_isEquivalence G F
  have : F.val.IsPrestack (Scheme.fppfTopology.over S) := F.property.2.toIsPrestack
  have hpost : ∀ x : P.1.CoGrothendieck, (post.obj x).base.base = x.base :=
    fun x => Functor.congr_obj P.2.property x
  obtain ⟨χ, hχheq, hlabel, hmor⟩ :=
    torsorEvaluationComponents (G := G) (F := F) (hZ := F.property.1) (hdesc := hdesc)
      (P := P) (hP := rfl) (post := post) (hpost := rfl)
      (hpostBase := hpost)
      (d := desc) (hd := HEq.rfl)
  have hpost_hom : ∀ {x x' : P.1.CoGrothendieck} (m : x ⟶ x'),
      (post.map m).base.base = eqToHom (hpost x) ≫ m.base ≫ eqToHom (hpost x').symm := fun m => by
    have h := Functor.congr_hom P.2.property m
    exact h
  have hcompat' : β.base ≫ eqToHom (hpost t').symm = eqToHom (hpost t).symm ≫ gmap.base := hcompat
  obtain ⟨m, hmK, hmpost⟩ := sliceTotalFull_of_evaluation (S := S) (G := G)
    (P := P.1) (Z := F.val) (hZ := F.property.1) (post := post)
    (hpost := hpost) (hpost_hom := hpost_hom) (d := desc)
    (χ := χ) (hχheq := hχheq) (hlabel := hlabel) (hmor := hmor)
    (β := β) (gmap := gmap) (hcompat := hcompat')
  have hmp : p'.map m = gmap := hmpost
  refine ⟨m, ⟨hmK, hmp⟩, ?_⟩
  rintro m₁ ⟨hm₁K, hm₁p⟩
  have hm₁post : (post.map m₁).base = gmap := hm₁p
  exact sliceTotalFull_unique (S := S) (G := G) (P := P.1) (Z := F.val)
    (hZ := F.property.1) (post := post) (hpost := hpost) (hpost_hom := hpost_hom)
    (d := desc) (χ := χ) (hχheq := hχheq) (hlabel := hlabel) (hmor := hmor)
    (β := β) (gmap := gmap) (hcompat := hcompat')
    (m₁ := m₁) (hK₁ := hm₁K) (hp₁ := hm₁post)
    (m := m) (hK_m := hmK) (hp_m := hmpost)

end HodgeAtoms.Stack
