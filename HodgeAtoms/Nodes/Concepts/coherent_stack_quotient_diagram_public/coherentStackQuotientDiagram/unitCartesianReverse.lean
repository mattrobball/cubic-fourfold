module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

/-! # Reversing CoGrothendieck morphisms into Grothendieck morphisms

For a groupoid-valued pseudofunctor `F` on `Cᵒᵖ`, reversing fibre arrows identifies morphisms in
`F.CoGrothendieck` contravariantly with morphisms in `F.Grothendieck`, and lifts a natural family
of reversed arrows into an equivalence `E : F.CoGrothendieck ≌ T` over `C` to a vertical natural
isomorphism `J ⋙ E.functor ≅ L`. -/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

/-- Reversing the fibre arrow of a morphism in the CoGrothendieck construction of a groupoid-valued
pseudofunctor gives a morphism in the Grothendieck construction. -/
noncomputable def coGrothRev {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {a b : F.CoGrothendieck} (m : a ⟶ b) :
    (⟨op b.base, b.fiber⟩ : F.Grothendieck) ⟶ ⟨op a.base, a.fiber⟩ :=
  ⟨m.base.op, groupoidInv (hF (op a.base)) m.fiber⟩

/-- Constructing a CoGrothendieck morphism from a Grothendieck morphism by reversing the fibre. -/
noncomputable def coGrothOfRev {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {a b : F.CoGrothendieck}
    (w : (⟨op b.base, b.fiber⟩ : F.Grothendieck) ⟶ ⟨op a.base, a.fiber⟩) : a ⟶ b :=
  ⟨w.base.unop, groupoidInv (hF (op a.base)) w.fiber⟩

theorem coGrothRev_eq {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {a b : F.CoGrothendieck} (m : a ⟶ b) [IsIso m.fiber] :
    coGrothRev hF m = ⟨m.base.op, inv m.fiber⟩ := by
  rfl

theorem coGrothRev_ofRev {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {a b : F.CoGrothendieck}
    (w : (⟨op b.base, b.fiber⟩ : F.Grothendieck) ⟶ ⟨op a.base, a.fiber⟩) :
    coGrothRev hF (coGrothOfRev hF w) = w := by
  refine grothHom_ext rfl (heq_of_eq ?_)
  change @inv _ _ _ _ (@inv _ _ _ _ w.fiber ((hF (op a.base)).all_isIso w.fiber))
    ((hF (op a.base)).all_isIso _) = w.fiber
  have : IsIso w.fiber := (hF (op a.base)).all_isIso w.fiber
  exact IsIso.inv_inv

theorem coGrothRev_comp {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {a b c : F.CoGrothendieck} (m : a ⟶ b) (n : b ⟶ c) :
    coGrothRev hF (m ≫ n) = coGrothRev hF n ≫ coGrothRev hF m := by
  refine grothHom_ext rfl (heq_of_eq ?_)
  change groupoidInv (hF (op a.base))
      (m.fiber ≫ (F.map m.base.op.toLoc).toFunctor.map n.fiber ≫
        (F.mapComp n.base.op.toLoc m.base.op.toLoc).inv.toNatTrans.app c.fiber) =
    (F.mapComp n.base.op.toLoc m.base.op.toLoc).hom.toNatTrans.app c.fiber ≫
      (F.map m.base.op.toLoc).toFunctor.map (groupoidInv (hF (op b.base)) n.fiber) ≫
      groupoidInv (hF (op a.base)) m.fiber
  have hmc : groupoidInv (hF (op a.base))
      ((F.mapComp n.base.op.toLoc m.base.op.toLoc).inv.toNatTrans.app c.fiber) =
      (F.mapComp n.base.op.toLoc m.base.op.toLoc).hom.toNatTrans.app c.fiber :=
    groupoidInv_catHom _ (F.mapComp n.base.op.toLoc m.base.op.toLoc).symm c.fiber
  rw [groupoidInv_comp, groupoidInv_comp, hmc,
    ← groupoidInv_map (hF (op b.base)) (hF (op a.base)), Category.assoc]

theorem coGrothRev_injective {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {a b : F.CoGrothendieck} {m m' : a ⟶ b}
    (h : coGrothRev hF m = coGrothRev hF m') : m = m' := by
  have hb : m.base = m'.base := congrArg (fun w => w.base.unop) h
  rcases m with ⟨mb, mf⟩
  rcases m' with ⟨mb', mf'⟩
  dsimp only at hb
  subst hb
  congr 1
  have hf : groupoidInv (hF (op a.base)) mf = groupoidInv (hF (op a.base)) mf' :=
    eq_of_heq (Pseudofunctor.Grothendieck.Hom.mk.inj h).2
  have hinv_inv : ∀ {X Y : F.obj ⟨op a.base⟩} (g : X ⟶ Y),
      groupoidInv (hF (op a.base)) (groupoidInv (hF (op a.base)) g) = g := fun g =>
    @IsIso.inv_inv _ _ _ _ g ((hF (op a.base)).all_isIso g)
  have hinv := congrArg (groupoidInv (hF (op a.base))) hf
  rw [hinv_inv, hinv_inv] at hinv
  exact hinv

theorem coGrothRev_map_id {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {a b : F.CoGrothendieck} (m : a ⟶ b) :
    (⟨((Pseudofunctor.CoGrothendieck.map (𝟙 F)).map m).base.op,
        @inv _ _ _ _ ((Pseudofunctor.CoGrothendieck.map (𝟙 F)).map m).fiber
          ((hF (op a.base)).all_isIso _)⟩ :
      (⟨op b.base, b.fiber⟩ : F.Grothendieck) ⟶ ⟨op a.base, a.fiber⟩) =
    coGrothRev hF m := by
  have hmid := Pseudofunctor.CoGrothendieck.map_id_map m
  refine grothHom_ext (congrArg Quiver.Hom.op (congrArg Pseudofunctor.CoGrothendieck.Hom.base hmid)) ?_
  have hfib : HEq ((Pseudofunctor.CoGrothendieck.map (𝟙 F)).map m).fiber m.fiber := by
    rw [hmid]
  have aux : ∀ {b1 b2 : op b.base ⟶ op a.base} (eb : b1 = b2)
      {u1 : a.fiber ⟶ (F.map b1.toLoc).toFunctor.obj b.fiber}
      {u2 : a.fiber ⟶ (F.map b2.toLoc).toFunctor.obj b.fiber}
      [IsIso u1] [IsIso u2], HEq u1 u2 → HEq (inv u1) (inv u2) := by
    intro b1 b2 eb u1 u2 _ _ hu
    subst eb
    cases eq_of_heq hu
    exact HEq.rfl
  exact aux (congrArg Quiver.Hom.op (congrArg Pseudofunctor.CoGrothendieck.Hom.base hmid)) hfib

theorem groth_base_eqToHom {C : Type*} [Category* C]
    {F : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    {a b : F.Grothendieck} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base h) := by
  subst h; rfl

theorem groth_comp_base_eqToHom {C : Type*} [Category* C]
    {F : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    {a b c : F.Grothendieck} (f : a ⟶ b) (g : b ⟶ c)
    (e : b.base = c.base) (hg : g.base = eqToHom e) :
    (f ≫ g).base = f.base ≫ eqToHom e := by
  change f.base ≫ g.base = _
  rw [hg]

theorem groth_vertical_inv {C : Type*} [Category* C]
    {F : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    {a b : F.Grothendieck} (f : a ⟶ b) [IsIso f]
    (e : a.base = b.base) (hf : f.base = eqToHom e) :
    (inv f).base = eqToHom e.symm := by
  have h : f.base ≫ (inv f).base = 𝟙 a.base :=
    (Pseudofunctor.Grothendieck.categoryStruct_comp_base f (inv f)).symm.trans
      (congrArg Pseudofunctor.Grothendieck.Hom.base (IsIso.hom_inv_id f))
  rw [hf] at h
  exact (cancel_epi (eqToHom e)).1 (h.trans (by simp))

theorem comm_chase_six {C : Type*} [Category* C]
    {a b c d e f g h : C}
    (vε' : a ⟶ b) [IsIso vε']
    (mk' : a ⟶ c) (Tf : c ⟶ d) (mkInv : d ⟶ e) (vε : e ⟶ f) (vm : f ⟶ g)
    (evL : e ⟶ h) (evε' : h ⟶ g) (mapA : a ⟶ h) (mapA' : b ⟶ g)
    (hcomp : vε ≫ vm = evL ≫ evε')
    (hrel : mk' ≫ Tf ≫ mkInv ≫ evL = mapA)
    (hqnat : mapA ≫ evε' = vε' ≫ mapA') :
    inv vε' ≫ mk' ≫ Tf ≫ mkInv ≫ vε ≫ vm = mapA' := by
  rw [hcomp, reassoc_of% hrel, hqnat, IsIso.inv_hom_id_assoc]

theorem eq_mp_congrArg2_eq_cast {α : Type*} {H : α → α → Type*}
    {a₁ a₂ b₁ b₂ : α} (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) (x : H a₁ b₁) :
    Eq.mp (congrArg₂ H h₁ h₂) x = h₁ ▸ h₂ ▸ x := by
  subst h₁ h₂; rfl

/-- Given an equivalence `E : F.CoGrothendieck ≌ T` over `C` via `q : T ⥤ C` and functors
`J : X ⥤ F.CoGrothendieck` and `L : X ⥤ T`, a natural family of Grothendieck arrows
`ψ z : ⟨op (E.inverse.obj (L.obj z)).base, ...⟩ ⟶ ⟨op (J.obj z).base, ...⟩` whose base is
`q.map (E.counitIso.inv.app (L.obj z))` (up to `hE`) yields a vertical natural isomorphism
`J ⋙ E.functor ≅ L` over `q`. -/
theorem exists_functorIso_of_rev_family {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {X : Type*} [Category* X] {T : Type*} [Category* T]
    (E : F.CoGrothendieck ≌ T) (q : T ⥤ C)
    (hE : E.functor ⋙ q = Pseudofunctor.CoGrothendieck.forget F)
    (J : X ⥤ F.CoGrothendieck) (L : X ⥤ T)
    (hJ : ∀ z : X, (J.obj z).base = q.obj (L.obj z))
    (ψ : ∀ z : X,
      (⟨op (E.inverse.obj (L.obj z)).base, (E.inverse.obj (L.obj z)).fiber⟩ : F.Grothendieck) ⟶
      ⟨op (J.obj z).base, (J.obj z).fiber⟩)
    (hψ_base : ∀ z : X,
      (ψ z).base = (eqToHom (hJ z) ≫ q.map (E.counitIso.inv.app (L.obj z)) ≫
        eqToHom (Functor.congr_obj hE (E.inverse.obj (L.obj z)))).op)
    (hψ_nat : ∀ {x x' : X} (f : x ⟶ x'),
      ψ x' ≫ coGrothRev hF (J.map f) =
        coGrothRev hF (E.inverse.map (L.map f)) ≫ ψ x) :
    ∃ θ : J ⋙ E.functor ≅ L, ∀ z : X, ∃ h, q.map (θ.hom.app z) = eqToHom h := by
  let φ : ∀ z : X, J.obj z ⟶ E.inverse.obj (L.obj z) := fun z => coGrothOfRev hF (ψ z)
  have hφ_base : ∀ z : X,
      (Pseudofunctor.CoGrothendieck.forget F).map (φ z) =
        eqToHom (hJ z) ≫ q.map (E.counitIso.inv.app (L.obj z)) ≫
          eqToHom (Functor.congr_obj hE (E.inverse.obj (L.obj z))) := fun z => by
    change (ψ z).base.unop = _
    rw [hψ_base z]
    rfl
  have hφ_iso : ∀ z : X, IsIso (φ z) := fun z => by
    have : ∀ c, IsGroupoid (F.obj c) := fun c => hF c.as
    have : IsIso ((Pseudofunctor.CoGrothendieck.forget F).map (φ z)) := by
      rw [hφ_base z]
      infer_instance
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget F)
      ((Pseudofunctor.CoGrothendieck.forget F).map (φ z)) (φ z)
  have hφ_nat : ∀ {x x' : X} (f : x ⟶ x'),
      J.map f ≫ φ x' = φ x ≫ E.inverse.map (L.map f) := fun f => by
    apply coGrothRev_injective hF
    rw [coGrothRev_comp, coGrothRev_comp, coGrothRev_ofRev, coGrothRev_ofRev]
    exact hψ_nat f
  let φIso : J ≅ L ⋙ E.inverse :=
    NatIso.ofComponents (fun z => @asIso _ _ _ _ (φ z) (hφ_iso z)) (fun f => hφ_nat f)
  let θ : J ⋙ E.functor ≅ L :=
    Functor.isoWhiskerRight φIso E.functor ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft L E.counitIso ≪≫ L.rightUnitor
  refine ⟨θ, fun z => ?_⟩
  have hθz : θ.hom.app z = E.functor.map (φ z) ≫ E.counitIso.hom.app (L.obj z) := by
    simp [θ, φIso]
  have hp1 := Functor.congr_hom hE (φ z)
  rw [Functor.comp_map, hφ_base z] at hp1
  have hε_cancel : q.map (E.counitIso.inv.app (L.obj z)) ≫
      q.map (E.counitIso.hom.app (L.obj z)) = 𝟙 _ := by
    rw [← q.map_comp, E.counitIso.inv_hom_id_app, q.map_id]
  refine ⟨(Functor.congr_obj hE (J.obj z)).trans (hJ z), ?_⟩
  rw [hθz, q.map_comp, hp1]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hε_cancel]
  exact Category.comp_id _

end HodgeAtoms.Stack
