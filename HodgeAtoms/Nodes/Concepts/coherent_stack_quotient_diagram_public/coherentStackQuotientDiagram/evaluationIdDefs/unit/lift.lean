module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.unit.helpers
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Opaque wrapper around `E.counitIso.app d` so the kernel never unfolds `E.counitIso` on
concrete `StackActionQuotientTotal`. -/
private noncomputable def counitIsoApp {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (E : C₁ ≌ C₂) (d : C₂) : E.functor.obj (E.inverse.obj d) ≅ d :=
  E.counitIso.app d

/-- Counit-inverse naturality written directly in terms of `counitIsoApp`. -/
private theorem counitIsoApp_inv_naturality {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (E : C₁ ≌ C₂) {y y' : C₂} (f : y ⟶ y') :
    f ≫ (counitIsoApp E y').inv =
      (counitIsoApp E y).inv ≫ E.functor.map (E.inverse.map f) :=
  E.counitIso.inv.naturality f

/-- Abstract assembly: a natural family of reversed Grothendieck morphisms with compatible bases
induces a vertical natural isomorphism `J ⋙ E.functor ≅ Φ`, completely decoupled from
`StackActionQuotientTotal`. -/
private theorem exists_iso_of_rev_family
    {B C D : Type*} [Category* B] [Category* C] [Category* D]
    {Pstack : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hP : ∀ U : Bᵒᵖ, IsGroupoid (Pstack.obj ⟨U⟩))
    (E : Pstack.CoGrothendieck ≌ D)
    (proj : D ⥤ B)
    (hE : E.functor ⋙ proj = Pseudofunctor.CoGrothendieck.forget Pstack)
    (J : C ⥤ Pstack.CoGrothendieck) (Φ : C ⥤ D)
    (hproj : ∀ x : C, (J.obj x).base = proj.obj (Φ.obj x))
    (ψ : ∀ x : C,
      (⟨op (E.inverse.obj (Φ.obj x)).base, (E.inverse.obj (Φ.obj x)).fiber⟩ : Pstack.Grothendieck) ⟶
        ⟨op (J.obj x).base, (J.obj x).fiber⟩)
    (hψ_base : ∀ x : C,
      (ψ x).base.unop = eqToHom (hproj x) ≫ proj.map (counitIsoApp E (Φ.obj x)).inv ≫
        eqToHom (Functor.congr_obj hE (E.inverse.obj (Φ.obj x))))
    (hψ_nat : ∀ {x x' : C} (f : x ⟶ x'),
      coGrothRevHom hP (E.inverse.map (Φ.map f)) ≫ ψ x = ψ x' ≫ coGrothRevHom hP (J.map f)) :
    ∃ e : J ⋙ E.functor ≅ Φ,
      ∀ x : C, ∃ h, proj.map (e.hom.app x) = eqToHom h := by
  let u_hom (x : C) : J.obj x ⟶ E.inverse.obj (Φ.obj x) := coGrothUnrevHom hP (ψ x)
  have hu_base : ∀ x : C,
      (u_hom x).base = eqToHom (hproj x) ≫ proj.map (counitIsoApp E (Φ.obj x)).inv ≫
        eqToHom (Functor.congr_obj hE (E.inverse.obj (Φ.obj x))) := fun x =>
    (coGrothUnrevHom_base hP (ψ x)).trans (hψ_base x)
  have hu_iso : ∀ x : C, IsIso (u_hom x) := fun x => by
    have hε : IsIso (proj.map (counitIsoApp E (Φ.obj x)).inv) := by
      have : IsIso (counitIsoApp E (Φ.obj x)).inv := Iso.isIso_inv _
      exact Functor.map_isIso _ _
    have h1 : IsIso (eqToHom (hproj x)) := inferInstance
    have h2 : IsIso (eqToHom (Functor.congr_obj hE (E.inverse.obj (Φ.obj x)))) := inferInstance
    have hb : IsIso (u_hom x).base := by
      rw [hu_base x]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ hε h2)
    exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
      (u_hom x) hb ((hP (op (J.obj x).base)).all_isIso (u_hom x).fiber)
  have hu_nat : ∀ {x x' : C} (f : x ⟶ x'),
      J.map f ≫ u_hom x' = u_hom x ≫ E.inverse.map (Φ.map f) := fun {x x'} f => by
    apply coGrothRevHom_injective hP
    rw [coGrothRevHom_comp, coGrothRevHom_comp, coGrothRevHom_unrev, coGrothRevHom_unrev]
    exact (hψ_nat f).symm
  let u : J ≅ Φ ⋙ E.inverse :=
    NatIso.ofComponents (fun x => letI := hu_iso x; asIso (u_hom x)) (fun f => hu_nat f)
  let e : J ⋙ E.functor ≅ Φ :=
    Functor.isoWhiskerRight u E.functor ≪≫ Functor.associator Φ E.inverse E.functor ≪≫
      Functor.isoWhiskerLeft Φ E.counitIso
  refine ⟨e, fun x => ?_⟩
  have he_app : e.hom.app x = E.functor.map (u_hom x) ≫ E.counitIso.hom.app (Φ.obj x) := by
    dsimp only [e, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
      Functor.whiskerLeft_app]
    rw [Category.id_comp]
    rfl
  rw [he_app]
  exact unit_proj_eq E proj (Pseudofunctor.CoGrothendieck.forget Pstack) hE
    rfl (hproj x) (u_hom x) (by
      change (u_hom x).base = _
      rw [hu_base x, eqToHom_refl, Category.id_comp]
      rfl)

/-- Transport a vertical natural isomorphism along an equality of the target functor. -/
private theorem transport_iso_right {C D B : Type*} [Category* C] [Category* D] [Category* B]
    (proj : D ⥤ B) {J Φ₁ Φ₂ : C ⥤ D} (hΦ : Φ₁ = Φ₂)
    (h : ∃ e : J ≅ Φ₁, ∀ z : C, ∃ he, proj.map (e.hom.app z) = eqToHom he) :
    ∃ e : J ≅ Φ₂, ∀ z : C, ∃ he, proj.map (e.hom.app z) = eqToHom he := by
  subst hΦ
  exact h

/-- Pointwise reversed Grothendieck naturality over free `StackActionQuotientTotal` objects `y₀, y₁`. -/
private theorem unit_rev_nat_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hP : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Pstack.obj ⟨U⟩))
    (Pfun : Pstack.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (Fq : A.action.Grothendieck ⥤ Pstack.Grothendieck)
    (jA : F ⟶ Pstack)
    {x x' : F.CoGrothendieck} (f : x ⟶ x')
    {t₀ t₁ : Pstack.CoGrothendieck} (m : t₀ ⟶ t₁)
    (y₀ y₁ : StackActionQuotientTotal G A)
    (l₀x : SchemeActionLabels G ((torsorTotalSpace G).obj y₀.base))
    (l₀x' : SchemeActionLabels G ((torsorTotalSpace G).obj y₁.base))
    (w_mor : y₀ ⟶ y₁)
    (ε₀ : Pfun.obj t₀ ≅ y₀)
    (ε₁ : Pfun.obj t₁ ≅ y₁)
    [IsIso (totalFiberApp G ε₀.inv l₀x)]
    [IsIso (totalFiberApp G ε₁.inv l₀x')]
    (hNatCounit : w_mor ≫ ε₁.inv = ε₀.inv ≫ Pfun.map m)
    (eSec₀ : Fq.obj ((actionSectionFunctor A hF).obj (op x)) ≅
      ⟨op ((Pseudofunctor.CoGrothendieck.map jA).obj x).base,
        ((Pseudofunctor.CoGrothendieck.map jA).obj x).fiber⟩)
    (eSec₁ : Fq.obj ((actionSectionFunctor A hF).obj (op x')) ≅
      ⟨op ((Pseudofunctor.CoGrothendieck.map jA).obj x').base,
        ((Pseudofunctor.CoGrothendieck.map jA).obj x').fiber⟩)
    (heSec_nat : Fq.map ((actionSectionFunctor A hF).map f.op) ≫ eSec₀.hom =
      eSec₁.hom ≫ coGrothRevHom hP ((Pseudofunctor.CoGrothendieck.map jA).map f))
    (mk₀ : y₀.fiber.val.obj l₀x ≅ (actionSectionFunctor A hF).obj (op x))
    (mk₁ : y₁.fiber.val.obj l₀x' ≅ (actionSectionFunctor A hF).obj (op x'))
    (uArrow : l₀x' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map w_mor.base)).obj l₀x)
    (hMark : mk₁.hom ≫ (actionSectionFunctor A hF).map f.op ≫ mk₀.inv ≫
      totalFiberApp G w_mor l₀x = y₁.fiber.val.map uArrow)
    (χ₀ : (⟨op t₀.base, t₀.fiber⟩ : Pstack.Grothendieck) ⟶
      Fq.obj ((Pfun.obj t₀).fiber.val.obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₀.inv.base)).obj l₀x)))
    (χ₁ : ∀ l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t₁).base),
      (⟨op t₁.base, t₁.fiber⟩ : Pstack.Grothendieck) ⟶
        Fq.obj ((Pfun.obj t₁).fiber.val.obj l))
    (hχ_label : ∀ {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t₁).base)}
      (a : l ⟶ l'), χ₁ l ≫ Fq.map ((Pfun.obj t₁).fiber.val.map a) = χ₁ l')
    (hχ_morph : coGrothRevHom hP m ≫ χ₀ ≫
      Fq.map (totalFiberApp G (Pfun.map m)
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₀.inv.base)).obj l₀x)) =
      χ₁ ((schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₀.inv.base)).obj l₀x))) :
    coGrothRevHom hP m ≫
      (χ₀ ≫ Fq.map (inv (totalFiberApp G ε₀.inv l₀x)) ≫ Fq.map mk₀.hom ≫ eSec₀.hom) =
    (χ₁ ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₁.inv.base)).obj l₀x') ≫
      Fq.map (inv (totalFiberApp G ε₁.inv l₀x')) ≫ Fq.map mk₁.hom ≫ eSec₁.hom) ≫
      coGrothRevHom hP ((Pseudofunctor.CoGrothendieck.map jA).map f) := by
  have : IsIso (totalFiberApp G (Pfun.map m)
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₀.inv.base)).obj l₀x)) := by
    have : ∀ z, IsGroupoid (A.action.obj z) := fun z => HodgeAtoms.action_fiber_isGroupoid A hF z.as
    obtain ⟨h, hh⟩ := totalFiberApp_base_eq G (Pfun.map m)
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₀.inv.base)).obj l₀x)
    exact groth_isIso_of_vertical A.action _ h hh
  have hsq_both := totalFiberApp_square G hNatCounit l₀x
  have hχ_heq : ∀ {l1 l2 : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t₁).base)},
      l1 = l2 → HEq (χ₁ l1) (χ₁ l2) := by
    rintro l1 _ rfl; exact HEq.rfl
  exact unit_nat_step Fq
    (coGrothRevHom hP m)
    (coGrothRevHom hP ((Pseudofunctor.CoGrothendieck.map jA).map f))
    eSec₀.hom eSec₁.hom
    χ₀
    (χ₁ ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₁.inv.base)).obj l₀x'))
    (χ₁ ((schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₀.inv.base)).obj l₀x)))
    (χ₁ ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₁.inv.base)).obj
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map w_mor.base)).obj l₀x)))
    (congrArg (Pfun.obj t₁).fiber.val.obj hsq_both.1)
    (hχ_heq hsq_both.1)
    (totalFiberApp G ε₀.inv l₀x)
    (totalFiberApp G ε₁.inv l₀x')
    (totalFiberApp G (Pfun.map m)
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₀.inv.base)).obj l₀x))
    (totalFiberApp G w_mor l₀x)
    (totalFiberApp G ε₁.inv
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map w_mor.base)).obj l₀x))
    (y₁.fiber.val.map uArrow)
    ((Pfun.obj t₁).fiber.val.map
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₁.inv.base)).map uArrow))
    mk₀ mk₁
    ((actionSectionFunctor A hF).map f.op)
    heSec_nat
    (hχ_label ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε₁.inv.base)).map uArrow))
    hχ_morph
    hsq_both.2
    (totalFiberApp_naturality G ε₁.inv uArrow)
    hMark

/-- Base computation for the pointwise reversed Grothendieck arrow over a free `y`. -/
private theorem unit_rev_base_free {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Pstack.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (hE : E.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget Pstack)
    (Fq : A.action.Grothendieck ⥤ Pstack.Grothendieck)
    (hFq_vert : ∀ {a b : A.action.Grothendieck} (g : a ⟶ b),
      (∃ h, g.base = eqToHom h) → ∃ h, (Fq.map g).base = eqToHom h)
    (jA : F ⟶ Pstack)
    (x : F.CoGrothendieck)
    (y : StackActionQuotientTotal G A)
    (hproj : ((Pseudofunctor.CoGrothendieck.map jA).obj x).base =
      (stackActionQuotientProjection G A).obj y)
    (l₀ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base))
    (t : Pstack.CoGrothendieck)
    (ε : E.functor.obj t ≅ y)
    [IsIso (totalFiberApp G ε.inv l₀)]
    (hl₀_π : HEq
      ((((schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj l₀).fiber.down.as) ≫
        (E.functor.obj t).base.fiber.π ≫ eqToHom (Functor.congr_obj hE t)).op
      (ε.inv.base.base ≫ eqToHom (Functor.congr_obj hE t)).op)
    (eSec : Fq.obj ((actionSectionFunctor A hF).obj (op x)) ≅
      ⟨op ((Pseudofunctor.CoGrothendieck.map jA).obj x).base,
        ((Pseudofunctor.CoGrothendieck.map jA).obj x).fiber⟩)
    (heSec : ∃ h, eSec.hom.base = eqToHom h)
    (mk : y.fiber.val.obj l₀ ≅ (actionSectionFunctor A hF).obj (op x))
    (hmk_base : ∃ h, mk.hom.base = eqToHom h)
    (χx : (⟨op t.base, t.fiber⟩ : Pstack.Grothendieck) ⟶
      Fq.obj ((E.functor.obj t).fiber.val.obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj l₀)))
    (hχb : HEq χx.base
      ((((schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj l₀).fiber.down.as) ≫
        (E.functor.obj t).base.fiber.π ≫ eqToHom (Functor.congr_obj hE t)).op) :
    (χx ≫ Fq.map (inv (totalFiberApp G ε.inv l₀)) ≫ Fq.map mk.hom ≫ eSec.hom).base.unop =
      eqToHom hproj ≫ (stackActionQuotientProjection G A).map ε.inv ≫
        eqToHom (Functor.congr_obj hE t) := by
  have : IsIso ε.inv := Iso.isIso_inv ε
  have h1 : HEq χx.base (ε.inv.base.base ≫ eqToHom (Functor.congr_obj hE t)).op :=
    hχb.trans hl₀_π
  have heq_op : ∀ {U V W : Over S} (e : U = V) (g : V ⟶ W), HEq g.op (eqToHom e ≫ g).op := by
    rintro U _ W rfl g
    simp only [eqToHom_refl, Category.id_comp]
    exact HEq.rfl
  have h2 : HEq χx.base
      (eqToHom hproj ≫ (stackActionQuotientProjection G A).map ε.inv ≫
        eqToHom (Functor.congr_obj hE t)).op :=
    h1.trans (heq_op hproj _)
  obtain ⟨h₁, hh₁⟩ := hFq_vert _ (totalFiberApp_inv_base_eq G ε.inv l₀)
  obtain ⟨h₂, hh₂⟩ := hFq_vert _ hmk_base
  obtain ⟨h₃, hh₃⟩ := heSec
  have h3 : HEq (χx ≫ Fq.map (inv (totalFiberApp G ε.inv l₀)) ≫
      Fq.map mk.hom ≫ eSec.hom).base
      (eqToHom hproj ≫ (stackActionQuotientProjection G A).map ε.inv ≫
        eqToHom (Functor.congr_obj hE t)).op := by
    simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base]
    rw [hh₁, hh₂, hh₃, eqToHom_trans, eqToHom_trans]
    exact heq_comp_eqToHom _ h2
  exact Quiver.Hom.op_inj (eq_of_heq h3)

/-- Vertical comparison isomorphism `CoGrothendieck.map jA ⋙ E.functor ≅ Φ` for an abstract
marked functor `Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A`. -/
private theorem unit_iso_from_eval_functor {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Pstack.obj ⟨U⟩))
    (E : Pstack.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (hE : E.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget Pstack)
    (Fq : A.action.Grothendieck ⥤ Pstack.Grothendieck)
    (hFq_vert : ∀ {a b : A.action.Grothendieck} (g : a ⟶ b),
      (∃ h, g.base = eqToHom h) → ∃ h, (Fq.map g).base = eqToHom h)
    (jA : F ⟶ Pstack)
    (eSec : ∀ z : F.CoGrothendieck,
      Fq.obj ((actionSectionFunctor A hF).obj (op z)) ≅
      ⟨op ((Pseudofunctor.CoGrothendieck.map jA).obj z).base,
        ((Pseudofunctor.CoGrothendieck.map jA).obj z).fiber⟩)
    (heSec_base : ∀ z : F.CoGrothendieck, ∃ h, (eSec z).hom.base = eqToHom h)
    (heSec_nat : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z'),
      Fq.map ((actionSectionFunctor A hF).map f.op) ≫ (eSec z).hom =
      (eSec z').hom ≫ coGrothRevHom hP ((Pseudofunctor.CoGrothendieck.map jA).map f))
    (χ : ∀ (t : Pstack.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
      (⟨op t.base, t.fiber⟩ : Pstack.Grothendieck) ⟶
        Fq.obj ((E.functor.obj t).fiber.val.obj l))
    (hχ_base : ∀ (t : Pstack.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
      let y := E.functor.obj t
      let b : y.base.base = t.base := CategoryTheory.Functor.congr_obj hE t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom b).op)
    (hχ_label : ∀ (t : Pstack.CoGrothendieck)
      {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)}
      (a : l ⟶ l'),
      χ t l ≫ Fq.map ((E.functor.obj t).fiber.val.map a) = χ t l')
    (hχ_morph : ∀ {t t' : Pstack.CoGrothendieck} (m : t ⟶ t')
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (E.functor.map m).base)).obj l
      coGrothRevHom hP m ≫ χ t l ≫ Fq.map (totalFiberApp G (E.functor.map m) l) = χ t' l')
    (Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hΦ_proj : ∀ z : F.CoGrothendieck,
      ((Pseudofunctor.CoGrothendieck.map jA).obj z).base =
        (stackActionQuotientProjection G A).obj (Φ.obj z))
    (l₀ : ∀ z : F.CoGrothendieck, SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj z).base))
    (hl₀_π : ∀ (z : F.CoGrothendieck) {y' : StackActionQuotientTotal G A}
      (ε : y' ≅ Φ.obj z) {U : Over S} (b : y'.base.base = U),
      HEq ((((schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj (l₀ z)).fiber.down.as) ≫
        y'.base.fiber.π ≫ eqToHom b).op (ε.inv.base.base ≫ eqToHom b).op)
    (mk : ∀ z : F.CoGrothendieck,
      (Φ.obj z).fiber.val.obj (l₀ z) ≅ (actionSectionFunctor A hF).obj (op z))
    (hmk_base : ∀ z : F.CoGrothendieck, ∃ h, (mk z).hom.base = eqToHom h)
    (hmk_nat : ∀ {x x' : F.CoGrothendieck} (f : x ⟶ x'),
      ∃ uArrow : l₀ x' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f).base)).obj (l₀ x),
        (mk x').hom ≫ (actionSectionFunctor A hF).map f.op ≫ (mk x).inv ≫
          totalFiberApp G (Φ.map f) (l₀ x) = (Φ.obj x').fiber.val.map uArrow) :
    ∃ e : Pseudofunctor.CoGrothendieck.map jA ⋙ E.functor ≅ Φ,
      ∀ z : F.CoGrothendieck,
        ∃ h, (stackActionQuotientProjection G A).map (e.hom.app z) = eqToHom h := by
  have hv_iso : ∀ x : F.CoGrothendieck,
      IsIso (totalFiberApp G (counitIsoApp E (Φ.obj x)).inv (l₀ x)) := fun x =>
    have : IsIso (counitIsoApp E (Φ.obj x)).inv := Iso.isIso_inv _
    totalFiberApp_isIso G (counitIsoApp E (Φ.obj x)).inv (l₀ x)
  let ψ (x : F.CoGrothendieck) :
      (⟨op (E.inverse.obj (Φ.obj x)).base, (E.inverse.obj (Φ.obj x)).fiber⟩ : Pstack.Grothendieck) ⟶
        ⟨op ((Pseudofunctor.CoGrothendieck.map jA).obj x).base,
          ((Pseudofunctor.CoGrothendieck.map jA).obj x).fiber⟩ :=
    letI := hv_iso x
    χ (E.inverse.obj (Φ.obj x))
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map
        (counitIsoApp E (Φ.obj x)).inv.base)).obj (l₀ x)) ≫
      Fq.map (inv (totalFiberApp G (counitIsoApp E (Φ.obj x)).inv (l₀ x))) ≫
      Fq.map (mk x).hom ≫ (eSec x).hom
  refine exists_iso_of_rev_family hP E (stackActionQuotientProjection G A) hE
    (Pseudofunctor.CoGrothendieck.map jA) Φ hΦ_proj ψ
    (fun x => by
      have := hv_iso x
      exact unit_rev_base_free G hF E hE Fq hFq_vert jA x (Φ.obj x) (hΦ_proj x) (l₀ x)
        (E.inverse.obj (Φ.obj x)) (counitIsoApp E (Φ.obj x))
        (hl₀_π x (counitIsoApp E (Φ.obj x)) (Functor.congr_obj hE (E.inverse.obj (Φ.obj x))))
        (eSec x) (heSec_base x) (mk x) (hmk_base x)
        (χ (E.inverse.obj (Φ.obj x))
          ((schemeActionLabelsMap G ((torsorTotalSpace G).map
            (counitIsoApp E (Φ.obj x)).inv.base)).obj (l₀ x)))
        (hχ_base (E.inverse.obj (Φ.obj x))
          ((schemeActionLabelsMap G ((torsorTotalSpace G).map
            (counitIsoApp E (Φ.obj x)).inv.base)).obj (l₀ x))))
    (fun {x x'} f => by
      have := hv_iso x
      have := hv_iso x'
      obtain ⟨uArrow, hMark⟩ := hmk_nat f
      exact unit_rev_nat_eq G hF hP E.functor Fq jA f (E.inverse.map (Φ.map f))
        (Φ.obj x) (Φ.obj x') (l₀ x) (l₀ x') (Φ.map f)
        (counitIsoApp E (Φ.obj x)) (counitIsoApp E (Φ.obj x'))
        (counitIsoApp_inv_naturality E (Φ.map f))
        (eSec x) (eSec x') (heSec_nat f) (mk x) (mk x') uArrow hMark
        (χ (E.inverse.obj (Φ.obj x))
          ((schemeActionLabelsMap G ((torsorTotalSpace G).map
            (counitIsoApp E (Φ.obj x)).inv.base)).obj (l₀ x)))
        (χ (E.inverse.obj (Φ.obj x')))
        (hχ_label (E.inverse.obj (Φ.obj x')))
        (hχ_morph (E.inverse.map (Φ.map f))
          ((schemeActionLabelsMap G ((torsorTotalSpace G).map
            (counitIsoApp E (Φ.obj x)).inv.base)).obj (l₀ x))))

/-- Extract the marked functor data from a `StrictLiftData`, isolated from `E`, `Fq`, and `χ`. -/
private theorem unit_marked_lift_data {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (htotal : ∀ {y₁ y₂ : StackActionQuotientTotal G A} (u : y₁ ⟶ y₂)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj y₁.base)),
      totalFiberApp G u l = (Functor.Fiber.fiberInclusion.map u.fiber).app l)
    (N : StrictLiftData ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mkIso : ∀ z : F.CoGrothendieck,
      (((trivialTorsorPointedFamily G).evaluation A hF).ev z.base).obj (N.pt z) ≅
        (actionSectionFunctor A hF).obj (op z))
    (hmkIso : ∀ z : F.CoGrothendieck,
      (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (mkIso z).hom)
    (hN : ∀ {z z' : F.CoGrothendieck} (h : z ⟶ z'),
      ((mkIso z').hom ≫ (actionSectionFunctor A hF).map h.op ≫ (mkIso z).inv) ≫
        (((trivialTorsorPointedFamily G).evaluation A hF).ev z.base).map (N.hom h) =
        ((trivialTorsorPointedFamily G).evaluation A hF).θ h.base (N.pt z')) :
    ∃ (Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A)
      (_ : Φ = N.functor)
      (_ : ∀ z : F.CoGrothendieck, z.base = (stackActionQuotientProjection G A).obj (Φ.obj z))
      (l₀ : ∀ z : F.CoGrothendieck, SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj z).base))
      (_ : ∀ (z : F.CoGrothendieck) {y' : StackActionQuotientTotal G A}
        (ε : y' ≅ Φ.obj z) {U : Over S} (b : y'.base.base = U),
        HEq ((((schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj (l₀ z)).fiber.down.as) ≫
          y'.base.fiber.π ≫ eqToHom b).op (ε.inv.base.base ≫ eqToHom b).op)
      (mk : ∀ z : F.CoGrothendieck,
        (Φ.obj z).fiber.val.obj (l₀ z) ≅ (actionSectionFunctor A hF).obj (op z))
      (_ : ∀ z : F.CoGrothendieck, ∃ h, (mk z).hom.base = eqToHom h),
      ∀ {x x' : F.CoGrothendieck} (f : x ⟶ x'),
        ∃ uArrow : l₀ x' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f).base)).obj (l₀ x),
          (mk x').hom ≫ (actionSectionFunctor A hF).map f.op ≫ (mk x).inv ≫
            totalFiberApp G (Φ.map f) (l₀ x) = (Φ.obj x').fiber.val.map uArrow :=
  ⟨N.functor, rfl,
    fun z => (Functor.congr_obj (trivialTorsorFunctor_forget G) z.base).symm.trans
      (congrArg (stackActionQuotientProjection G A).obj (N.functor_obj z).symm),
    fun z => unitLabelAt G (N.functor_obj z),
    fun z _ ε _ b => unitLabelAt_pi G (N.functor_obj z) ε.symm b,
    fun z => unitMkAt G hF (N.functor_obj z) (mkIso z),
    fun z => unitMkAt_base G hF (N.functor_obj z) (mkIso z) (hmkIso z),
    fun {x x'} f => unit_marked_eval_step_at G hF htotal N f (N.functor_obj x) (N.functor_obj x')
      (N.functor.map f) (strictLift_map_heq N f) (mkIso x) (mkIso x') (hN f)⟩

/-- Given an abstract equivalence `E : Pstack.CoGrothendieck ≌ StackActionQuotientTotal G A` over
`Over S`, an abstract vertical-preserving functor `Fq`, an evaluation family `χ`, and a marked
strict lift `N`, construct a vertical natural isomorphism `CoGrothendieck.map jA ⋙ E.functor ≅ N.functor`. -/
theorem unit_iso_from_eval {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (htotal : ∀ {y₁ y₂ : StackActionQuotientTotal G A} (u : y₁ ⟶ y₂)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj y₁.base)),
      totalFiberApp G u l = (Functor.Fiber.fiberInclusion.map u.fiber).app l)
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Pstack.obj ⟨U⟩))
    (E : Pstack.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (hE : E.functor ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget Pstack)
    (Fq : A.action.Grothendieck ⥤ Pstack.Grothendieck)
    (hFq_vert : ∀ {a b : A.action.Grothendieck} (g : a ⟶ b),
      (∃ h, g.base = eqToHom h) → ∃ h, (Fq.map g).base = eqToHom h)
    (jA : F ⟶ Pstack)
    (eSec : ∀ z : F.CoGrothendieck,
      Fq.obj ((actionSectionFunctor A hF).obj (op z)) ≅
      ⟨op ((Pseudofunctor.CoGrothendieck.map jA).obj z).base,
        ((Pseudofunctor.CoGrothendieck.map jA).obj z).fiber⟩)
    (heSec_base : ∀ z : F.CoGrothendieck, ∃ h, (eSec z).hom.base = eqToHom h)
    (heSec_nat : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z'),
      Fq.map ((actionSectionFunctor A hF).map f.op) ≫ (eSec z).hom =
      (eSec z').hom ≫ coGrothRevHom hP ((Pseudofunctor.CoGrothendieck.map jA).map f))
    (χ : ∀ (t : Pstack.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
      (⟨op t.base, t.fiber⟩ : Pstack.Grothendieck) ⟶
        Fq.obj ((E.functor.obj t).fiber.val.obj l))
    (hχ_base : ∀ (t : Pstack.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
      let y := E.functor.obj t
      let b : y.base.base = t.base := CategoryTheory.Functor.congr_obj hE t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom b).op)
    (hχ_label : ∀ (t : Pstack.CoGrothendieck)
      {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)}
      (a : l ⟶ l'),
      χ t l ≫ Fq.map ((E.functor.obj t).fiber.val.map a) = χ t l')
    (hχ_morph : ∀ {t t' : Pstack.CoGrothendieck} (m : t ⟶ t')
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (E.functor.map m).base)).obj l
      coGrothRevHom hP m ≫ χ t l ≫ Fq.map (totalFiberApp G (E.functor.map m) l) = χ t' l')
    (N : StrictLiftData ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (mkIso : ∀ z : F.CoGrothendieck,
      (((trivialTorsorPointedFamily G).evaluation A hF).ev z.base).obj (N.pt z) ≅
        (actionSectionFunctor A hF).obj (op z))
    (hmkIso : ∀ z : F.CoGrothendieck,
      (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (mkIso z).hom)
    (hN : ∀ {z z' : F.CoGrothendieck} (h : z ⟶ z'),
      ((mkIso z').hom ≫ (actionSectionFunctor A hF).map h.op ≫ (mkIso z).inv) ≫
        (((trivialTorsorPointedFamily G).evaluation A hF).ev z.base).map (N.hom h) =
        ((trivialTorsorPointedFamily G).evaluation A hF).θ h.base (N.pt z')) :
    ∃ e : Pseudofunctor.CoGrothendieck.map jA ⋙ E.functor ≅ N.functor,
      ∀ z : F.CoGrothendieck,
        ∃ h, (stackActionQuotientProjection G A).map (e.hom.app z) = eqToHom h := by
  obtain ⟨Φ, hΦ_eq, hΦ_proj, l₀, hl₀_π, mk, hmk_base, hmk_nat⟩ :=
    unit_marked_lift_data G hF htotal N mkIso hmkIso hN
  exact transport_iso_right (stackActionQuotientProjection G A) hΦ_eq
    (unit_iso_from_eval_functor G hF Pstack hP E hE Fq hFq_vert jA eSec heSec_base heSec_nat
      χ hχ_base hχ_label hχ_morph Φ hΦ_proj l₀ hl₀_π mk hmk_base hmk_nat)

end HodgeAtoms.Stack
