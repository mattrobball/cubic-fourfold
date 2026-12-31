module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianReverse
import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor.forget_labels.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianAction.api

/-! # Identifying a slice unit map with a marked lift from Grothendieck evaluation arrows

Given an opaque presentation equivalence `E : Pstack.CoGrothendieck ≌ StackActionQuotientTotal G A`,
a functor `Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A` equipped with marked labels and
evaluation isomorphisms to `actionSectionFunctor`, and Grothendieck-valued evaluation arrows `χ'`,
the identity-label restriction `jA'` lifts vertically through `E.functor` to `Φ`. -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}

private def counitIsoApp {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) (d : D) : E.functor.obj (E.inverse.obj d) ≅ d :=
  E.counitIso.app d

private theorem counitIsoApp_inv_naturality {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {a b : D} (g : a ⟶ b) :
    g ≫ (counitIsoApp E b).inv = (counitIsoApp E a).inv ≫ E.functor.map (E.inverse.map g) :=
  E.counitIso.inv.naturality g

private theorem natTrans_naturality_comp
    {C D₁ D₂ E : Type*} [Category* C] [Category* D₁] [Category* D₂] [Category* E]
    {F₁ : C ⥤ D₁} {G₁ : D₁ ⥤ E} {F₂ : C ⥤ D₂} {G₂ : D₂ ⥤ E}
    (α : F₁ ⋙ G₁ ≅ F₂ ⋙ G₂) {x y : C} (f : x ⟶ y) :
    G₁.map (F₁.map f) ≫ α.hom.app y = α.hom.app x ≫ G₂.map (F₂.map f) :=
  α.hom.naturality f

private theorem actionSectionFunctor_naturality_for
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hPstack : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Pstack.obj ⟨U⟩))
    (qA' : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack).action)
    (jA' : F ⟶ Pstack)
    (hj : jA' = A.restrict ▸ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack).restrict ▸
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft qA') :
    ∃ e : actionSectionFunctor A hF ⋙ Pseudofunctor.Grothendieck.map qA' ≅
        (Pseudofunctor.CoGrothendieck.map jA').op ⋙
          actionSectionFunctor (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack) hPstack,
      ∀ z, (Pseudofunctor.Grothendieck.forget
          (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack).action).IsHomLift
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.unop.base))) (e.hom.app z) := by
  subst hj
  exact actionSectionFunctor_naturality A _ hF hPstack qA'

private theorem unitLift_groth_base
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hPstack : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Pstack.obj ⟨U⟩))
    (E : Pstack.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (hE : E.functor ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget Pstack)
    (qA' : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack).action)
    (jA' : F ⟶ Pstack)
    (eqNat : actionSectionFunctor A hF ⋙ Pseudofunctor.Grothendieck.map qA' ≅
      (Pseudofunctor.CoGrothendieck.map jA').op ⋙
        actionSectionFunctor (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack) hPstack)
    (heqNat : ∀ z, (Pseudofunctor.Grothendieck.forget
        (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack).action).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.unop.base))) (eqNat.hom.app z))
    (hTrivObj : ∀ y : Pstack.CoGrothendieck,
      (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Pstack).obj
        ((actionSectionFunctor (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack)
          hPstack).obj (op y)) = ⟨op y.base, y.fiber⟩)
    (Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hΦ_proj : ∀ z, (stackActionQuotientProjection G A).obj (Φ.obj z) = z.base)
    (l₀ : ∀ z, SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj z).base))
    (hl₀_π : ∀ z {y : StackActionQuotientTotal G A} (ε : y ≅ Φ.obj z) {U : Over S}
      (b : y.base.base = U),
      let l := (schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj (l₀ z)
      HEq ((l.fiber.down.as ≫ y.base.fiber.π ≫ eqToHom b).op)
        ((ε.inv.base.base ≫ eqToHom b).op))
    (mk : ∀ z, (Φ.obj z).fiber.val.obj (l₀ z) ≅ (actionSectionFunctor A hF).obj (op z))
    (hmk_base : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (z : F.CoGrothendieck)
    (χz : (⟨op (E.inverse.obj (Φ.obj z)).base,
        (E.inverse.obj (Φ.obj z)).fiber⟩ : Pstack.Grothendieck) ⟶
      (Pseudofunctor.Grothendieck.map qA' ⋙
        grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Pstack).obj
        ((E.functor.obj (E.inverse.obj (Φ.obj z))).fiber.val.obj
          ((schemeActionLabelsMap G ((torsorTotalSpace G).map
            (counitIsoApp E (Φ.obj z)).inv.base)).obj (l₀ z))))
    (hχz : HEq χz.base
      (((schemeActionLabelsMap G ((torsorTotalSpace G).map
          (counitIsoApp E (Φ.obj z)).inv.base)).obj (l₀ z)).fiber.down.as ≫
        (E.functor.obj (E.inverse.obj (Φ.obj z))).base.fiber.π ≫
        eqToHom (Functor.congr_obj hE (E.inverse.obj (Φ.obj z)))).op)
    [IsIso ((Functor.Fiber.fiberInclusion.map
      (counitIsoApp E (Φ.obj z)).inv.fiber).app (l₀ z))] :
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Pstack
    let Gq := Pseudofunctor.Grothendieck.map qA' ⋙ K
    let vεz := (Functor.Fiber.fiberInclusion.map
      (counitIsoApp E (Φ.obj z)).inv.fiber).app (l₀ z)
    (χz ≫ Gq.map (inv vεz ≫ (mk z).hom) ≫
      K.map (eqNat.hom.app (op z)) ≫
      eqToHom (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj z))).base =
      (eqToHom (hΦ_proj z).symm ≫
        (stackActionQuotientProjection G A).map (counitIsoApp E (Φ.obj z)).inv ≫
        eqToHom (Functor.congr_obj hE (E.inverse.obj (Φ.obj z)))).op := by
  intro K Gq vεz
  let tz := E.inverse.obj (Φ.obj z)
  let εz := counitIsoApp E (Φ.obj z)
  have hχb : HEq χz.base (εz.inv.base.base ≫ eqToHom (Functor.congr_obj hE tz)).op :=
    hχz.trans (hl₀_π z εz (Functor.congr_obj hE tz))
  obtain ⟨hv1, hv1'⟩ := stackQuotient_ev_base εz.inv (l₀ z)
  have hv1_inv : (inv vεz).base = eqToHom hv1.symm := groth_vertical_inv vεz hv1 hv1'
  obtain ⟨hmk, hmk'⟩ := hmk_base z
  have hGq_base : (Gq.map (inv vεz ≫ (mk z).hom)).base =
      eqToHom (congrArg Grothendieck.base (hv1.symm.trans hmk)) := by
    change ((inv vεz ≫ (mk z).hom).base).base = _
    have hb : (inv vεz ≫ (mk z).hom).base = eqToHom (hv1.symm.trans hmk) := by
      change (inv vεz).base ≫ (mk z).hom.base = _
      rw [hv1_inv, hmk', eqToHom_trans]
    rw [hb]
    exact eqToHom_map (Grothendieck.forget _) _
  have heqNat_base : ∃ h, (K.map (eqNat.hom.app (op z))).base = eqToHom h := by
    have h1 := heqNat (op z)
    let pTriv := Pseudofunctor.Grothendieck.forget
      (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack).action
    let idZ := 𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))
    have h2 := IsHomLift.fac' pTriv idZ (eqNat.hom.app (op z))
    rw [Category.id_comp, eqToHom_trans] at h2
    refine ⟨congrArg Grothendieck.base
      ((IsHomLift.domain_eq pTriv idZ (eqNat.hom.app (op z))).trans
        (IsHomLift.codomain_eq pTriv idZ (eqNat.hom.app (op z))).symm), ?_⟩
    exact (congrArg (Grothendieck.forget _).map h2).trans (eqToHom_map (Grothendieck.forget _) _)
  obtain ⟨heqn, heqn'⟩ := heqNat_base
  have htriv_b : (eqToHom (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj z))).base =
      eqToHom (congrArg Pseudofunctor.Grothendieck.base
        (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj z))) :=
    groth_base_eqToHom _
  have hrest : (Gq.map (inv vεz ≫ (mk z).hom) ≫
      K.map (eqNat.hom.app (op z)) ≫
      eqToHom (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj z))).base =
      eqToHom ((congrArg Grothendieck.base (hv1.symm.trans hmk)).trans
        (heqn.trans (congrArg Pseudofunctor.Grothendieck.base
          (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj z))))) := by
    change (Gq.map (inv vεz ≫ (mk z).hom)).base ≫
      (K.map (eqNat.hom.app (op z))).base ≫
      (eqToHom (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj z))).base = _
    rw [hGq_base, heqn', htriv_b]
    simp only [eqToHom_trans]
  have hψb : (χz ≫ Gq.map (inv vεz ≫ (mk z).hom) ≫
      K.map (eqNat.hom.app (op z)) ≫
      eqToHom (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj z))).base =
      χz.base ≫ eqToHom _ := groth_comp_base_eqToHom _ _ _ hrest
  have heq_target : HEq (χz ≫ Gq.map (inv vεz ≫ (mk z).hom) ≫
      K.map (eqNat.hom.app (op z)) ≫
      eqToHom (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj z))).base
      (εz.inv.base.base ≫ eqToHom (Functor.congr_obj hE tz)).op :=
    (heq_of_eq hψb).trans ((comp_eqToHom_heq _ _).trans hχb)
  have hcast : ∀ {a b : Over S} (e : a = b) (u : b ⟶ tz.base), HEq u.op (eqToHom e ≫ u).op := by
    rintro a _ rfl u
    simp only [eqToHom_refl, Category.id_comp]
    exact HEq.rfl
  exact eq_of_heq (heq_target.trans
    (hcast (hΦ_proj z).symm (εz.inv.base.base ≫ eqToHom (Functor.congr_obj hE tz))))

private theorem functor_cancel_marked_nat
    {C D : Type*} [Category* C] [Category* D] (Gq : C ⥤ D)
    {d d' : D} (rm : d' ⟶ d)
    {x1 y1 x2 y2 y3 u1 u2 : C}
    (χx : d ⟶ Gq.obj y1) (χx' : d' ⟶ Gq.obj y2) (χp : d' ⟶ Gq.obj y3)
    (vεx : x1 ⟶ y1) [IsIso vεx] (mkx : x1 ≅ u1)
    (vεx' : x2 ⟶ y2) [IsIso vεx'] (mkx' : x2 ⟶ u2) (Tf : u2 ⟶ u1)
    (vm : y1 ⟶ y3) [IsIso vm] (mapA' : y2 ⟶ y3)
    (hmorph : rm ≫ χx ≫ Gq.map vm = χp)
    (hlabel : χx' ≫ Gq.map mapA' = χp)
    (ha' : inv vεx' ≫ mkx' ≫ Tf ≫ mkx.inv ≫ vεx ≫ vm = mapA') :
    rm ≫ χx ≫ Gq.map (inv vεx ≫ mkx.hom) = χx' ≫ Gq.map ((inv vεx' ≫ mkx') ≫ Tf) := by
  let uCancel := Gq.map (mkx.inv ≫ vεx ≫ vm)
  have : IsIso uCancel := inferInstance
  apply (cancel_mono uCancel).1
  have hLHS : (rm ≫ χx ≫ Gq.map (inv vεx ≫ mkx.hom)) ≫ uCancel = χp := by
    simp only [uCancel, Category.assoc, ← Gq.map_comp, Iso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc]
    exact hmorph
  have hRHS : (χx' ≫ Gq.map ((inv vεx' ≫ mkx') ≫ Tf)) ≫ uCancel = χp := by
    simp only [uCancel, Category.assoc, ← Gq.map_comp]
    rw [ha']
    exact hlabel
  exact hLHS.trans hRHS.symm

private theorem eqToHom_cancel_triv
    {D : Type*} [Category* D] {a b c d : D}
    (h1 : a = b) (h2 : c = d) (u : a ⟶ c) (v : b ⟶ d)
    (h : eqToHom h1.symm ≫ u ≫ eqToHom h2 = v) :
    eqToHom h1 ≫ v = u ≫ eqToHom h2 := by
  subst h1 h2
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h.symm

private theorem outer_nat_assemble
    {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    (Q : C₁ ⥤ C₂) (K : C₂ ⥤ D)
    {d d' c c' : D} (rm : d' ⟶ d) (rj : c' ⟶ c)
    {y y' u u' : C₁} {v v' : C₂}
    (χx : d ⟶ K.obj (Q.obj y)) (χx' : d' ⟶ K.obj (Q.obj y'))
    (a : y ⟶ u) (a' : y' ⟶ u') (Tf : u' ⟶ u)
    (e : Q.obj u ⟶ v) (e' : Q.obj u' ⟶ v') (Sf : v' ⟶ v)
    (t : K.obj v ⟶ c) (t' : K.obj v' ⟶ c')
    (htriv : t' ≫ rj = K.map Sf ≫ t)
    (hnat_eq : Q.map Tf ≫ e = e' ≫ Sf)
    (hinner : rm ≫ χx ≫ (Q ⋙ K).map a = χx' ≫ (Q ⋙ K).map (a' ≫ Tf)) :
    (χx' ≫ (Q ⋙ K).map a' ≫ K.map e' ≫ t') ≫ rj =
      rm ≫ (χx ≫ (Q ⋙ K).map a ≫ K.map e ≫ t) := by
  calc (χx' ≫ (Q ⋙ K).map a' ≫ K.map e' ≫ t') ≫ rj
      = χx' ≫ (Q ⋙ K).map a' ≫ K.map e' ≫ (t' ≫ rj) := by simp only [Category.assoc]
    _ = χx' ≫ (Q ⋙ K).map a' ≫ (K.map e' ≫ K.map Sf) ≫ t := by
        rw [htriv]; simp only [Category.assoc]
    _ = χx' ≫ (Q ⋙ K).map a' ≫ (K.map (Q.map Tf) ≫ K.map e) ≫ t := by
        rw [← K.map_comp, ← hnat_eq, K.map_comp]
    _ = (χx' ≫ (Q ⋙ K).map (a' ≫ Tf)) ≫ K.map e ≫ t := by
        simp only [Category.assoc, Functor.comp_map, K.map_comp, Q.map_comp]
    _ = (rm ≫ χx ≫ (Q ⋙ K).map a) ≫ K.map e ≫ t := by rw [← hinner]
    _ = rm ≫ (χx ≫ (Q ⋙ K).map a ≫ K.map e ≫ t) := by simp only [Category.assoc]

private theorem unitLift_groth_nat_inner
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category* D]
    (Gq : A.action.Grothendieck ⥤ D)
    {d d' : D} (rm : d' ⟶ d)
    {yx yx' lxObj lxObj' : StackActionQuotientTotal G A}
    (Lf : lxObj ⟶ lxObj')
    (εx : yx ≅ lxObj) (εx' : yx' ≅ lxObj')
    (Fm : yx ⟶ yx') (hnat : Lf ≫ εx'.inv = εx.inv ≫ Fm)
    (l₀x : SchemeActionLabels G ((torsorTotalSpace G).obj lxObj.base))
    (l₀x' : SchemeActionLabels G ((torsorTotalSpace G).obj lxObj'.base))
    {ux ux' : A.action.Grothendieck}
    (mkx : lxObj.fiber.val.obj l₀x ≅ ux)
    (mkx' : lxObj'.fiber.val.obj l₀x' ≅ ux')
    (Tf : ux' ⟶ ux)
    (hmk_nat : ∃ a : l₀x' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map Lf.base)).obj l₀x,
      mkx'.hom ≫ Tf ≫ mkx.inv ≫
        (Functor.Fiber.fiberInclusion.map Lf.fiber).app l₀x =
      lxObj'.fiber.val.map a)
    (χx : d ⟶ Gq.obj (yx.fiber.val.obj
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map εx.inv.base)).obj l₀x)))
    (χx' : d' ⟶ Gq.obj (yx'.fiber.val.obj
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map εx'.inv.base)).obj l₀x')))
    (χp : d' ⟶ Gq.obj (yx'.fiber.val.obj
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map Fm.base)).obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map εx.inv.base)).obj l₀x))))
    (hχ_label : ∀ a' : (schemeActionLabelsMap G ((torsorTotalSpace G).map εx'.inv.base)).obj l₀x' ⟶
        (schemeActionLabelsMap G ((torsorTotalSpace G).map Fm.base)).obj
          ((schemeActionLabelsMap G ((torsorTotalSpace G).map εx.inv.base)).obj l₀x),
      χx' ≫ Gq.map (yx'.fiber.val.map a') = χp)
    (hχ_morph : rm ≫ χx ≫ Gq.map ((Functor.Fiber.fiberInclusion.map Fm.fiber).app
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map εx.inv.base)).obj l₀x)) = χp)
    [IsIso ((Functor.Fiber.fiberInclusion.map εx.inv.fiber).app l₀x)]
    [IsIso ((Functor.Fiber.fiberInclusion.map εx'.inv.fiber).app l₀x')] :
    rm ≫ χx ≫ Gq.map (inv ((Functor.Fiber.fiberInclusion.map εx.inv.fiber).app l₀x) ≫ mkx.hom) =
      χx' ≫ Gq.map ((inv ((Functor.Fiber.fiberInclusion.map εx'.inv.fiber).app l₀x') ≫
        mkx'.hom) ≫ Tf) := by
  have : IsIso ((Functor.Fiber.fiberInclusion.map Fm.fiber).app
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map εx.inv.base)).obj l₀x)) :=
    stackQuotient_ev_isIso hF Fm _
  obtain ⟨a0, hrel⟩ := hmk_nat
  obtain ⟨a', ha'⟩ := quotientTotal_marked_comm Lf εx εx' Fm hnat l₀x l₀x' a0 mkx mkx' Tf hrel
  exact functor_cancel_marked_nat Gq rm χx χx' χp
    ((Functor.Fiber.fiberInclusion.map εx.inv.fiber).app l₀x) mkx
    ((Functor.Fiber.fiberInclusion.map εx'.inv.fiber).app l₀x') mkx'.hom Tf
    ((Functor.Fiber.fiberInclusion.map Fm.fiber).app _) (yx'.fiber.val.map a')
    hχ_morph (hχ_label a') ha'

/-- Given Grothendieck-valued evaluation arrows `χ'` on an opaque presentation equivalence `E` and
a marked functor `Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A`, the identity-label
restriction `jA'` lifts vertically through `E.functor` to `Φ`. -/
theorem exists_unitLift_iso_of_grothChi
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hPstack : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Pstack.obj ⟨U⟩))
    (E : Pstack.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (hE : E.functor ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget Pstack)
    (qA' : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack).action)
    (χ' : ∀ (t : Pstack.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
      (⟨op t.base, t.fiber⟩ : Pstack.Grothendieck) ⟶
        (Pseudofunctor.Grothendieck.map qA' ⋙
          grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Pstack).obj
          ((E.functor.obj t).fiber.val.obj l))
    (hχ'_base : ∀ (t : Pstack.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
      HEq (χ' t l).base (l.fiber.down.as ≫ (E.functor.obj t).base.fiber.π ≫
        eqToHom (Functor.congr_obj hE t)).op)
    (hχ'_label : ∀ (t : Pstack.CoGrothendieck)
      {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)}
      (a : l ⟶ l'),
      χ' t l ≫ (Pseudofunctor.Grothendieck.map qA' ⋙
          grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Pstack).map
        ((E.functor.obj t).fiber.val.map a) = χ' t l')
    (hχ'_morph : ∀ {t t' : Pstack.CoGrothendieck} (m : t ⟶ t')
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.functor.obj t).base)),
      coGrothRev hPstack m ≫ χ' t l ≫
        (Pseudofunctor.Grothendieck.map qA' ⋙
          grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Pstack).map
          ((Functor.Fiber.fiberInclusion.map (E.functor.map m).fiber).app l) =
        χ' t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map (E.functor.map m).base)).obj l))
    (Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hΦ_proj : ∀ z, (stackActionQuotientProjection G A).obj (Φ.obj z) = z.base)
    (l₀ : ∀ z, SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj z).base))
    (hl₀_π : ∀ z {y : StackActionQuotientTotal G A} (ε : y ≅ Φ.obj z) {U : Over S}
      (b : y.base.base = U),
      let l := (schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj (l₀ z)
      HEq ((l.fiber.down.as ≫ y.base.fiber.π ≫ eqToHom b).op)
        ((ε.inv.base.base ≫ eqToHom b).op))
    (mk : ∀ z, (Φ.obj z).fiber.val.obj (l₀ z) ≅ (actionSectionFunctor A hF).obj (op z))
    (hmk_base : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (hmk_nat : ∀ {x x' : F.CoGrothendieck} (f : x ⟶ x'),
      ∃ a : l₀ x' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f).base)).obj (l₀ x),
        (mk x').hom ≫ (actionSectionFunctor A hF).map f.op ≫ (mk x).inv ≫
          (Functor.Fiber.fiberInclusion.map (Φ.map f).fiber).app (l₀ x) =
        (Φ.obj x').fiber.val.map a)
    (jA' : F ⟶ Pstack)
    (hj : jA' = A.restrict ▸ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack).restrict ▸
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft qA') :
    ∃ θ : Pseudofunctor.CoGrothendieck.map jA' ⋙ E.functor ≅ Φ,
      ∀ z, ∃ h, (stackActionQuotientProjection G A).map (θ.hom.app z) = eqToHom h := by
  let triv := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Pstack
  let K : triv.action.Grothendieck ⥤ Pstack.Grothendieck :=
    grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Pstack
  let Gq := Pseudofunctor.Grothendieck.map qA' ⋙ K
  obtain ⟨eqNat, heqNat⟩ := actionSectionFunctor_naturality_for G hF hPstack qA' jA' hj
  obtain ⟨hTrivObj, hTrivMap⟩ := actionSectionFunctor_trivial_forgetLabels
    (yonedaGrp.obj G) Pstack hPstack
  have hvε_iso : ∀ z : F.CoGrothendieck,
      IsIso ((Functor.Fiber.fiberInclusion.map
        (counitIsoApp E (Φ.obj z)).inv.fiber).app (l₀ z)) := fun z =>
    stackQuotient_ev_isIso hF (counitIsoApp E (Φ.obj z)).inv (l₀ z)
  let ψ : ∀ z : F.CoGrothendieck,
      (⟨op (E.inverse.obj (Φ.obj z)).base,
        (E.inverse.obj (Φ.obj z)).fiber⟩ : Pstack.Grothendieck) ⟶
      ⟨op ((Pseudofunctor.CoGrothendieck.map jA').obj z).base,
        ((Pseudofunctor.CoGrothendieck.map jA').obj z).fiber⟩ := fun z =>
    letI := hvε_iso z
    χ' (E.inverse.obj (Φ.obj z))
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map
        (counitIsoApp E (Φ.obj z)).inv.base)).obj (l₀ z)) ≫
    Gq.map (inv ((Functor.Fiber.fiberInclusion.map
        (counitIsoApp E (Φ.obj z)).inv.fiber).app (l₀ z)) ≫ (mk z).hom) ≫
    K.map (eqNat.hom.app (op z)) ≫
    eqToHom (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj z))
  refine exists_functorIso_of_rev_family hPstack E (stackActionQuotientProjection G A) hE
    (Pseudofunctor.CoGrothendieck.map jA') Φ (fun z => (hΦ_proj z).symm) ψ
    (fun z => by
      have := hvε_iso z
      exact unitLift_groth_base G hF hPstack E hE qA' jA' eqNat heqNat hTrivObj
        Φ hΦ_proj l₀ hl₀_π mk hmk_base z _ (hχ'_base _ _))
    (fun {x x'} f => by
      have := hvε_iso x
      have := hvε_iso x'
      have : IsIso ((Pseudofunctor.CoGrothendieck.map jA').map f).fiber :=
        (hPstack (op ((Pseudofunctor.CoGrothendieck.map jA').obj x).base)).all_isIso _
      exact outer_nat_assemble (Pseudofunctor.Grothendieck.map qA') K
        (coGrothRev hPstack (E.inverse.map (Φ.map f)))
        (coGrothRev hPstack ((Pseudofunctor.CoGrothendieck.map jA').map f))
        (χ' (E.inverse.obj (Φ.obj x)) _)
        (χ' (E.inverse.obj (Φ.obj x')) _)
        (inv ((Functor.Fiber.fiberInclusion.map
          (counitIsoApp E (Φ.obj x)).inv.fiber).app (l₀ x)) ≫ (mk x).hom)
        (inv ((Functor.Fiber.fiberInclusion.map
          (counitIsoApp E (Φ.obj x')).inv.fiber).app (l₀ x')) ≫ (mk x').hom)
        ((actionSectionFunctor A hF).map f.op)
        (eqNat.hom.app (op x))
        (eqNat.hom.app (op x'))
        ((actionSectionFunctor triv hPstack).map
          ((Pseudofunctor.CoGrothendieck.map jA').map f).op)
        (eqToHom (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj x)))
        (eqToHom (hTrivObj ((Pseudofunctor.CoGrothendieck.map jA').obj x')))
        (eqToHom_cancel_triv _ _ _ _
          ((hTrivMap ((Pseudofunctor.CoGrothendieck.map jA').map f)).trans
            (coGrothRev_eq hPstack ((Pseudofunctor.CoGrothendieck.map jA').map f)).symm))
        (natTrans_naturality_comp eqNat f.op)
        (unitLift_groth_nat_inner G hF Gq
          (coGrothRev hPstack (E.inverse.map (Φ.map f)))
          (Φ.map f) (counitIsoApp E (Φ.obj x)) (counitIsoApp E (Φ.obj x'))
          (E.functor.map (E.inverse.map (Φ.map f)))
          (counitIsoApp_inv_naturality E (Φ.map f))
          (l₀ x) (l₀ x') (mk x) (mk x') ((actionSectionFunctor A hF).map f.op)
          (hmk_nat f)
          (χ' (E.inverse.obj (Φ.obj x)) _) (χ' (E.inverse.obj (Φ.obj x')) _)
          (χ' (E.inverse.obj (Φ.obj x')) _)
          (fun a' => hχ'_label (E.inverse.obj (Φ.obj x')) a')
          (hχ'_morph (E.inverse.map (Φ.map f)) _)))

end HodgeAtoms.Stack
