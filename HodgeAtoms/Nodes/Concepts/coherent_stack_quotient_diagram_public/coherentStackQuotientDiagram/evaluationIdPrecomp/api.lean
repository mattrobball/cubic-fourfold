module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

namespace Stack

universe u

/-- Label-dropping functor out of the Grothendieck category of the trivial action, written
directly on components so it matches `IsTorsorQuotientCoconeEvaluationId` syntactically. -/
private noncomputable abbrev precompForgetLabels {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck where
  obj x := ⟨x.base.base, x.fiber⟩
  map f := ⟨f.base.base, f.fiber⟩
  map_id x :=
    (grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
      Z.val).map_id x
  map_comp f g :=
    (grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
      Z.val).map_comp f g

/-- Abstract evaluation predicate over an arbitrary presentation stack and total-category functor
into the trivial-action quotient total category. -/
private def evalPrecompPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S)
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (post : Pstack.CoGrothendieck ⥤
      StackActionQuotientTotal G (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val))
    (hP : ∀ t, (post.obj t).base.base = t.base)
    (d : Pstack ⟶ Z.val) : Prop :=
  let F := precompForgetLabels G Z
  let image := Pseudofunctor.CoGrothendieck.map d
  let z (t : Pstack.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let points (t : Pstack.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  ∃ χ : ∀ (t : Pstack.CoGrothendieck) (l : points t),
      z t ⟶ F.obj ((post.obj t).fiber.val.obj l),
    (∀ (t : Pstack.CoGrothendieck) (l : points t),
      let y := post.obj t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (hP t)).op) ∧
    (∀ (t : Pstack.CoGrothendieck) {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ F.map ((post.obj t).fiber.val.map a) = χ t l') ∧
    (∀ {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let f := (post.map m).base
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l
      reverse m ≫ χ t l ≫ F.map (totalFiberApp G (post.map m) l) = χ t' l')

/-- `IsTorsorQuotientCoconeEvaluationId` equals `evalPrecompPred` on the quotient slice
presentation. -/
private theorem evalId_eq_evalPrecompPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val) :
    IsTorsorQuotientCoconeEvaluationId G X Z A c d =
      evalPrecompPred G Z
        (stackActionQuotientSlicePresentation G X A).1
        ((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
          stackActionQuotientTotalMap G c)
        (fun t => CategoryTheory.Functor.congr_obj
          (stackActionQuotientSlicePresentation G X A).2.property t)
        d := by
  unfold IsTorsorQuotientCoconeEvaluationId evalPrecompPred totalFiberApp
  dsimp only
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Base section compatibility along a torsor morphism whose base map is an equality transport. -/
private theorem precomp_section_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {x y : Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))}
    {b : Over S} (f : x ⟶ y) (hx : x.base = b) (hy : y.base = b)
    (hf : ∃ h, f.base = eqToHom h)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj x)) :
    let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj x).X := l.fiber.down.as
    let s' : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y).X :=
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l).fiber.down.as
    s' ≫ y.fiber.π ≫ eqToHom hy = s ≫ x.fiber.π ≫ eqToHom hx := by
  obtain ⟨he, hhe⟩ := hf
  intro s s'
  have hπ : ((torsorTotalSpace G).map f).hom ≫ y.fiber.π = x.fiber.π ≫ f.base :=
    torsorTotalSpace_map_π f
  change (s ≫ ((torsorTotalSpace G).map f).hom) ≫ y.fiber.π ≫ eqToHom hy =
    s ≫ x.fiber.π ≫ eqToHom hx
  calc
    (s ≫ ((torsorTotalSpace G).map f).hom) ≫ y.fiber.π ≫ eqToHom hy
        = s ≫ (((torsorTotalSpace G).map f).hom ≫ y.fiber.π) ≫ eqToHom hy := by
            simp only [Category.assoc]
    _ = s ≫ (x.fiber.π ≫ f.base) ≫ eqToHom hy := by rw [hπ]
    _ = s ≫ x.fiber.π ≫ eqToHom he ≫ eqToHom hy := by rw [hhe, Category.assoc]
    _ = s ≫ x.fiber.π ≫ eqToHom hx := by rw [eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing along a strong transformation with a vertical comparison isomorphism of total
functors preserves `evalPrecompPred`. -/
private theorem evalPrecompPred_precomp {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S)
    {Pstack Qstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (dX : Pstack ⟶ Qstack) (d : Qstack ⟶ Z.val)
    (postA : Pstack.CoGrothendieck ⥤
      StackActionQuotientTotal G (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val))
    (postB : Qstack.CoGrothendieck ⥤
      StackActionQuotientTotal G (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val))
    (hA : ∀ t, (postA.obj t).base.base = t.base)
    (hB : ∀ s, (postB.obj s).base.base = s.base)
    (epost : Pseudofunctor.CoGrothendieck.map dX ⋙ postB ≅ postA)
    (hepost : ∀ t, ∃ h, (epost.inv.app t).base.base = eqToHom h)
    (hd : evalPrecompPred G Z Qstack postB hB d) :
    evalPrecompPred G Z Pstack postA hA (dX ≫ d) := by
  obtain ⟨χ, hb, ha, hm⟩ := hd
  refine ⟨fun t l =>
      letI := totalFiberApp_isIso G (epost.inv.app t) l
      χ ((Pseudofunctor.CoGrothendieck.map dX).obj t)
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map (epost.inv.app t).base)).obj l) ≫
        (precompForgetLabels G Z).map (inv (totalFiberApp G (epost.inv.app t) l)),
    ?_, ?_, ?_⟩
  · intro t l
    have := totalFiberApp_isIso G (epost.inv.app t) l
    obtain ⟨hinv, hhinv⟩ := totalFiberApp_inv_base_eq G (epost.inv.app t) l
    have hFbase :
        ((precompForgetLabels G Z).map (inv (totalFiberApp G (epost.inv.app t) l))).base =
        eqToHom (congrArg (CategoryTheory.Grothendieck.forget
          (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))).obj hinv) := by
      change (CategoryTheory.Grothendieck.forget
          (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))).map
          (inv (totalFiberApp G (epost.inv.app t) l)).base = _
      rw [hhinv, eqToHom_map]
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hFbase]
    have hsec := precomp_section_eq G (epost.inv.app t).base (hA t)
      (hB ((Pseudofunctor.CoGrothendieck.map dX).obj t)) (hepost t) l
    dsimp only [CategoryTheory.Functor.comp_obj] at hsec
    have hbase := hb ((Pseudofunctor.CoGrothendieck.map dX).obj t)
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map (epost.inv.app t).base)).obj l)
    dsimp only at hbase ⊢
    rw [hsec] at hbase
    exact heq_comp_eqToHom _ hbase
  · intro t l l' a
    have := totalFiberApp_isIso G (epost.inv.app t) l
    have := totalFiberApp_isIso G (epost.inv.app t) l'
    let aB := (schemeActionLabelsMap G ((torsorTotalSpace G).map (epost.inv.app t).base)).map a
    exact precomp_fiber_step (precompForgetLabels G Z)
      (χ ((Pseudofunctor.CoGrothendieck.map dX).obj t)
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map (epost.inv.app t).base)).obj l))
      (χ ((Pseudofunctor.CoGrothendieck.map dX).obj t)
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map (epost.inv.app t).base)).obj l'))
      ((postA.obj t).fiber.val.map a)
      ((postB.obj ((Pseudofunctor.CoGrothendieck.map dX).obj t)).fiber.val.map aB)
      (totalFiberApp G (epost.inv.app t) l)
      (totalFiberApp G (epost.inv.app t) l')
      (totalFiberApp_naturality G (epost.inv.app t) a)
      (ha ((Pseudofunctor.CoGrothendieck.map dX).obj t) aB)
  · intro t t' m l
    let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (postA.map m).base)).obj l
    let lB := (schemeActionLabelsMap G ((torsorTotalSpace G).map (epost.inv.app t).base)).obj l
    let lB' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (epost.inv.app t').base)).obj l'
    let mB := (Pseudofunctor.CoGrothendieck.map dX).map m
    have := totalFiberApp_isIso G (epost.inv.app t) l
    have := totalFiberApp_isIso G (epost.inv.app t') l'
    obtain ⟨hl_eq, hsq⟩ := totalFiberApp_square G (epost.inv.naturality m) l
    have hU : (postB.obj ((Pseudofunctor.CoGrothendieck.map dX).obj t')).fiber.val.obj
          ((schemeActionLabelsMap G ((torsorTotalSpace G).map (postB.map mB).base)).obj lB) =
        (postB.obj ((Pseudofunctor.CoGrothendieck.map dX).obj t')).fiber.val.obj lB' :=
      congrArg (postB.obj ((Pseudofunctor.CoGrothendieck.map dX).obj t')).fiber.val.obj hl_eq
    have hχ_heq : ∀ {l1 l2 : SchemeActionLabels G ((torsorTotalSpace G).obj
        (postB.obj ((Pseudofunctor.CoGrothendieck.map dX).obj t')).base)},
        l1 = l2 →
        HEq (χ ((Pseudofunctor.CoGrothendieck.map dX).obj t') l1)
          (χ ((Pseudofunctor.CoGrothendieck.map dX).obj t') l2) := by
      rintro l1 _ rfl
      exact HEq.rfl
    have hr := coGrothendieck_reverse_precomp_eq (fun V => Z.property.1 V.as) dX d m
    exact precomp_morph_step (precompForgetLabels G Z) _ _ hr
      (χ ((Pseudofunctor.CoGrothendieck.map dX).obj t) lB)
      (χ ((Pseudofunctor.CoGrothendieck.map dX).obj t')
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map (postB.map mB).base)).obj lB))
      (χ ((Pseudofunctor.CoGrothendieck.map dX).obj t') lB')
      (totalFiberApp G (postA.map m) l)
      (totalFiberApp G (postB.map mB) lB)
      (totalFiberApp G (epost.inv.app t) l)
      (totalFiberApp G (epost.inv.app t') l')
      hU (hχ_heq hl_eq) hsq (hm mB lB)

/-- Composite natural isomorphism comparing precomposed and postcomposed total functors. -/
private noncomputable def precompEpost
    {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
    [Category* E]
    (dX : C₁ ⥤ C₂) (P : C₁ ⥤ D₁) (Q : C₂ ⥤ D₂) (M : D₁ ⥤ D₂) (N : D₂ ⥤ E) (MN : D₁ ⥤ E)
    (eα : dX ⋙ Q ≅ P ⋙ M) (θ : M ⋙ N ≅ MN) :
    dX ⋙ (Q ⋙ N) ≅ P ⋙ MN :=
  (Functor.associator dX Q N).symm ≪≫
    Functor.isoWhiskerRight eα N ≪≫
    Functor.associator P M N ≪≫
    Functor.isoWhiskerLeft P θ

/-- Verticality of the inverse of `precompEpost` along an abstract projection functor. -/
private theorem precompEpost_inv_proj_eq
    {C₁ C₂ D₁ D₂ E B : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
    [Category* E] [Category* B]
    (dX : C₁ ⥤ C₂) (P : C₁ ⥤ D₁) (Q : C₂ ⥤ D₂) (M : D₁ ⥤ D₂) (N : D₂ ⥤ E) (MN : D₁ ⥤ E)
    (proj : E ⥤ B)
    (eα : dX ⋙ Q ≅ P ⋙ M) (θ : M ⋙ N ≅ MN)
    (heα : ∀ t, ∃ h, proj.map (N.map (eα.hom.app t)) = eqToHom h)
    (hθ : ∀ x, ∃ h, proj.map (θ.hom.app x) = eqToHom h)
    (t : C₁) :
    ∃ h, proj.map ((precompEpost dX P Q M N MN eα θ).inv.app t) = eqToHom h := by
  obtain ⟨h1, hh1⟩ := heα t
  obtain ⟨h2, hh2⟩ := hθ (P.obj t)
  have hhom : ∃ h, proj.map ((precompEpost dX P Q M N MN eα θ).hom.app t) = eqToHom h := by
    refine ⟨h1.trans h2, ?_⟩
    dsimp only [precompEpost, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Functor.whiskerRight_app, Functor.whiskerLeft_app]
    simp only [Category.id_comp]
    rw [CategoryTheory.Functor.map_comp, hh1, hh2, eqToHom_trans]
  obtain ⟨h, hh⟩ := hhom
  refine ⟨h.symm, ?_⟩
  have h1' : proj.map ((precompEpost dX P Q M N MN eα θ).inv.app t) ≫
      proj.map ((precompEpost dX P Q M N MN eα θ).hom.app t) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [hh] at h1'
  have h2' := congrArg (· ≫ eqToHom h.symm) h1'
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
    using h2'

/-- `stackActionQuotientTotalMap` commutes with `stackActionQuotientProjection` on morphisms. -/
private theorem totalMap_proj_map_eq {S : Scheme.{u}} (G : Grp (Over S))
    {F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁}
    {A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂}
    (c : A₁.action ⟶ A₂.action)
    {x y : StackActionQuotientTotal G A₁} (u : x ⟶ y) :
    (stackActionQuotientProjection G A₂).map ((stackActionQuotientTotalMap G c).map u) =
      (stackActionQuotientProjection G A₁).map u :=
  rfl

/-- `stackActionQuotientProjection` sends a morphism to its double-base component. -/
private theorem proj_map_eq_base_base {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {x y : StackActionQuotientTotal G A} (u : x ⟶ y) :
    (stackActionQuotientProjection G A).map u = u.base.base :=
  rfl

/-- Abstract precomposition step for `evalPrecompPred` given a comparison isomorphism `eα` and
composition isomorphism `θ`, keeping concrete slice presentations out of the proof. -/
private theorem evalPrecompPred_precomp_of_iso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Y : FppfSliceStack S} (Z : FppfSliceStack S)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}
    (α : A.action ⟶ B.action)
    (c : B.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (Pstack Qstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (Pfun : Pstack.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (Qfun : Qstack.CoGrothendieck ⥤ StackActionQuotientTotal G B)
    (dX : Pstack ⟶ Qstack) (d : Qstack ⟶ Z.val)
    (hP : Pfun ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget Pstack)
    (hQ : Qfun ⋙ stackActionQuotientProjection G B = Pseudofunctor.CoGrothendieck.forget Qstack)
    (eα : Pseudofunctor.CoGrothendieck.map dX ⋙ Qfun ≅ Pfun ⋙ stackActionQuotientTotalMap G α)
    (heα : ∀ t, ∃ h, (stackActionQuotientProjection G B).map (eα.hom.app t) = eqToHom h)
    (θ : stackActionQuotientTotalMap G α ⋙ stackActionQuotientTotalMap G c ≅
      stackActionQuotientTotalMap G (α ≫ c))
    (hθ : ∀ x, ∃ h,
      (stackActionQuotientProjection G (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val)).map
        (θ.hom.app x) = eqToHom h)
    (hd : evalPrecompPred G Z Qstack (Qfun ⋙ stackActionQuotientTotalMap G c)
      (fun s => CategoryTheory.Functor.congr_obj hQ s) d) :
    evalPrecompPred G Z Pstack (Pfun ⋙ stackActionQuotientTotalMap G (α ≫ c))
      (fun t => CategoryTheory.Functor.congr_obj hP t) (dX ≫ d) := by
  let epost := precompEpost (Pseudofunctor.CoGrothendieck.map dX) Pfun Qfun
    (stackActionQuotientTotalMap G α) (stackActionQuotientTotalMap G c)
    (stackActionQuotientTotalMap G (α ≫ c)) eα θ
  have heα' : ∀ t, ∃ h,
      (stackActionQuotientProjection G (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val)).map
        ((stackActionQuotientTotalMap G c).map (eα.hom.app t)) = eqToHom h := fun t => by
    obtain ⟨h, hh⟩ := heα t
    exact ⟨h, (totalMap_proj_map_eq G c (eα.hom.app t)).trans hh⟩
  have hepost_inv : ∀ t, ∃ h, (epost.inv.app t).base.base = eqToHom h := fun t => by
    obtain ⟨h, hh⟩ := precompEpost_inv_proj_eq (Pseudofunctor.CoGrothendieck.map dX)
      Pfun Qfun
      (stackActionQuotientTotalMap G α) (stackActionQuotientTotalMap G c)
      (stackActionQuotientTotalMap G (α ≫ c))
      (stackActionQuotientProjection G (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val))
      eα θ heα' hθ t
    exact ⟨h, (proj_map_eq_base_base G _ (epost.inv.app t)).symm.trans hh⟩
  exact evalPrecompPred_precomp G Z dX d
    (Pfun ⋙ stackActionQuotientTotalMap G (α ≫ c))
    (Qfun ⋙ stackActionQuotientTotalMap G c)
    (fun t => CategoryTheory.Functor.congr_obj hP t)
    (fun s => CategoryTheory.Functor.congr_obj hQ s)
    epost hepost_inv hd

/-- Precomposing by the slice map of a morphism of coherent actions preserves the identity-action
evaluation predicate. -/
theorem IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Y Z : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}
    (α : A.action ⟶ B.action)
    {c : B.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d : (stackActionQuotientSlicePresentation G Y B).1 ⟶ Z.val}
    (hd : IsTorsorQuotientCoconeEvaluationId G Y Z B c d) :
    IsTorsorQuotientCoconeEvaluationId G X Z A (α ≫ c)
      (stackActionQuotientSliceMap G X Y A B α ≫ d) := by
  obtain ⟨eα, heα⟩ := stackActionQuotientSliceMap_comparison G X Y A B α
  obtain ⟨θ, hθ⟩ := stackActionQuotientTotalMap_comp_iso G α c
  rw [evalId_eq_evalPrecompPred G c d] at hd
  rw [evalId_eq_evalPrecompPred G (α ≫ c) (stackActionQuotientSliceMap G X Y A B α ≫ d)]
  exact evalPrecompPred_precomp_of_iso G Z α c
    (stackActionQuotientSlicePresentation G X A).1
    (stackActionQuotientSlicePresentation G Y B).1
    (stackActionQuotientSlicePresentation G X A).2.val.functor
    (stackActionQuotientSlicePresentation G Y B).2.val.functor
    (stackActionQuotientSliceMap G X Y A B α) d
    (stackActionQuotientSlicePresentation G X A).2.property
    (stackActionQuotientSlicePresentation G Y B).2.property
    eα heα θ hθ hd

end Stack

end HodgeAtoms

end
