module

public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_modification.fiber_base

import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open HodgeAtoms.Stack.TorsorCoconeDescent
theorem contact_normalize_labels {S : Scheme.{0}} {H : Grp (Over S)}
    (X Z : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    {I : Type*} [Category* I] (W : I ⥤ StackActionQuotientTotal H B)
    (D : I ⥤ Z.val.CoGrothendieck) (b : ∀ t, (W.obj t).base.base = (D.obj t).base)
    (K : B.action.Grothendieck ⥤ Z.val.Grothendieck) :
    let L := fun t => SchemeActionLabels H ((torsorTotalSpace H).obj (W.obj t).base)
    let z := fun t => (⟨op (D.obj t).base, (D.obj t).fiber⟩ : Z.val.Grothendieck)
    (∃ χ : ∀ (t : I) (l : L t), z t ⟶ K.obj ((W.obj t).fiber.val.obj l),
      (∀ t (l : L t),
        let s : l.base.base.unop ⟶ ((torsorTotalSpace H).obj (W.obj t).base).X := l.fiber.down.as
        HEq (χ t l).base (s ≫ (W.obj t).base.fiber.π ≫ eqToHom (b t)).op) ∧
      ∀ {t t' : I} (m : t ⟶ t') (l : L t) (r : L t')
        (a : r ⟶ (schemeActionLabelsMap H ((torsorTotalSpace H).map (W.map m).base)).obj l),
        χ t' r ≫ K.map ((W.obj t').fiber.val.map a) =
          (⟨(D.map m).base.op, inv (D.map m).fiber⟩ : z t' ⟶ z t) ≫
            χ t l ≫ K.map ((Functor.Fiber.fiberInclusion.map (W.map m).fiber).app l)) →
    let E := fun (t : I) (l : L t) (x : B.action.obj ⟨l.base⟩) =>
      (⟨l.base,x⟩ : B.action.Grothendieck) = (W.obj t).fiber.val.obj l
    ∃ χ : ∀ t (l : L t) (x : B.action.obj ⟨l.base⟩), E t l x →
          (z t ⟶ K.obj ⟨l.base,x⟩),
      (∀ t (l : L t) x (hx : E t l x),
        let s : l.base.base.unop ⟶ ((torsorTotalSpace H).obj (W.obj t).base).X := l.fiber.down.as
        HEq (χ t l x hx).base (s ≫ (W.obj t).base.fiber.π ≫ eqToHom (b t)).op) ∧
      ∀ {t t' : I} (m : t ⟶ t') (l : L t) (r : L t')
        (a : r ⟶ (schemeActionLabelsMap H ((torsorTotalSpace H).map (W.map m).base)).obj l)
        x (hx : E t' r x) y (hy : E t l y),
        ∃ f : (⟨r.base,x⟩ : B.action.Grothendieck) ⟶ ⟨l.base,y⟩, f.base = a.base ∧
          χ t' r x hx ≫ K.map f =
            (⟨(D.map m).base.op, inv (D.map m).fiber⟩ : z t' ⟶ z t) ≫ χ t l y hy := by
  intro L z hk E
  obtain ⟨k,hb,hm⟩ := hk
  refine ⟨fun t l x hx => k t l ≫ eqToHom (congrArg K.obj (Eq.symm hx)), ?_, ?_⟩
  · intro t l x hx s
    change HEq ((k t l).base ≫ (eqToHom (congrArg K.obj (Eq.symm hx))).base) _
    rw [groth_eqToHom_base]
    exact (comp_eqToHom_heq _ _).trans (hb t l)
  · intro t t' m l r a x hx y hy
    let r' := (schemeActionLabelsMap H ((torsorTotalSpace H).map (W.map m).base)).obj l
    let h := (Functor.congr_obj (W.obj t).fiber.property l).trans
      (Functor.congr_obj (W.obj t').fiber.property r').symm
    let p := (Functor.Fiber.fiberInclusion.map (W.map m).fiber).app l
    have hg : ∀ u, IsGroupoid (B.action.obj u) := fun u => by
      rw [coherentGroupPresheafAction_obj_eq]
      exact X.property.1 _
    have : IsIso p.fiber := @IsGroupoid.all_isIso _ _ (hg _) _ _ p.fiber
    exact contact_cocone_square K hx hy ((W.obj t').fiber.val.map a)
      p a.base h
      (Functor.congr_hom (W.obj t').fiber.property a) (contact_cocone_fiber_base (W.map m) l)
      (k t' r) (k t l) _ (hm m l r a)


end HodgeAtoms.Stack
