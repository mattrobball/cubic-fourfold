module
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_reverse_square
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_raw.api
import all HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TorsorCoconeDescent
theorem contact_cocone_sections {S : Scheme.{0}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) :
    let C := (Over.forget S).op.toPseudofunctor.comp V
    let B := A.restrictGroup (yonedaGrp.map ρ)
    let P := stackActionQuotientSlicePresentation H X B
    ∀ (hC : (∀ U : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨U⟩)) ∧ C.IsStack (Scheme.fppfTopology.over S)),
    let Z : FppfSliceStack S := ⟨C,hC⟩
    ∀ (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) C).action)
      (d : P.1 ⟶ C) (b : sliceExtension P.1 ⟶ V),
      IsTorsorQuotientCoconeEvaluation ρ X Z A c d →
      ∀ (i : P.1 ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension P.1)),
      IsSliceInclusion.{1,0,0,1} P.1 i →
      (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ d) →
    let T := sliceExtensionTotalComparison P.1
    let W := T ⋙ P.2.val.functor
    let M := Pseudofunctor.CoGrothendieck.map b
    letI : ∀ u, IsGroupoid (C.obj u) := fun u => hC.1 u.as
    let U := contact_reverse_functor C ⋙ coGrothendieckPrecomp (Over.forget S) V
    let α := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
      (A := A) (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c
    let K := Pseudofunctor.Grothendieck.map α ⋙ coconeForgetLabels ρ Z
    let L := fun t => SchemeActionLabels H ((torsorTotalSpace H).obj (W.obj t).base)
    let E := fun t (l : L t) (x : B.action.obj ⟨l.base⟩) =>
      (⟨l.base,x⟩ : B.action.Grothendieck) = (W.obj t).fiber.val.obj l
    ∃ χ : ∀ t (l : L t) (x : B.action.obj ⟨l.base⟩), E t l x →
          (U.obj (op (K.obj ⟨l.base,x⟩)) ⟶ M.obj t),
      (∀ t (l : L t) x (hx : E t l x),
        let s : l.base.base.unop ⟶ ((torsorTotalSpace H).obj (W.obj t).base).X := l.fiber.down.as
        HEq (χ t l x hx).base ((s ≫ (W.obj t).base.fiber.π).left ≫
          (actionQuotientUnderlyingTestMarking H X B).val.hom.app t)) ∧
      ∀ {t t' : (sliceExtension P.1).CoGrothendieck} (m : t ⟶ t') (l : L t) (r : L t')
        (a : r ⟶ (schemeActionLabelsMap H ((torsorTotalSpace H).map (W.map m).base)).obj l)
        x (hx : E t' r x) y (hy : E t l y),
        ∃ f : (⟨r.base,x⟩ : B.action.Grothendieck) ⟶ ⟨l.base,y⟩, f.base = a.base ∧
          U.map (K.map f).op ≫ χ t' r x hx = χ t l y hy ≫ M.map m := by
  intro C B P hC Z c d b hd i hi he T W M
  letI : ∀ u, IsGroupoid (C.obj u) := fun u => hC.1 u.as
  intro U α K L E
  obtain ⟨k,hk,hn⟩ := contact_cocone_raw ρ X Z A c d hd
  obtain ⟨e,eb,en⟩ := contact_slice_forget_iso hi b d he
  refine ⟨fun t l x hx => U.map (k (T.obj t) l x hx).op ≫ (e t).hom, ?_, ?_⟩
  · intro t l x hx s
    have hb := eq_of_heq (hk (T.obj t) l x hx)
    change HEq ((k (T.obj t) l x hx).base.unop.left ≫ (e t).hom.base) _
    rw [hb, eb]
    apply heq_of_eq
    change (s ≫ (W.obj t).base.fiber.π ≫ eqToHom (Functor.congr_obj P.2.property (T.obj t))).left ≫
        eqToHom t.fiber.2 = _
    rw [← Category.assoc, Over.comp_left, Category.assoc,
      (actionQuotientUnderlyingTestMarking H X B).property t]
    exact congrArg ((s ≫ (W.obj t).base.fiber.π).left ≫ ·)
      ((congrArg (· ≫ eqToHom t.fiber.2)
        (eqToHom_map (Over.forget S) (Functor.congr_obj P.2.property (T.obj t)))).trans
        (eqToHom_trans _ _))
  · intro t t' m l r a x hx y hy
    obtain ⟨f,hf,hs⟩ := hn (T.map m) l r a x hx y hy
    refine ⟨f,hf,?_⟩
    exact contact_reverse_square (S := S) V ((Pseudofunctor.CoGrothendieck.map d).map (T.map m))
      (K.map f) (k (T.obj t) l y hy) (k (T.obj t') r x hx) (M.map m)
      (e t).hom (e t').hom (en m) hs

end HodgeAtoms.Stack
