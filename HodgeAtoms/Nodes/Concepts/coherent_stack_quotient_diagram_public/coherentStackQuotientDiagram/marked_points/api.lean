module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionPointsMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_change
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory
namespace HodgeAtoms.Stack
universe u
variable {S : Scheme.{u}} {G H : Grp (Over S)}
set_option cleanup.letToHave false
local notation "D" => Grothendieck (deloopedPresheaf (yonedaGrp.obj H))
variable (ρ : H ⟶ G) {X : FppfSliceStack S}
    (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    {E : Type*} [Category E] (Q : E ⥤ Mod (Over S) G.X)
    (Φ : R.action.Grothendieckᵒᵖ ⥤ E)
    (s : ∀ x : R.action.Grothendieck, x.base.base.unop ⟶ (Q.obj (Φ.obj (op x))).X)
    (ht : ∀ {x y : R.action.Grothendieck} (f : x ⟶ y),
      ((show y.base.base.unop ⟶ H.X from f.base.fiber) ≫ ρ.hom.hom) • (f.base.base.unop ≫ s x) =
        s y ≫ (Q.map (Φ.map f.op)).hom)
include ht

/-- Transport the section transformation law along identifications of label bases. -/
theorem markedChart_aligned_smul {x y : R.action.Grothendieck} {z w : D}
    (e : x.base = z) (e' : y.base = w) (f : x ⟶ y) (a : z ⟶ w)
    (hf : f.base = eqToHom e ≫ a ≫ eqToHom e'.symm) :
    ((show w.base.unop ⟶ H.X from a.fiber) ≫ ρ.hom.hom) •
      (a.base.unop ≫ eqToHom (congrArg (fun j : D => j.base.unop) e.symm) ≫ s x) =
      (eqToHom (congrArg (fun j : D => j.base.unop) e'.symm) ≫ s y) ≫
        (Q.map (Φ.map f.op)).hom := by
  subst z w
  have h : f.base = a := by simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hf
  subst a
  simpa only [eqToHom_refl, Category.id_comp] using ht f

variable [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

/-- Evaluating marked sections along chart arrows gives points natural in labels and tests. -/
theorem markedChart_label_points
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (F : P.CoGrothendieck ⥤ StackActionQuotientTotal H R)
    (W : P.CoGrothendieck ⥤ E)
    (b : ∀ (t : P.CoGrothendieck) (l : SchemeActionLabels H ((torsorTotalSpace H).obj (F.obj t).base)),
        Φ.obj (op ((F.obj t).fiber.val.obj l)) ⟶ W.obj t)
    (hl : ∀ t {l l' : SchemeActionLabels H ((torsorTotalSpace H).obj (F.obj t).base)} (a : l ⟶ l'),
        Φ.map ((F.obj t).fiber.val.map a).op ≫ b t l = b t l')
    (hm : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') l,
        Φ.map (totalFiberApp H (F.map m) l).op ≫ b t l ≫ W.map m =
          b t' ((schemeActionLabelsMap H ((torsorTotalSpace H).map (F.map m).base)).obj l)) :
    let L := fun t => SchemeActionLabels H ((torsorTotalSpace H).obj (F.obj t).base)
    let k := fun t (l : L t) =>
      eqToHom (congrArg (fun j : D => j.base.unop) (Functor.congr_obj (F.obj t).fiber.property l).symm) ≫
        s ((F.obj t).fiber.val.obj l) ≫ (Q.map (b t l)).hom
    (∀ t {l l' : L t} (a : l ⟶ l'),
      ((show l'.base.base.unop ⟶ H.X from a.base.fiber) ≫ ρ.hom.hom) •
        (a.base.base.unop ≫ k t l) = k t l') ∧
    ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L t),
      k t l ≫ (Q.map (W.map m)).hom =
        k t' ((schemeActionLabelsMap H ((torsorTotalSpace H).map (F.map m).base)).obj l) := by
  intro L k
  have qcomp {x y z : Mod (Over S) G.X} (a : x ⟶ y) (d : y ⟶ z) : (a ≫ d).hom = a.hom ≫ d.hom := rfl
  have aux := @markedChart_aligned_smul _ _ _ ρ X R E _ Q Φ s ht
  constructor
  · intro t l l' a
    have h := @aux _ _ _ _ (Functor.congr_obj (F.obj t).fiber.property l)
      (Functor.congr_obj (F.obj t).fiber.property l') ((F.obj t).fiber.val.map a)
      a.base (Functor.congr_hom (F.obj t).fiber.property a)
    have hh := congrArg (· ≫ (Q.map (b t l)).hom) h
    rw [IsModHom.map_smul] at hh
    simp only [Category.assoc, ← qcomp, ← Q.map_comp, hl] at hh
    exact hh
  · intro t t' m l
    let l' := (schemeActionLabelsMap H ((torsorTotalSpace H).map (F.map m).base)).obj l
    obtain ⟨e, he⟩ := totalFiberApp_base_eq H (F.map m) l
    have h := @aux _ _ _ _ (Functor.congr_obj (F.obj t).fiber.property l)
      (Functor.congr_obj (F.obj t').fiber.property l') (totalFiberApp H (F.map m) l)
      (𝟙 l.base) (by erw [he, Category.id_comp, eqToHom_trans])
    have ho : (1 : l.base.base.unop ⟶ H.X) ≫ ρ.hom.hom = 1 :=
      map_one ((yonedaGrp.map ρ).app l.base.base).hom
    change ((1 : l.base.base.unop ⟶ H.X) ≫ ρ.hom.hom) • (𝟙 l.base.base.unop ≫ _) = _ at h
    erw [ho, one_smul, Category.id_comp] at h
    have hn := congrArg (fun f => (Q.map f).hom) (hm m l)
    simp only [Q.map_comp, qcomp] at hn
    dsimp only [k]
    erw [Category.assoc, Category.assoc, ← Category.assoc, h, Category.assoc, hn]
    exact Category.assoc _ _ _

end HodgeAtoms.Stack
