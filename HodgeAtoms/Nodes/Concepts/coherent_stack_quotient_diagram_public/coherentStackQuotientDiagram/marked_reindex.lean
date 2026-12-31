module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_slice
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option cleanup.letToHave false

/-- A comparison of torsors and their values persists under reindexing and a
vertical natural transformation on the target. -/
theorem torsorComparison_reindex {S : Scheme.{u}} {G H : Grp (Over S)}
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {E : Type*} [Category E] (F : E ⥤ StackActionQuotientTotal H R)
    (W : E ⥤ StackActionQuotientTotal G A)
    (h : HasTorsorComparison ρ (X := X) R A F W)
    {D : Type*} [Category D] (U : D ⥤ E) (Z : D ⥤ StackActionQuotientTotal G A)
    (a : U ⋙ W ⟶ Z) (ha : ∀ t, ∃ e, (a.app t).base.base = eqToHom e) :
    HasTorsorComparison ρ (X := X) R A (U ⋙ F) Z := by
  obtain ⟨φ, hp, he, hn, hv⟩ := h.maps
  let Q : StackActionQuotientTotal G A ⥤ Mod (Over S) G.X :=
    Pseudofunctor.CoGrothendieck.forget _ ⋙ torsorTotalSpace G
  let b := fun t => (Q.map (a.app t)).hom
  refine ⟨⟨fun t => φ (U.obj t) ≫ b t, ?_, ?_, ?_, ?_⟩⟩
  · intro t
    obtain ⟨e, h₁⟩ := hp (U.obj t)
    obtain ⟨d, h₂⟩ := ha t
    refine ⟨e.trans d, ?_⟩
    have h₃ : b t ≫ (Z.obj t).base.fiber.π =
        (W.obj (U.obj t)).base.fiber.π ≫ eqToHom d :=
      (torsorTotalSpace_map_π (G := G) (a.app t).base).trans
        (congrArg ((W.obj (U.obj t)).base.fiber.π ≫ ·) h₂)
    erw [Category.assoc, h₃, ← Category.assoc, h₁, Category.assoc, eqToHom_trans]
    rfl
  · intro t V g p
    have h₁ := congrArg (· ≫ b t) (he (U.obj t) g p)
    unfold b at h₁
    erw [IsModHom.map_smul (Q.map (a.app t)).hom (g ≫ ρ.hom.hom) (p ≫ φ (U.obj t)), Category.assoc, Category.assoc] at h₁
    exact h₁
  · intro t t' m
    have h₁ := congrArg (fun f => (Q.map f).hom) (a.naturality m)
    have qcomp {x y z : Mod (Over S) G.X} (c : x ⟶ y) (d : y ⟶ z) :
        (c ≫ d).hom = c.hom ≫ d.hom := rfl
    simp only [Q.map_comp, qcomp] at h₁
    have h₂ := congrArg (· ≫ b t') (hn (U.map m))
    erw [Category.assoc, Category.assoc] at h₂
    exact h₂.trans ((congrArg (φ (U.obj t) ≫ ·) h₁).trans (Category.assoc _ _ _).symm)
  · intro t V p
    obtain ⟨i⟩ := hv (U.obj t) V p
    let f : coherentEquivariantMap_at G A (Q.obj (W.obj (U.obj t))) V
        (p ≫ φ (U.obj t)) (W.obj (U.obj t)).fiber ⟶
        coherentEquivariantMap_at G A (Q.obj (Z.obj t)) V
          ((p ≫ φ (U.obj t)) ≫ b t) (Z.obj t).fiber :=
      coherentEquivariantMap_at_map G A _ V (p ≫ φ (U.obj t)) (a.app t).fiber
    have : IsGroupoid (X.val.obj ⟨op V⟩) := X.property.1 _
    have hf : IsIso f := IsGroupoid.all_isIso f
    erw [← Category.assoc]
    exact ⟨i ≪≫ @asIso _ _ _ _ f hf⟩

end HodgeAtoms.Stack
