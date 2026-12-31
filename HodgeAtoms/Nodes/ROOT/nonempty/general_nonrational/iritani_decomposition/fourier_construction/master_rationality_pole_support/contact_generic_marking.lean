module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.marked_motion
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.field_ratio
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_generic_marking {Y Q D : StackInGroupoids.{0}}
    (k : StackInGroupoids.Hom Y Q) (q : StackInGroupoids.Hom Q D)
    (d : D.toSchPseudofunctor.CoGrothendieck)
    (φ : ∀ x : Y.toSchPseudofunctor.CoGrothendieck, (M q).obj ((M k).obj x) ⟶ d)
    (ho : ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (e : (M q).obj w ⟶ d),
      ∃ (x : Y.toSchPseudofunctor.obj ⟨op w.base⟩) (a : w ⟶ (M k).obj ⟨w.base,x⟩),
        a.base = 𝟙 w.base ∧ (M q).map a ≫ φ ⟨w.base,x⟩ = e)
    (L : StackFiniteLocallyFreeModule D) (τ : L.carrier.val.obj (op d))
    (shift : ∀ (R : Type) [CommRing R] (u : Rˣ)
      (z : D.toSchPseudofunctor.obj ⟨op (pt R)⟩)
      (α : (⟨pt R,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ d),
      ∃ β : (⟨pt R,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ d,
        L.carrier.val.map β.op τ =
          specSectionScalar (Q := D) z u.val • L.carrier.val.map α.op τ)
    {K : Type} [Field K] (x : Y.toSchPseudofunctor.obj ⟨op (pt K)⟩)
    (hτ : L.carrier.val.map (φ ⟨pt K,x⟩).op τ ≠ 0) :
    let A := stackFiniteLocallyFree_pullback q L
    let X := (M k).obj ⟨pt K,x⟩
    ∀ (hA : ∀ t, (A.pullback X).rank t = 1) (v : A.carrier.val.obj (op X)), v ≠ 0 →
      ∃ (y : Y.toSchPseudofunctor.obj ⟨op (pt (RatFunc K))⟩)
        (δ : (M k).obj ⟨pt (RatFunc K),y⟩ ⟶ X),
        δ.base = Spec.map (CommRingCat.ofHom (RatFunc.C : K →+* RatFunc K)) ∧
        L.carrier.val.map (φ ⟨pt (RatFunc K),y⟩).op τ =
          specSectionScalar (Q := Q) ((M k).obj ⟨pt (RatFunc K),y⟩).fiber RatFunc.X •
            A.carrier.val.map δ.op v := by
  intro A X hA v hv
  let s : A.carrier.val.obj (op X) := L.carrier.val.map (φ ⟨pt K,x⟩).op τ
  obtain ⟨a,ha⟩ := stackLine_field_smul_surjective A X.fiber hA s hτ v
  obtain ⟨c,rfl⟩ := (specSectionScalar (Q := Q) X.fiber).surjective a
  change specSectionScalar (Q := Q) X.fiber c • s = v at ha
  have hc : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_smul] at ha
    exact hv ha.symm
  let u : (RatFunc K)ˣ := Units.mk0 (RatFunc.X * RatFunc.C c)
    (mul_ne_zero RatFunc.X_ne_zero (fun h => hc (RatFunc.C_injective (h.trans (map_zero _).symm))))
  obtain ⟨y,δ,hδ,he⟩ := marked_affine_motion k q d φ ho L τ x RatFunc.C u (shift _ u)
  refine ⟨y,δ,hδ,he.trans ?_⟩
  let Z := (M k).obj ⟨pt (RatFunc K),y⟩
  have hs : specSectionScalar (Q := D) ((M q).obj Z).fiber u.val =
      specSectionScalar (Q := Q) Z.fiber (RatFunc.X * RatFunc.C c) :=
    (specSectionScalar_apply (Q := D) _ _).trans (specSectionScalar_apply (Q := Q) _ _).symm
  rw [hs, map_mul, mul_smul, ← ha]
  refine Eq.trans ?_ (congrArg (fun b : A.carrier.val.obj (op Z) =>
    specSectionScalar (Q := Q) Z.fiber RatFunc.X • b)
    (specSectionScalar_map A δ RatFunc.C hδ c s).symm)
  exact congrArg (fun w : A.carrier.val.obj (op Z) =>
    specSectionScalar (Q := Q) Z.fiber RatFunc.X •
      specSectionScalar (Q := Q) Z.fiber (RatFunc.C c) • w)
    (specSectionScalar_map_comp L ((M q).map δ) (φ ⟨pt K,x⟩) τ).symm

end HodgeAtoms.Stack
