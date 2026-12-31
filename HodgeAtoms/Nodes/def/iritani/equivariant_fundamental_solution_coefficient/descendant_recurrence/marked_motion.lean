module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y Q D : StackInGroupoids.{0}}
  (k : StackInGroupoids.Hom Y Q) (q : StackInGroupoids.Hom Q D)

local notation "M" => Pseudofunctor.CoGrothendieck.map
local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "yt" => Y.toSchPseudofunctor.CoGrothendieck
local notation "qt" => Q.toSchPseudofunctor.CoGrothendieck
local notation "dt" => D.toSchPseudofunctor.CoGrothendieck

set_option backward.isDefEq.respectTransparency false in
/-- Lift a prescribed change of marking after arbitrary affine base change. -/
theorem marked_affine_motion (d : dt)
    (φ : ∀ x : yt, (M q).obj ((M k).obj x) ⟶ d)
    (ho : ∀ (w : qt) (e : (M q).obj w ⟶ d),
      ∃ (x : Y.toSchPseudofunctor.obj ⟨op w.base⟩) (a : w ⟶ (M k).obj ⟨w.base,x⟩),
        a.base = 𝟙 w.base ∧ (M q).map a ≫ φ ⟨w.base,x⟩ = e)
    (L : StackFiniteLocallyFreeModule D) (τ : L.carrier.val.obj (op d))
    {K R : Type} [Field K] [CommRing R]
    (x : Y.toSchPseudofunctor.obj ⟨op (pt K)⟩) (i : K →+* R) (u : Rˣ)
    (shift : ∀ (z : D.toSchPseudofunctor.obj ⟨op (pt R)⟩)
      (α : (⟨pt R,z⟩ : dt) ⟶ d), ∃ β : (⟨pt R,z⟩ : dt) ⟶ d,
        L.carrier.val.map β.op τ =
          specSectionScalar (Q := D) z u.val • L.carrier.val.map α.op τ) :
    ∃ (z : Y.toSchPseudofunctor.obj ⟨op (pt R)⟩)
      (a : (M k).obj ⟨pt R,z⟩ ⟶ (M k).obj ⟨pt K,x⟩),
      a.base = Spec.map (CommRingCat.ofHom i) ∧
      L.carrier.val.map (φ ⟨pt R,z⟩).op τ =
        specSectionScalar (Q := D) ((M q).obj ((M k).obj ⟨pt R,z⟩)).fiber u.val •
          L.carrier.val.map ((M q).map a ≫ φ ⟨pt K,x⟩).op τ := by
  let f := Spec.map (CommRingCat.ofHom i)
  let y := (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x
  let p : (⟨pt R,y⟩ : yt) ⟶ ⟨pt K,x⟩ := ⟨f,𝟙 _⟩
  let w := (M k).obj ⟨pt R,y⟩
  let α := (M q).map ((M k).map p) ≫ φ ⟨pt K,x⟩
  obtain ⟨β,hβ⟩ := shift ((M q).obj w).fiber α
  obtain ⟨z,a,ha,ea⟩ := ho w β
  obtain ⟨b,hb,eb⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid (𝟙 _) a
    (𝟙 w.base) (by change 𝟙 w.base ≫ a.base = 𝟙 w.base; rw [ha,Category.id_comp])
  refine ⟨z,b ≫ (M k).map p,?_,?_⟩
  · change b.base ≫ f = f
    rw [hb]
    exact Category.id_comp f
  have h : (M q).map b ≫ β = φ ⟨pt R,z⟩ := by
    rw [← ea,← Category.assoc,← Functor.map_comp,eb,CategoryTheory.Functor.map_id,Category.id_comp]
    rfl
  have hb' : ((M q).map b).base = Spec.map (CommRingCat.ofHom (RingHom.id R)) := by
    change b.base = Spec.map (𝟙 (CommRingCat.of R))
    rw [hb,Spec.map_id]
    rfl
  have he := specSectionScalar_map L ((M q).map b) (RingHom.id R) hb' u.val (L.carrier.val.map α.op τ)
  have he' := (congrArg (fun s => L.carrier.val.map ((M q).map b).op s) hβ).trans he
  have hleft := specSectionScalar_map_comp L ((M q).map b) β τ
  rw [h] at hleft
  have hright := specSectionScalar_map_comp L ((M q).map b) α τ
  rw [Functor.map_comp,Category.assoc]
  exact (hleft.symm.trans he').trans (congrArg (fun s : L.carrier.val.obj (op ((M q).obj ((M k).obj ⟨pt R,z⟩))) => specSectionScalar (Q := D) ((M q).obj ((M k).obj ⟨pt R,z⟩)).fiber u.val • s) hright)

end HodgeAtoms.Stack
