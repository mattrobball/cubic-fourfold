module

public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.marked_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_generic_marking
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_orbit_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_marking_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_expand_comparison

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

theorem contact_frame_alternative_of_markings
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    {D : StackInGroupoids.{0}} (q : StackInGroupoids.Hom Q.X D)
    (t : StackInGroupoids.Hom (schemeStack S) D)
    (sq : IsTwoCartesian k Y.toBase q t)
    (B : StackFiniteLocallyFreeModule D)
    (τ : B.carrier.val.obj (op (schemePointObject t)))
    (shift : ∀ (R : Type) [CommRing R] (u : Rˣ)
      (z : D.toSchPseudofunctor.obj ⟨op (pt R)⟩)
      (α : (⟨pt R,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject t),
      ∃ β : (⟨pt R,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject t,
        B.carrier.val.map β.op τ =
          specSectionScalar (Q := D) z u.val • B.carrier.val.map α.op τ)
    (sep : ∀ (F : Type) [Field F] (z : D.toSchPseudofunctor.obj ⟨op (pt F)⟩)
      (α β : (⟨pt F,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject t),
      B.carrier.val.map α.op τ = B.carrier.val.map β.op τ → α = β)
    (hn : ∀ (F : Type) [Field F] (z : D.toSchPseudofunctor.obj ⟨op (pt F)⟩)
      (α : (⟨pt F,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject t),
      B.carrier.val.map α.op τ ≠ 0)
    (hY : IsSeparatedDMFiniteType Y)
    (K : Type) [Field K] (x : Y.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩) :
    let L := stackFiniteLocallyFree_pullback q B
    let y₀ := (Pseudofunctor.CoGrothendieck.map k).obj ⟨Spec (CommRingCat.of K), x⟩
    ∀ (hL : ∀ x t, (L.pullback x).rank t = 1) (v : L.carrier.val.obj (op y₀)), v ≠ 0 →
    (∃ (F : Type) (iF : Field F),
      letI : Field F := iF
      ∃ (_ : IsAlgClosed F) (z : Q.X.toSchPseudofunctor.obj ⟨op (pt F)⟩) (f g : (⟨pt F,z⟩ : Q.X.toSchPseudofunctor.CoGrothendieck) ⟶ y₀) (t : Fˣ),
        f.base = g.base ∧ (∀ j : ℤ, t ^ j = 1 → j = 0) ∧
        L.carrier.val.map g.op v = specSectionScalar (Q := Q.X) z t.val • L.carrier.val.map f.op v) ∨
      (∃ (y : Q.X.toSchPseudofunctor.obj ⟨op (pt (RatFunc K))⟩) (δ : (⟨pt (RatFunc K),y⟩ : Q.X.toSchPseudofunctor.CoGrothendieck) ⟶ y₀)
        (d : RatFunc K),
        δ.base = Spec.map (CommRingCat.ofHom (RatFunc.C : K →+* RatFunc K)) ∧
        (∀ c, d ≠ RatFunc.C c) ∧
        let v' := specSectionScalar (Q := Q.X) y RatFunc.X • L.carrier.val.map δ.op v
        ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (pt F)⟩)
          (p q : (⟨pt F,z⟩ : Q.X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨pt (RatFunc K),y⟩),
          L.carrier.val.map p.op v' = L.carrier.val.map q.op v' →
          (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf Q.X.toSchPseudofunctor Q.X.isGroupoid)).obj.map p.op (specSectionScalar (Q := Q.X) y d) =
            (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf Q.X.toSchPseudofunctor Q.X.isGroupoid)).obj.map q.op (specSectionScalar (Q := Q.X) y d)) := by
  intro L y₀ hL v hv
  obtain ⟨φ,hφ,ho,ha⟩ := sq.exists_trivialization_arrows
  obtain ⟨y,δ,hδ,he⟩ := contact_generic_marking k q _ φ ho B τ shift x
    (hn K ((M q).obj y₀).fiber (φ ⟨pt K,x⟩)) (hL y₀) v hv
  let Z : Y.X.toSchPseudofunctor.CoGrothendieck := ⟨pt (RatFunc K),y⟩
  let W := (M k).obj Z
  let w := specSectionScalar (Q := Q.X) W.fiber RatFunc.X • L.carrier.val.map δ.op v
  have he' : w = B.carrier.val.map (φ Z).op τ := he.symm
  rcases contact_orbit_coordinate Y hY y (RatFunc.expand K 2).toRingHom with h | h
  · obtain ⟨z,p,r,hp,hr⟩ := h
    let E := AlgebraicClosure (RatFunc K)
    let i := algebraMap (RatFunc K) E
    let A := (M k).obj ⟨pt E,z⟩
    have hnat (a : (⟨pt E,z⟩ : Y.X.toSchPseudofunctor.CoGrothendieck) ⟶ Z) :
        L.carrier.val.map ((M k).map a).op w = B.carrier.val.map (φ ⟨pt E,z⟩).op τ := by
      rw [he']
      exact (specSectionScalar_map_comp B ((M q).map ((M k).map a)) (φ Z) τ).trans
        (by rw [hφ])
    obtain ⟨u,hu,ht',heq⟩ := contact_expand_comparison L i y₀.fiber W.fiber A.fiber
      δ ((M k).map p) ((M k).map r) hδ hp hr v ((hnat p).trans (hnat r).symm)
    exact Or.inl ⟨E,inferInstance,inferInstance,A.fiber,(M k).map r ≫ δ,
      (M k).map p ≫ δ,u,hu,ht',heq⟩
  · obtain ⟨c,hc,hcoord⟩ := h
    refine Or.inr ⟨W.fiber,δ,c,hδ,?_,?_⟩
    · rintro a rfl
      exact hc (RatFunc.expand_C 2 a)
    intro w' F _ z p r heq
    change L.carrier.val.map p.op w = L.carrier.val.map r.op w at heq
    rw [he'] at heq
    have hmark := sep F _ ((M q).map p ≫ φ Z) ((M q).map r ≫ φ Z)
      (((specSectionScalar_map_comp B ((M q).map p) (φ Z) τ).symm.trans heq).trans
        (specSectionScalar_map_comp B ((M q).map r) (φ Z) τ))
    change p.base.appTop.hom (specSectionScalar (Q := Q.X) W.fiber c) =
      r.base.appTop.hom (specSectionScalar (Q := Q.X) W.fiber c)
    rw [specSectionScalar_apply]
    exact contact_marking_coordinate k q _ φ hφ ha y c hcoord z p r hmark



end HodgeAtoms.Stack
