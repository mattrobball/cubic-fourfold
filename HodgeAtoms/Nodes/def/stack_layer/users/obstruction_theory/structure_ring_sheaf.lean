module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Stack.Basic

/-!
# The structure ring presheaf on the scheme-chart étale site is a sheaf

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…quasi_coherent_pullback.structure_ring_sheaf` (stated there for algebraic spaces over `Spec ℂ`
at universe 0; nothing in it uses the complex numbers). An algebraic space is TauCeti's
`AlgSpace`, regarded as a stack through `ofAlgSpace`.
-/

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `g i : Q i ⟶ B` be a family of maps of presheaves of sets on schemes such that every
point of `B` over a scheme `T` lifts to some `Q i` locally for the fppf topology of `T`. Global
functions `s i` on the `Q i` that agree on any two points with the same image in `B` come from a
unique global function on `B`. -/
theorem globalFunctions_existsUnique_of_localLift {ι : Type*} {B : Scheme.{u}ᵒᵖ ⥤ Type u}
    (Q : ι → Scheme.{u}ᵒᵖ ⥤ Type u) (g : ∀ i, Q i ⟶ B)
    (hcov : ∀ (T : Scheme.{u}) (b : B.obj (op T)),
      (⨆ i, Presheaf.imageSieve (g i) b) ∈ Scheme.fppfTopology T)
    (s : ∀ i, globalFunctions (Q i))
    (hs : ∀ (i j : ι) (T : Scheme.{u}) (y₁ : (Q i).obj (op T)) (y₂ : (Q j).obj (op T)),
      (g i).app (op T) y₁ = (g j).app (op T) y₂ →
        ((s i).1 (Functor.elementsMk (Q i) (op T) y₁) : Γ(T, ⊤)) =
          (s j).1 (Functor.elementsMk (Q j) (op T) y₂)) :
    ∃! t : globalFunctions B, ∀ i, globalFunctionsMap (g i) t = s i := by
  let O : Scheme.{u}ᵒᵖ ⥤ Type u := Scheme.Γ ⋙ forget CommRingCat.{u}
  have hO : Presieve.IsSheaf Scheme.fppfTopology.{u} O :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf (J := Scheme.fppfTopology.{u})
        (F := forget CommRingCat.{u}) Scheme.Γ (GrothendieckTopology.isSheaf_Γ _))
  have hmem : ∀ {T : Scheme.{u}} (b : B.obj (op T)) {T' : Scheme.{u}} (h : T' ⟶ T),
      (⨆ i, Presheaf.imageSieve (g i) b).arrows h →
        ∃ i, ∃ y : (Q i).obj (op T'), (g i).app _ y = B.map h.op b := by
    intro T b T' h hh
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hh
    exact ⟨i, hi⟩
  let val (i : ι) {T : Scheme.{u}} (y : (Q i).obj (op T)) : O.obj (op T) :=
    (s i).1 (Functor.elementsMk (Q i) (op T) y)
  have val_map : ∀ (i : ι) {T T' : Scheme.{u}} (k : T' ⟶ T) (y : (Q i).obj (op T)),
      O.map k.op (val i y) = val i ((Q i).map k.op y) := by
    intro i T T' k y
    exact (s i).2 (show Functor.elementsMk (Q i) (op T) y ⟶
      Functor.elementsMk (Q i) (op T') ((Q i).map k.op y) from ⟨k.op, rfl⟩)
  have hglue : ∀ {T : Scheme.{u}} (b : B.obj (op T)), ∃ t : O.obj (op T),
      ∀ {T' : Scheme.{u}} (h : T' ⟶ T) (i : ι) (y : (Q i).obj (op T')),
        (g i).app _ y = B.map h.op b → O.map h.op t = val i y := by
    intro T b
    let S := ⨆ i, Presheaf.imageSieve (g i) b
    let fam : Presieve.FamilyOfElements O S.arrows := fun T' h hh =>
      val (hmem b h hh).choose (hmem b h hh).choose_spec.choose
    have fam_spec : ∀ {T' : Scheme.{u}} (h : T' ⟶ T) (hh : S.arrows h) (i : ι)
        (y : (Q i).obj (op T')), (g i).app _ y = B.map h.op b → fam h hh = val i y := by
      intro T' h hh i y hy
      exact hs _ _ _ _ _ ((hmem b h hh).choose_spec.choose_spec.trans hy.symm)
    have hcomp : fam.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro Y Z h k hh
      obtain ⟨i, y, hy⟩ := hmem b h hh
      rw [fam_spec h hh i y hy, val_map]
      refine fam_spec _ (S.downward_closed hh k) i _ ?_
      rw [NatTrans.naturality_apply (g i) k.op y, hy, op_comp, Functor.map_comp]
      rfl
    refine ⟨(hO _ (hcov T b)).amalgamate fam hcomp, ?_⟩
    intro T' h i y hy
    have hh : S.arrows h := by
      exact ⟨_, ⟨i, rfl⟩, ⟨y, hy⟩⟩
    exact ((hO _ (hcov T b)).valid_glue hcomp h hh).trans (fam_spec h hh i y hy)
  choose t ht using fun j : B.Elements => hglue (T := j.1.unop) j.2
  have tmem : ∀ {j j' : B.Elements} (φ : j ⟶ j'), O.map φ.1 (t j) = t j' := by
    intro j j' φ
    refine (hO _ (hcov j'.1.unop j'.2)).isSeparatedFor.ext fun T' k hk => ?_
    obtain ⟨i, y, hy⟩ := hmem j'.2 k hk
    have hy' : (g i).app _ y = B.map (k ≫ φ.1.unop).op j.2 := by
      refine hy.trans ((congrArg (B.map k.op) φ.2.symm).trans ?_)
      rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp]
      rfl
    have e1 : O.map (k ≫ φ.1.unop).op (t j) = O.map k.op (O.map φ.1 (t j)) := by
      rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp]
      rfl
    exact e1.symm.trans ((ht j _ i y hy').trans (ht j' k i y hy).symm)
  refine ⟨⟨t, fun {j j'} φ => tmem φ⟩, fun i => ?_, fun t' ht' => ?_⟩
  · apply Subtype.ext
    funext j
    rw [globalFunctionsMap_apply_val]
    have h1 := ht ((NatTrans.mapElements (g i)).obj j) (𝟙 _) i j.2
      (by rw [op_id, B.map_id]; rfl)
    have e : O.map (𝟙 (unop j.1)).op (t ((NatTrans.mapElements (g i)).obj j)) =
        t ((NatTrans.mapElements (g i)).obj j) := by
      rw [op_id, O.map_id]
      rfl
    exact e.symm.trans h1
  · apply Subtype.ext
    funext j
    refine (hO _ (hcov j.1.unop j.2)).isSeparatedFor.ext fun T' k hk => ?_
    obtain ⟨i, y, hy⟩ := hmem j.2 k hk
    have e1 : O.map k.op (t'.1 j) = t'.1 (Functor.elementsMk B (op T') ((g i).app _ y)) :=
      t'.2 (show j ⟶ Functor.elementsMk B (op T') ((g i).app _ y) from ⟨k.op, hy.symm⟩)
    have e2 : t'.1 (Functor.elementsMk B (op T') ((g i).app _ y)) = val i y :=
      (globalFunctionsMap_apply_val (g i) t' (Functor.elementsMk (Q i) (op T') y)).symm.trans
        (congrArg (fun r : globalFunctions (Q i) => r.1 (Functor.elementsMk (Q i) (op T') y)) (ht' i))
    exact (e1.trans e2).trans (ht j k i y hy).symm


end HodgeAtoms.Stack
