module
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public noncomputable section
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (ι map)
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
variable {Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π pX)
    (B : PointedContractingA1Action Y W ρ pY)
    (q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) 
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ D) 
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)
    (hn : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ E)
    (R : D ⥤ P.CoGrothendieck)
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (d₀ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj ((map q).obj w)
      letI := L.monoidal y.base
      n.obj ((map q).obj ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
        ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩) ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)

theorem chartZeroModelSquare {C : Type*} [Category* C] (F : D ⥤ C)
    {x y t : D} {a b c v : C} (j : x ⟶ y) (k : t ≅ x) (g : t ≅ y)
    (hj : g.hom = k.hom ≫ j) (hv : F.obj t = v)
    (d : a ≅ v) (e : b ≅ v) (u : a ⟶ F.obj y) (p : b ≅ F.obj x) (q : c ≅ F.obj y)
    (f : b ⟶ c) (hf : f ≫ q.hom = p.hom ≫ F.map j)
    (hd : HEq d.hom (u ≫ F.map g.inv)) (he : HEq e.hom (p.hom ≫ F.map k.inv)) :
    u ≫ q.inv = d.hom ≫ e.inv ≫ f := by
  subst v
  have h : j ≫ g.inv = k.inv := by
    apply (cancel_epi k.hom).mp
    rw [← Category.assoc, ← hj, Iso.hom_inv_id, Iso.hom_inv_id]
  have ht : f ≫ q.hom ≫ F.map g.inv = e.hom := by
    rw [← Category.assoc, hf, Category.assoc, ← F.map_comp, h]
    exact (eq_of_heq he).symm
  apply (cancel_mono (q.hom ≫ F.map g.inv)).mp
  rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc, ht,
    Iso.inv_hom_id, Category.comp_id]
  exact (eq_of_heq hd).symm

set_option backward.isDefEq.respectTransparency false in
theorem chartZeroLiftImage
    (ζ : map A.zeroSection ⋙ n ≅ E ⋙ R)
    (hζ : ∀ z, HEq (c₀ z).hom (ζ.hom.app ((map π).obj z) ≫ R.map ((eqToIso hn).inv.app z)))
    (δ : map B.zeroSection ⋙ map q ⋙ n ≅ map u ⋙ E ⋙ R)
    (hδ : ∀ w, HEq (d₀ w).hom (δ.hom.app ((map ρ).obj w) ≫ R.map ((chartForwardBaseIso q n E u o hn) w).inv))
    (hR : ∀ y : D, letI := L.monoidal y; R.obj y = (⟨y, 𝟙_ (P.obj ⟨op y⟩)⟩ : P.CoGrothendieck))
    (e : map (B.zeroSection ≫ q) ⋙ n ≅ map (u ≫ A.zeroSection) ⋙ n)
    (he : ∀ x, e.hom.app x =
      n.map ((Pseudofunctor.CoGrothendieck.mapCompIso B.zeroSection q).hom.app x) ≫
        δ.hom.app x ≫ ζ.inv.app ((map u).obj x) ≫
        n.map ((Pseudofunctor.CoGrothendieck.mapCompIso u A.zeroSection).inv.app x)) :
    ∀ w, e.hom.app ((map ρ).obj w) =
      (d₀ w).hom ≫ (c₀ ((map q).obj w)).inv ≫
        n.map ((ι Z.toSchPseudofunctor w.base).map
          (atTest(A.zeroSection, w.base).map (onTest(o, w.base) w.fiber))) := by
  intro w
  let y := (map ρ).obj w
  let z := (map q).obj w
  let l := (ι X.toSchPseudofunctor w.base).map (onTest(o,w.base) w.fiber)
  have h := chartZeroModelSquare R (E.map l) ((eqToIso hn).app z)
    (chartForwardBaseIso q n E u o hn w) (chartForwardBaseIso_hom q n E u o hn w)
    (hR (n.obj z).base) (d₀ w) (c₀ z) (δ.hom.app y) (ζ.app ((map π).obj z))
    (ζ.app ((map u).obj y)) (n.map ((map A.zeroSection).map l))
    (ζ.hom.naturality l) (hδ w) (hζ z)
  have h₁ : (Pseudofunctor.CoGrothendieck.mapCompIso B.zeroSection q).hom.app y =
      𝟙 ((map q).obj ((map B.zeroSection).obj y)) := by rfl
  have h₂ : (Pseudofunctor.CoGrothendieck.mapCompIso u A.zeroSection).inv.app y =
      𝟙 ((map A.zeroSection).obj ((map u).obj y)) := by rfl
  erw [he, h₁, h₂, n.map_id, n.map_id, Category.id_comp, Category.comp_id,
    ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
  exact h

end HodgeAtoms.Stack.CotangentLocal
