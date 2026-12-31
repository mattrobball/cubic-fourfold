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


theorem chartZeroProjectedSquare {C : Type*} [Category* C] (F : C ⥤ D)
    {x y x₀ y₀ z t : C} (i : x₀ ≅ x) (j : y₀ ≅ y) (f : x ⟶ y) (k : x₀ ⟶ y₀)
    (g : z ⟶ t) (b : t ⟶ y) (hk : k ≫ j.hom = i.hom ≫ f)
    {a p q m : D} (r : a ≅ F.obj z) (s : m ≅ F.obj x) (u : p ≅ F.obj x₀)
    (l : q ≅ F.obj y₀) (c : p ≅ m) (d : a ⟶ m) (v : p ⟶ q)
    (hc : c.hom ≫ s.hom = u.hom ≫ F.map i.hom)
    (hd : d ≫ s.hom ≫ F.map f = (r.hom ≫ F.map g) ≫ F.map b)
    (hv : v = u.hom ≫ F.map k ≫ l.inv) :
    d ≫ c.inv ≫ v = r.hom ≫ F.map (g ≫ b ≫ j.inv) ≫ l.inv := by
  apply (cancel_mono (l.hom ≫ F.map j.hom)).mp
  simp only [hv, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← F.map_comp k, hk, F.map_comp, ← Category.assoc u.hom, ← hc, Category.assoc,
    Iso.inv_hom_id_assoc, hd, ← F.map_comp j.inv, Iso.inv_hom_id, F.map_id,
    Category.comp_id, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem chartZeroImageOver
    (hz : ∀ z, (c₀ z).hom.base ≫ (eqToIso hn).hom.app z =
      (eqToIso hn).hom.app ((map A.zeroSection).obj ((map π).obj z)) ≫
        E.map ((ι X.toSchPseudofunctor z.base).map
          (onTest(A.zeroSection_over,z.base) ((map π).obj z).fiber)))
    (hd₀ : ∀ w, (d₀ w).hom.base ≫ ((chartForwardBaseIso q n E u o hn) w).hom =
        ((chartForwardBaseIso q n E u o hn) ((map B.zeroSection).obj ((map ρ).obj w))).hom ≫
          E.map ((ι X.toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (onTest(B.zeroSection_over,w.base) ((map ρ).obj w).fiber))))
    (e : map (B.zeroSection ≫ q) ⋙ n ≅ map (u ≫ A.zeroSection) ⋙ n)
    (hstep : ∀ w, e.hom.app ((map ρ).obj w) =
      (d₀ w).hom ≫ (c₀ ((map q).obj w)).inv ≫
        n.map ((ι Z.toSchPseudofunctor w.base).map
          (atTest(A.zeroSection, w.base).map (onTest(o, w.base) w.fiber)))) :
    ∀ w, (Pseudofunctor.CoGrothendieck.forget P).map (e.hom.app ((map ρ).obj w)) =
      eqToHom (Functor.congr_obj hn ((map (B.zeroSection ≫ q)).obj ((map ρ).obj w))) ≫
        E.map ((ι X.toSchPseudofunctor w.base).map
          (onTest(o, w.base) (atTest(B.zeroSection, w.base).obj ((map ρ).obj w).fiber) ≫
            atTest(u, w.base).map (onTest(B.zeroSection_over, w.base) ((map ρ).obj w).fiber) ≫
            onTest(A.zeroSection_over.symm, w.base)
              (atTest(u, w.base).obj ((map ρ).obj w).fiber))) ≫
        eqToHom (Functor.congr_obj hn ((map (u ≫ A.zeroSection)).obj ((map ρ).obj w))).symm := by
  intro w
  let z := (map q).obj w
  let y := (map ρ).obj w
  let p := (map A.zeroSection).obj ((map π).obj z)
  let t := (map (u ≫ A.zeroSection)).obj y
  let K := (ι X.toSchPseudofunctor w.base) ⋙ E
  let r := (eqToIso hn).app ((map (B.zeroSection ≫ q)).obj y)
  let a := (eqToIso hn).app t
  let f := onTest(o,w.base) w.fiber
  let k := atTest(A.zeroSection,w.base).map f
  let ZO := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.zeroSection_over ⟨op w.base⟩)
  let ziso (x : X.toSchPseudofunctor.obj ⟨op w.base⟩) :
      atTest(π,w.base).obj (atTest(A.zeroSection,w.base).obj x) ≅ x :=
    ⟨onTest(A.zeroSection_over,w.base) x, onTest(A.zeroSection_over.symm,w.base) x,
      by simpa only [ZO, Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] using! (ZO.app x).hom_inv_id,
      by simpa only [ZO, Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] using! (ZO.app x).inv_hom_id⟩
  let F := Pseudofunctor.CoGrothendieck.forget P
  have hd := hd₀ w
  rw [chartForwardBaseIso_hom, chartForwardBaseIso_hom] at hd
  have hv := Functor.congr_hom hn ((ι Z.toSchPseudofunctor w.base).map k)
  rw [Functor.comp_map, Functor.comp_map,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι] at hv
  have e₁ : r.hom = eqToHom (Functor.congr_obj hn ((map (B.zeroSection ≫ q)).obj y)) := by
    simp only [r, Iso.app_hom, eqToIso.hom, eqToHom_app]
  have e₂ : a.inv = eqToHom (Functor.congr_obj hn t).symm := by
    simp only [a, Iso.app_inv, eqToIso.inv, eqToHom_app]
  rw [hstep, F.map_comp, F.map_comp, ← e₁, ← e₂]
  let ci := F.mapIso (c₀ z)
  let di := F.map (d₀ w).hom
  refine chartZeroProjectedSquare K (ziso ((map π).obj z).fiber) (ziso ((map u).obj y).fiber)
    f (atTest(π,w.base).map k) (onTest(o,w.base) (atTest(B.zeroSection,w.base).obj y.fiber))
    (atTest(u,w.base).map (onTest(B.zeroSection_over,w.base) y.fiber))
    ((A.zeroSection_over.hom.as.app ⟨op w.base⟩).toNatTrans.naturality f) r ((eqToIso hn).app z) ((eqToIso hn).app p) a
    ci di _ (hz z) hd ?_
  simpa only [p, t, a, Iso.app_hom, Iso.app_inv, eqToIso.hom, eqToIso.inv, eqToHom_app] using! hv

end HodgeAtoms.Stack.CotangentLocal
