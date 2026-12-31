module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram_map
public import HodgeAtoms.Nodes.«def».stack_layer.strictify_represented_diagram

import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level_map_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_reindex_cartesian
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- Every face square of the strictified relative Čech diagram map is a pullback
square of presheaves. -/
@[blueprint "relative_cech_diagram_cartesian"]
theorem relativeCechDiagramMap_reindex_isPullback
    {C : Type u} [Category.{v} C]
    {P : ObjectProperty (Cᵒᵖ ⥤ Type w)}
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}} (f : F ⟶ G) (t : H ⟶ G)
    {A B : SemiSimplexCategoryᵒᵖ → P.FullSubcategory}
    (e : ∀ n, Bicategory.Equivalence ((relativeCechDiagram.{u, v, w, w + 1} f t).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (A n).obj))
    (d : ∀ n, Bicategory.Equivalence ((relativeCechDiagram.{u, v, w, w + 1} (𝟙 G) t).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B n).obj))
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    IsPullback
      ((strictifyRepresentedDiagram (relativeCechDiagram.{u, v, w, w + 1} f t) A e).map φ).hom
      ((relativeCechDiagramMap f t e d).app k).hom
      ((relativeCechDiagramMap f t e d).app n).hom
      ((strictifyRepresentedDiagram (relativeCechDiagram.{u, v, w, w + 1} (𝟙 G) t) B d).map φ).hom := by
  let I : Type := Fin (k.unop.len + 1)
  let J : Type := Fin (n.unop.len + 1)
  let r : J → I := fun i => SemiSimplexCategory.homEquiv φ.unop i
  let D := strictifyRepresentedDiagram (relativeCechDiagram.{u, v, w, w + 1} f t) A e
  let E := strictifyRepresentedDiagram (relativeCechDiagram.{u, v, w, w + 1} (𝟙 G) t) B d
  let g := relativeCechDiagramMap f t e d
  have hcomm : (D.map φ).hom ≫ (g.app n).hom = (g.app k).hom ≫ (E.map φ).hom :=
    congrArg InducedCategory.Hom.hom (g.naturality φ)
  refine IsPullback.of_forall_isPullback_app fun T => (Types.isPullback_iff _ _ _ _).2 ?_
  have hcommT : (D.map φ).hom.app T ≫ (g.app n).hom.app T =
      (g.app k).hom.app T ≫ (E.map φ).hom.app T :=
    congrArg (fun m => m.app T) hcomm
  let eK_hom := ((e k).hom.app ⟨T⟩).toFunctor
  let eK_inv := ((e k).inv.app ⟨T⟩).toFunctor
  let eN_hom := ((e n).hom.app ⟨T⟩).toFunctor
  let eN_inv := ((e n).inv.app ⟨T⟩).toFunctor
  let dK_hom := ((d k).hom.app ⟨T⟩).toFunctor
  let dK_inv := ((d k).inv.app ⟨T⟩).toFunctor
  let dN_hom := ((d n).hom.app ⟨T⟩).toFunctor
  let dN_inv := ((d n).inv.app ⟨T⟩).toFunctor
  let α := ((relativeCechLevelMapReindex.{u, v, w, w + 1} r f t).hom.as.app ⟨T⟩).toNatTrans
  let liftF := ((TauCeti.Stack.twoFiberProduct.lift.{w + 1, w}
      (relativeCechLevelMap.{u, v, w, w + 1} J f t)
      (relativeCechReindex.{u, v, w, w + 1} r (𝟙 G) t)
      (relativeCechReindex.{u, v, w, w + 1} r f t)
      (relativeCechLevelMap.{u, v, w, w + 1} I f t)
      (relativeCechLevelMapReindex.{u, v, w, w + 1} r f t)).app ⟨T⟩).toFunctor
  have hlift : liftF.IsEquivalence :=
    relativeCechLevel_reindex_isCartesian.{u, v, w, w + 1} r f t ⟨T⟩
  have hunitK : ∀ x, eK_hom.obj (eK_inv.obj x) ≅ x := fun x =>
    { hom := ((e k).counit.hom.as.app ⟨T⟩).toNatTrans.app x
      inv := ((e k).counit.inv.as.app ⟨T⟩).toNatTrans.app x
      hom_inv_id := congrArg (fun η => η.toNatTrans.app x)
        (congrArg (fun m => m.as.app ⟨T⟩) (e k).counit.hom_inv_id)
      inv_hom_id := congrArg (fun η => η.toNatTrans.app x)
        (congrArg (fun m => m.as.app ⟨T⟩) (e k).counit.inv_hom_id) }
  have h_eq_of_dN : ∀ {x y : ((relativeCechDiagram.{u, v, w, w + 1} (𝟙 G) t).obj ⟨n⟩).obj ⟨T⟩},
      Pseudofunctor.ofPresheaf.objEquiv T (dN_hom.obj x) =
      Pseudofunctor.ofPresheaf.objEquiv T (dN_hom.obj y) → Nonempty (x ≅ y) := by
    intro x y hxy
    have hd : dN_hom.obj x = dN_hom.obj y :=
      (Pseudofunctor.ofPresheaf.objEquiv T).injective hxy
    have h1 : x ≅ dN_inv.obj (dN_hom.obj x) :=
      { hom := ((d n).unit.hom.as.app ⟨T⟩).toNatTrans.app x
        inv := ((d n).unit.inv.as.app ⟨T⟩).toNatTrans.app x
        hom_inv_id := congrArg (fun η => η.toNatTrans.app x)
          (congrArg (fun m => m.as.app ⟨T⟩) (d n).unit.hom_inv_id)
        inv_hom_id := congrArg (fun η => η.toNatTrans.app x)
          (congrArg (fun m => m.as.app ⟨T⟩) (d n).unit.inv_hom_id) }
    have h2 : dN_inv.obj (dN_hom.obj y) ≅ y :=
      { hom := ((d n).unit.inv.as.app ⟨T⟩).toNatTrans.app y
        inv := ((d n).unit.hom.as.app ⟨T⟩).toNatTrans.app y
        hom_inv_id := congrArg (fun η => η.toNatTrans.app y)
          (congrArg (fun m => m.as.app ⟨T⟩) (d n).unit.inv_hom_id)
        inv_hom_id := congrArg (fun η => η.toNatTrans.app y)
          (congrArg (fun m => m.as.app ⟨T⟩) (d n).unit.hom_inv_id) }
    exact ⟨h1 ≪≫ eqToIso (congrArg dN_inv.obj hd) ≪≫ h2⟩
  refine ⟨hcommT, ?_, ?_⟩
  · intro p q ⟨hpq1, hpq2⟩
    have h1 : eN_hom.obj (((relativeCechReindex.{u, v, w, w + 1} r f t).app ⟨T⟩).toFunctor.obj (eK_inv.obj ⟨⟨p⟩⟩)) =
        eN_hom.obj (((relativeCechReindex.{u, v, w, w + 1} r f t).app ⟨T⟩).toFunctor.obj (eK_inv.obj ⟨⟨q⟩⟩)) :=
      (Pseudofunctor.ofPresheaf.objEquiv T).injective hpq1
    have h2 : dK_hom.obj (((relativeCechLevelMap.{u, v, w, w + 1} I f t).app ⟨T⟩).toFunctor.obj (eK_inv.obj ⟨⟨p⟩⟩)) =
        dK_hom.obj (((relativeCechLevelMap.{u, v, w, w + 1} I f t).app ⟨T⟩).toFunctor.obj (eK_inv.obj ⟨⟨q⟩⟩)) := by
      rw [show (g.app k).hom = homOfStrongTrans ((e k).inv ≫ relativeCechLevelMap.{u, v, w, w + 1} I f t ≫ (d k).hom) from
        congrArg InducedCategory.Hom.hom (relativeCechDiagramMap_app f t e d k)] at hpq2
      exact (Pseudofunctor.ofPresheaf.objEquiv T).injective hpq2
    have hunitEN : ∀ x, x ≅ eN_inv.obj (eN_hom.obj x) := fun x =>
      { hom := ((e n).unit.hom.as.app ⟨T⟩).toNatTrans.app x
        inv := ((e n).unit.inv.as.app ⟨T⟩).toNatTrans.app x
        hom_inv_id := congrArg (fun η => η.toNatTrans.app x)
          (congrArg (fun m => m.as.app ⟨T⟩) (e n).unit.hom_inv_id)
        inv_hom_id := congrArg (fun η => η.toNatTrans.app x)
          (congrArg (fun m => m.as.app ⟨T⟩) (e n).unit.inv_hom_id) }
    have hunitDK : ∀ x, x ≅ dK_inv.obj (dK_hom.obj x) := fun x =>
      { hom := ((d k).unit.hom.as.app ⟨T⟩).toNatTrans.app x
        inv := ((d k).unit.inv.as.app ⟨T⟩).toNatTrans.app x
        hom_inv_id := congrArg (fun η => η.toNatTrans.app x)
          (congrArg (fun m => m.as.app ⟨T⟩) (d k).unit.hom_inv_id)
        inv_hom_id := congrArg (fun η => η.toNatTrans.app x)
          (congrArg (fun m => m.as.app ⟨T⟩) (d k).unit.inv_hom_id) }
    let i1 := hunitEN _ ≪≫ eqToIso (congrArg eN_inv.obj h1) ≪≫ (hunitEN _).symm
    let i2 := hunitDK _ ≪≫ eqToIso (congrArg dK_inv.obj h2) ≪≫ (hunitDK _).symm
    let m : liftF.obj (eK_inv.obj ⟨⟨p⟩⟩) ⟶ liftF.obj (eK_inv.obj ⟨⟨q⟩⟩) :=
      { fst := i1.hom
        snd := i2.hom
        w := by
          have hdN_inj : ∀ {u v : ((relativeCechDiagram.{u, v, w, w + 1} (𝟙 G) t).obj ⟨n⟩).obj ⟨T⟩}
              (m₁ m₂ : u ⟶ v), m₁ = m₂ := by
            intro u v m₁ m₂
            have : dN_hom.Faithful :=
              ⟨fun {x y} f₁ f₂ _ => by
                have hf := congrArg dN_inv.map (show dN_hom.map f₁ = dN_hom.map f₂ from Subsingleton.elim _ _)
                let h1 : x ≅ dN_inv.obj (dN_hom.obj x) :=
                  { hom := ((d n).unit.hom.as.app ⟨T⟩).toNatTrans.app x
                    inv := ((d n).unit.inv.as.app ⟨T⟩).toNatTrans.app x
                    hom_inv_id := congrArg (fun η => η.toNatTrans.app x)
                      (congrArg (fun m => m.as.app ⟨T⟩) (d n).unit.hom_inv_id)
                    inv_hom_id := congrArg (fun η => η.toNatTrans.app x)
                      (congrArg (fun m => m.as.app ⟨T⟩) (d n).unit.inv_hom_id) }
                let h2 : y ≅ dN_inv.obj (dN_hom.obj y) :=
                  { hom := ((d n).unit.hom.as.app ⟨T⟩).toNatTrans.app y
                    inv := ((d n).unit.inv.as.app ⟨T⟩).toNatTrans.app y
                    hom_inv_id := congrArg (fun η => η.toNatTrans.app y)
                      (congrArg (fun m => m.as.app ⟨T⟩) (d n).unit.hom_inv_id)
                    inv_hom_id := congrArg (fun η => η.toNatTrans.app y)
                      (congrArg (fun m => m.as.app ⟨T⟩) (d n).unit.inv_hom_id) }
                have hn1 : f₁ ≫ h2.hom = h1.hom ≫ dN_inv.map (dN_hom.map f₁) :=
                  ((d n).unit.hom.as.app ⟨T⟩).toNatTrans.naturality f₁
                have hn2 : f₂ ≫ h2.hom = h1.hom ≫ dN_inv.map (dN_hom.map f₂) :=
                  ((d n).unit.hom.as.app ⟨T⟩).toNatTrans.naturality f₂
                have hcomp : f₁ ≫ h2.hom = f₂ ≫ h2.hom := by
                  calc f₁ ≫ h2.hom
                      = h1.hom ≫ dN_inv.map (dN_hom.map f₁) := hn1
                    _ = h1.hom ≫ dN_inv.map (dN_hom.map f₂) := congrArg (fun k => h1.hom ≫ k) hf
                    _ = f₂ ≫ h2.hom := hn2.symm
                have := congrArg (· ≫ h2.inv) hcomp
                simpa [Category.assoc, h2.hom_inv_id] using this⟩
            exact dN_hom.map_injective (Subsingleton.elim _ _)
          exact hdN_inj _ _ }
    have hm := liftF.preimage m
    exact Pseudofunctor.ofPresheaf.eq_of_hom
      ((hunitK ⟨⟨p⟩⟩).inv ≫ eK_hom.map hm ≫ (hunitK ⟨⟨q⟩⟩).hom)
  · intro a b hab
    let xN := eN_inv.obj ⟨⟨a⟩⟩
    let yK := dK_inv.obj ⟨⟨b⟩⟩
    have hxy : Nonempty (((relativeCechLevelMap.{u, v, w, w + 1} J f t).app ⟨T⟩).toFunctor.obj xN ≅
        ((relativeCechReindex.{u, v, w, w + 1} r (𝟙 G) t).app ⟨T⟩).toFunctor.obj yK) :=
      h_eq_of_dN (by
        have hab' : (g.app n).hom.app T a = (E.map φ).hom.app T b := hab
        rw [show (g.app n).hom = homOfStrongTrans ((e n).inv ≫ relativeCechLevelMap.{u, v, w, w + 1} J f t ≫ (d n).hom) from
          congrArg InducedCategory.Hom.hom (relativeCechDiagramMap_app f t e d n)] at hab'
        exact hab')
    obtain ⟨ixy⟩ := hxy
    let obj : CategoricalPullback
        ((relativeCechLevelMap.{u, v, w, w + 1} J f t).app ⟨T⟩).toFunctor
        ((relativeCechReindex.{u, v, w, w + 1} r (𝟙 G) t).app ⟨T⟩).toFunctor :=
      { fst := xN, snd := yK, iso := ixy }
    let xK := liftF.objPreimage obj
    let ixK : liftF.obj xK ≅ obj := liftF.objObjPreimageIso obj
    refine ⟨Pseudofunctor.ofPresheaf.objEquiv T (eK_hom.obj xK), ?_, ?_⟩
    · have hcounit : eK_inv.obj (eK_hom.obj xK) ≅ xK :=
        { hom := ((e k).unit.inv.as.app ⟨T⟩).toNatTrans.app xK
          inv := ((e k).unit.hom.as.app ⟨T⟩).toNatTrans.app xK
          hom_inv_id := congrArg (fun η => η.toNatTrans.app xK)
            (congrArg (fun m => m.as.app ⟨T⟩) (e k).unit.inv_hom_id)
          inv_hom_id := congrArg (fun η => η.toNatTrans.app xK)
            (congrArg (fun m => m.as.app ⟨T⟩) (e k).unit.hom_inv_id) }
      exact Pseudofunctor.ofPresheaf.eq_of_hom
        (eN_hom.map (((relativeCechReindex.{u, v, w, w + 1} r f t).app ⟨T⟩).toFunctor.map hcounit.hom ≫
          ixK.hom.fst) ≫ ((e n).counit.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨a⟩⟩)
    · have hcounit : eK_inv.obj (eK_hom.obj xK) ≅ xK :=
        { hom := ((e k).unit.inv.as.app ⟨T⟩).toNatTrans.app xK
          inv := ((e k).unit.hom.as.app ⟨T⟩).toNatTrans.app xK
          hom_inv_id := congrArg (fun η => η.toNatTrans.app xK)
            (congrArg (fun m => m.as.app ⟨T⟩) (e k).unit.inv_hom_id)
          inv_hom_id := congrArg (fun η => η.toNatTrans.app xK)
            (congrArg (fun m => m.as.app ⟨T⟩) (e k).unit.hom_inv_id) }
      change ((relativeCechDiagramMap f t e d).app k).hom.app T
        (Pseudofunctor.ofPresheaf.objEquiv T (eK_hom.obj xK)) = b
      rw [relativeCechDiagramMap_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom
        (dK_hom.map (((relativeCechLevelMap.{u, v, w, w + 1} I f t).app ⟨T⟩).toFunctor.map hcounit.hom ≫
          ixK.hom.snd) ≫ ((d k).counit.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨b⟩⟩)

end HodgeAtoms.Stack
