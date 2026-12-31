module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_of_hd
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped Bicategory Pseudofunctor.StrongTrans MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

attribute [local irreducible] stackActionQuotientSlicePresentation

theorem contactFrame_transfer {Q QZ : StackInGroupoids.{0}}
    (X : Over S) (act : ModObj (T₀).X X)
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.left X.hom act
      L.obj)
    (R₀ : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice (T).X (Over.mk (𝟙 S))).CoGrothendieck)
    (χ₀ : R₀ ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor)
    (R : QZ.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice (T).X (Over.mk (𝟙 S))).CoGrothendieck)
    (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget QZ.toSchPseudofunctor)
    (ev : ∀ x : QZ.toSchPseudofunctor.CoGrothendieck,
      {s : (R.obj x).base ⟶ ((torsorTotalSpace T).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection T).app (R.obj x) = 𝟙 _} → ((R.obj x).base ⟶ X))
    (B : StackFiniteLocallyFreeModule QZ)
    :
    let a₀ := act
    let lifted : ModObj (T).X X := Mod.scalarRestriction contactTorusTransport.hom.hom X
    letI : ModObj (T₀).X (Over.mk X.hom) := act
    let k := (Over.forget S).map (contactTorusTransport.hom.hom ▷ Over.mk X.hom)
    let x := (ModObj.smul (M := (T₀).X) (X := X)).left
    let z' := (CartesianMonoidalCategory.snd (T₀).X X).left
    let x' := (ModObj.smul (M := (T).X) (X := X)).left
    let z'' := (CartesianMonoidalCategory.snd (T).X X).left
    letI : ModObj (T).X (Over.mk X.hom) := lifted
    (∃ lin' : @CoherentLinearizationGeneral S (T).X inferInstance X.left X.hom lifted L.obj,
      (∃ (hx : x' = k ≫ x) (hz : z'' = k ≫ z'), lin'.pullbackIso = (pullbackCongr hx).app L.obj ≪≫ (pullbackComp k x).symm.app L.obj ≪≫
      (pullback k).mapIso lin.pullbackIso ≪≫ (pullbackComp k z').app L.obj ≪≫
      (pullbackCongr hz).symm.app L.obj) ∧
      ContactTorsorLine (Q := QZ) T X L lin' R χ ev B) →
    let Sec := fun x : QZ.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace T).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection T).app (R.obj x) = 𝟙 _}
    ∀ ψ : StackInGroupoids.Hom Q QZ,
    let F := Pseudofunctor.CoGrothendieck.map ψ
    let N := stackFiniteLocallyFree_pullback ψ B
    ∀ (i : F ⋙ R ≅ R₀)
      (_ : ∀ w, χ.inv.app (F.obj w) ≫ (i.hom.app w).base.left = χ₀.inv.app w)
      (y : Q.toSchPseudofunctor.CoGrothendieck)
      (r : (R₀.obj y).base ⟶ ((torsorTotalSpace T).obj (R₀.obj y)).X)
      (rZ : Sec (F.obj y))
      (_ : rZ.val ≫ ((torsorTotalSpace T).map (i.hom.app y)).hom = (i.hom.app y).base ≫ r)
      {C : Scheme.{0}} (s : y.base ⟶ C) (f : C ⟶ X.left)
      (_ : χ.inv.app (F.obj y) ≫ (ev (F.obj y) rZ).left = s ≫ f),
  ∃ (hx : x' = k ≫ x) (hz : z'' = k ≫ z')
    (d : (pullback s).obj ((pullback (f)).obj L.obj) ≅ (N.pullback y).obj),
    let j := (pullbackCongr hx).app L.obj ≪≫ (pullbackComp k x).symm.app L.obj ≪≫
      (pullback k).mapIso lin.pullbackIso ≪≫ (pullbackComp k z').app L.obj ≪≫
      (pullbackCongr hz).symm.app L.obj
    ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
    ∀ (V : Scheme.{0}) (t : w.base ⟶ V) (p q : V ⟶ C)
      (ha : t ≫ p = a.base ≫ s) (hb : t ≫ q = b.base ≫ s),
      (∃ (l m : (R₀.obj w).base ⟶ ((torsorTotalSpace T).obj (R₀.obj w)).X)
         (g : (R₀.obj w).base ⟶ (T).X),
        l ≫ (R₀.obj w).fiber.π = 𝟙 _ ∧ m ≫ (R₀.obj w).fiber.π = 𝟙 _ ∧
        l ≫ ((torsorTotalSpace T).map (R₀.map a)).hom = (R₀.map a).base ≫ r ∧
        m ≫ ((torsorTotalSpace T).map (R₀.map b)).hom = (R₀.map b).base ≫ r ∧
        g • m = l ∧
        ∃ (π : V ⟶ w.base) (u : V ⟶ ((T).X ⊗ X).left), t ≫ π = 𝟙 _ ∧
          u ≫ (CartesianMonoidalCategory.fst (T).X X).left = π ≫ χ₀.inv.app w ≫ g.left ∧
          u ≫ (ModObj.smul (M := (T).X) (X := X)).left = p ≫ f ∧
          u ≫ (CartesianMonoidalCategory.snd (T).X X).left = q ≫ f) →
      ∃ (u : V ⟶ ((T).X ⊗ X).left)
        (hp : u ≫ (ModObj.smul (M := (T).X) (X := X)).left = p ≫ f)
        (hq : u ≫ (CartesianMonoidalCategory.snd (T).X X).left = q ≫ f),
        (pullback a.base).map d.hom ≫ (contactTransIso N a).hom =
          (contactAlongMark s t ha hb (contactAlongMark f u hp hq j)).hom ≫
            (pullback b.base).map d.hom ≫ (contactTransIso N b).hom := by
  intro a₀ lifted k x z' x' z'' hB Sec ψ F N i hχ y r rZ hrj C s f hmark
  let _ : ModObj (T₀).X (Over.mk X.hom) := act
  let _ : ModObj (T).X (Over.mk X.hom) := lifted
  obtain ⟨lin',⟨hx,hz,hiso⟩,hline⟩ := hB
  obtain ⟨d,hd⟩ := contactFrame_total (Q := Q) (QZ := QZ) (act := lifted) X L lin'
    R₀ χ₀ R χ ev B hline ψ i hχ y r rZ hrj s f hmark
  exact ⟨hx, hz, d, contactFrame_of_hd (act := lifted) X L lin' R₀ χ₀ N y r s f d hd _ hiso⟩

end HodgeAtoms
