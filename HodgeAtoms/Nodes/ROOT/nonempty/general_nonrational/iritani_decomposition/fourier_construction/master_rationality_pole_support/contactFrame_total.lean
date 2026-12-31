module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_chart.api
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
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

theorem contactFrame_total {Q QZ : StackInGroupoids.{0}}
    (X : Over S) [act : ModObj (T).X X] (L : InvertibleSheaf X.left)
    (lin' : @CoherentLinearizationGeneral S (T).X inferInstance X.left X.hom act L.obj)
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
    (hB : ContactTorsorLine (Q := QZ) T X L lin' R χ ev B) :
    letI : ModObj (T).X (Over.mk X.hom) := act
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
    ∃ d : (pullback s).obj ((pullback f).obj L.obj) ≅ (N.pullback y).obj,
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
          (contactAlongMark s t ha hb (contactAlongMark f u hp hq lin'.pullbackIso)).hom ≫
            (pullback b.base).map d.hom ≫ (contactTransIso N b).hom := by
  intro Sec ψ F N i hχ y r rZ hrj C s f hmark
  let _ : ModObj (T).X (Over.mk X.hom) := act
  obtain ⟨d,hd⟩ := contactFrame_chart T X L lin' R χ ev B hB (F.obj y) rZ s f hmark
  refine ⟨d,?_⟩
  intro w a b V t p q ha hb hc
  obtain ⟨l,m,g,hg₀⟩ := hc
  have hl := hg₀.1
  have hm := hg₀.2.1
  have ha' := hg₀.2.2.1
  have hb' := hg₀.2.2.2.1
  have hg := hg₀.2.2.2.2.1
  obtain ⟨π,u,hu₀⟩ := hg₀.2.2.2.2.2
  have ht := hu₀.1
  have hg' := hu₀.2.1
  have hp := hu₀.2.2.1
  have hq := hu₀.2.2.2
  have transferred := contactFrame_sections T (i.app w) (i.app y)
    (R₀.map a) (R₀.map b) (R.map (F.map a)) (R.map (F.map b))
    (i.hom.naturality a) (i.hom.naturality b) r rZ.val hrj l m g hl hm ha' hb' hg
  obtain ⟨l',m',hlm⟩ := transferred
  have hl' := hlm.1
  have hm' := hlm.2.1
  have hal := hlm.2.2.1
  have hbm := hlm.2.2.2.1
  have hgm := hlm.2.2.2.2
  let mZ : Sec (F.obj w) := ⟨m',hm'⟩
  have hu : t ≫ u = χ.inv.app (F.obj w) ≫
      (CartesianMonoidalCategory.lift ((i.hom.app w).base ≫ g) (ev (F.obj w) mZ)).left := by
    refine contactFrame_gauge T (χ₀.inv.app w) (χ.inv.app (F.obj w)) (i.hom.app w).base
      (hχ w) g (ev (F.obj w) mZ) π t u ht hg' ?_
    obtain ⟨_,et,_⟩ := (contactTorsorLine_iff T X L lin' R χ ev B).mp hB
    obtain ⟨heq,_⟩ := et (F.map b) mZ rZ hbm
    rw [hq, ← Category.assoc, hb, Category.assoc, ← hmark]
    exact heq
  refine ⟨u,hp,hq,?_⟩
  have h := hd (F.obj w) (F.map a) (F.map b) ⟨l',hl'⟩ mZ _ hal hbm hgm V t p q ha hb u hp hq hu
  rw [show contactTransIso N a = _ from contactFrame_trans_map ψ B a,
    show contactTransIso N b = _ from contactFrame_trans_map ψ B b]
  exact h

end HodgeAtoms
