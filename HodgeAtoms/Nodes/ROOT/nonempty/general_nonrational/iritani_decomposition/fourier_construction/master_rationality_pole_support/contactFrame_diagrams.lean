module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test

import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_through_chi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_hm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_normalize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_transfer

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped Bicategory Pseudofunctor.StrongTrans MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

attribute [local irreducible] stackActionQuotientSlicePresentation
theorem contactFrame_diagrams {Q QZ : StackInGroupoids.{0}}
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (L : InvertibleSheaf X.over.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.over.left X.over.hom act
      L.obj) :
    let a₀ := act
    let lifted : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    let α := stableMapChowEvaluation X T hT (n+1) β (𝟙 T) (Fin.last n)
    ∀ (W : Q.toSchPseudofunctor.CoGrothendieck ⥤ StackActionQuotientTotal T X₀.action)
      (WZ : QZ.toSchPseudofunctor.CoGrothendieck ⥤ StackActionQuotientTotal T Z.action),
    let R₀ := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let R := WZ ⋙ Pseudofunctor.CoGrothendieck.forget _
    ∀ (χ₀ : R₀ ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor)
      (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget QZ.toSchPseudofunctor)
      (_ : ∀ w, ∃ h, χ₀.hom.app w = eqToHom h)
      (_ : ∀ w, ∃ h, χ.hom.app w = eqToHom h)
      (ψ : StackInGroupoids.Hom Q QZ),
    let F := Pseudofunctor.CoGrothendieck.map ψ
    ∀ (e : F ⋙ WZ ≅ W ⋙ stackActionQuotientTotalMap T α)
      (i : F ⋙ R ≅ R₀) (_ : ∀ w, i.hom.app w = (e.hom.app w).base)
      (_ : ∀ w, ∃ h, (e.hom.app w).base.base = eqToHom h)
      (rep : Z.stack.val = Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
      (B : StackFiniteLocallyFreeModule QZ),
    let Sec := fun x : QZ.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace T).obj (R.obj x)).X //
      s ≫ (torsorTotalProjection T).app (R.obj x) = 𝟙 _}
    let ev := fun x (s : Sec x) =>
      let U := (R.obj x).base
      let y := coherentEquivariantMap_at T Z.action ((torsorTotalSpace T).obj (R.obj x))
        U s.val (WZ.obj x).fiber
      let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) => K.obj ⟨op U⟩) rep
      (show U ⟶ X.over from ((eqToHom h).toFunctor.obj y).down.as)
    letI : ModObj (T₀).X (Over.mk X.over.hom) := act
    let k := (Over.forget S).map (contactTorusTransport.hom.hom ▷ Over.mk X.over.hom)
    let x := (ModObj.smul (M := (T₀).X) (X := X.over)).left
    let z' := (CartesianMonoidalCategory.snd (T₀).X X.over).left
    let x' := (ModObj.smul (M := (T).X) (X := X.over)).left
    let z'' := (CartesianMonoidalCategory.snd (T).X X.over).left
    letI : ModObj (T).X (Over.mk X.over.hom) := lifted
    (∃ lin' : @CoherentLinearizationGeneral S (T).X inferInstance X.over.left X.over.hom lifted L.obj,
      (∃ (hx : x' = k ≫ x) (hz : z'' = k ≫ z'), lin'.pullbackIso = (pullbackCongr hx).app L.obj ≪≫ (pullbackComp k x).symm.app L.obj ≪≫
      (pullback k).mapIso lin.pullbackIso ≪≫ (pullbackComp k z').app L.obj ≪≫
      (pullbackCongr hz).symm.app L.obj) ∧
      ContactTorsorLine (Q := QZ) T X.over L lin' R χ ev B) →
    ∀ y : Q.toSchPseudofunctor.CoGrothendieck,
      let v := W.obj y
      ∀ (r : v.base.base ⟶ ((torsorTotalSpace T).obj v.base).X), r ≫ v.base.fiber.π = 𝟙 _ →
      let z := coherentEquivariantMap_at T X₀.action ((torsorTotalSpace T).obj v.base)
        v.base.base r v.fiber
      ∀ (P : PointedPrestableFamily y.base (n+1)) (f : P.total ⟶ X.over.left),
        HEq P z.obj.of.obj.curve →
        HEq f (z.obj.of.obj.map ≫ Limits.pullback.fst X.over.hom v.base.base.hom) →
        ∀ (Ω : P.total.Opens) (s : y.base ⟶ Ω.toScheme), s ≫ Ω.ι = P.marking (Fin.last n) →
      let N := stackFiniteLocallyFree_pullback ψ B

  ∃ (hx : x' = k ≫ x) (hz : z'' = k ≫ z')
    (d : (pullback s).obj ((pullback (Ω.ι ≫ f)).obj L.obj) ≅ (N.pullback y).obj),
    let j := (pullbackCongr hx).app L.obj ≪≫ (pullbackComp k x).symm.app L.obj ≪≫
      (pullback k).mapIso lin.pullbackIso ≪≫ (pullbackComp k z').app L.obj ≪≫
      (pullbackCongr hz).symm.app L.obj
    ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
    ∀ (V : Scheme.{0}) (t : w.base ⟶ V) (p q : V ⟶ Ω.toScheme)
      (ha : t ≫ p = a.base ≫ s) (hb : t ≫ q = b.base ≫ s),
      (∃ (l m : (R₀.obj w).base ⟶ ((torsorTotalSpace T).obj (R₀.obj w)).X)
         (g : (R₀.obj w).base ⟶ (T).X),
        l ≫ (R₀.obj w).fiber.π = 𝟙 _ ∧ m ≫ (R₀.obj w).fiber.π = 𝟙 _ ∧
        l ≫ ((torsorTotalSpace T).map (R₀.map a)).hom = (R₀.map a).base ≫ r ∧
        m ≫ ((torsorTotalSpace T).map (R₀.map b)).hom = (R₀.map b).base ≫ r ∧
        g • m = l ∧
        ∃ (π : V ⟶ w.base) (u : V ⟶ ((T).X ⊗ X.over).left), t ≫ π = 𝟙 _ ∧
          u ≫ (CartesianMonoidalCategory.fst (T).X X.over).left = π ≫ χ₀.inv.app w ≫ g.left ∧
          u ≫ (ModObj.smul (M := (T).X) (X := X.over)).left = p ≫ Ω.ι ≫ f ∧
          u ≫ (CartesianMonoidalCategory.snd (T).X X.over).left = q ≫ Ω.ι ≫ f) →
      ∃ (u : V ⟶ ((T).X ⊗ X.over).left)
        (hp : u ≫ (ModObj.smul (M := (T).X) (X := X.over)).left = p ≫ Ω.ι ≫ f)
        (hq : u ≫ (CartesianMonoidalCategory.snd (T).X X.over).left = q ≫ Ω.ι ≫ f),
        (pullback a.base).map d.hom ≫ (contactTransIso N a).hom =
          (contactAlongMark s t ha hb (contactAlongMark (Ω.ι ≫ f) u hp hq j)).hom ≫
            (pullback b.base).map d.hom ≫ (contactTransIso N b).hom := by
  intro a₀ lifted hT X₀ Z α W WZ R₀ R χ₀ χ h₀ h₁ ψ F e i hi he rep B Sec ev k x z' x' z'' hB
  intro y v r hr z P f hP hf Ω s hs N
  have hχ := contactFrame_through_chi (Q := Q) (QZ := QZ) R₀ χ₀ R χ ψ i h₀ h₁
    (fun w => (e.hom.app w).base) hi he
  obtain ⟨_,ha⟩ := h₀ y
  refine Exists.elim (contactFrame_hm X n β rep v (WZ.obj (F.obj y))
    (e.app y) (i.hom.app y) (hi y) r hr) fun r' h => ?_
  refine Exists.elim h fun hr' hh => ?_
  have hrj := hh.1
  have hm := hh.2
  have hmark := contactFrame_normalize (Y := X.over) (V := v.base.base)
    (W := (R.obj (F.obj y)).base) (Fin.last n) z.obj (χ₀.app y)
    ha
    (χ.inv.app (F.obj y)) (i.hom.app y).base (hχ y) _ hm P f hP hf Ω s hs
  have ht := contactFrame_transfer (Q := Q) (QZ := QZ) X.over act L lin R₀ χ₀ R χ ev B hB ψ i hχ y r ⟨r',hr'⟩ hrj
    s (Ω.ι ≫ f) hmark
  exact ht

end HodgeAtoms
