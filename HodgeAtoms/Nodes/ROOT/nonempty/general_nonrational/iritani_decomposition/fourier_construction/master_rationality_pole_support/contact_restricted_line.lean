module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_quotient_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.restrict_group

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open Scheme.Modules CartesianMonoidalCategory

/-- On the coordinate torus quotient, the transition along a change of section
is induced by the original linearization pulled back along the group morphism. -/
abbrev ContactTargetChart {G : Grp (Over S)} (f : T ⟶ G)
    (X : Over S) [act : ModObj G.X X]
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S G.X inferInstance X.left X.hom act L.obj) :=
    letI : ModObj G.X (Over.mk X.hom) := act
    letI : ModObj (T).X X := Mod.scalarRestriction f.hom.hom X
    let k := (Over.forget S).map (f.hom.hom ▷ Over.mk X.hom)
    let a := (Over.forget S).map (ModObj.smul (M := G.X) (X := Over.mk X.hom))
    let q := (Over.forget S).map (snd G.X (Over.mk X.hom))
    letI : ModObj (T).X (Over.mk X.hom) := Mod.scalarRestriction f.hom.hom (Over.mk X.hom)
    let Z := schemeActionEquivariantChowStack T X (𝟙 T)
    let Q := stackActionQuotient T Z.stack Z.action
    let P := stackActionQuotientSlicePresentation T Z.stack Z.action
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let χ := (actionQuotientUnderlyingTestMarking T Z.stack Z.action).val
    let rep := schemeActionEquivariantChowStack_stack_val T X (𝟙 T)
    let Sec := fun x : Q.X.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace T).obj (R.obj x)).X // s ≫ (torsorTotalProjection T).app (R.obj x) = 𝟙 _}
    let ev := fun x (s : Sec x) =>
      let U := (R.obj x).base
      let y := coherentEquivariantMap_at T Z.action ((torsorTotalSpace T).obj (R.obj x))
        U s.val (W.obj x).fiber
      let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) => K.obj ⟨op U⟩) rep
      (show U ⟶ X from ((eqToHom h).toFunctor.obj y).down.as)
    fun B : StackFiniteLocallyFreeModule Q.X =>
      ∃ lin' : CoherentLinearizationGeneral (G := (T).X) X.hom L.obj,
        (∃ (ha : (Over.forget S).map (ModObj.smul (M := (T).X) (X := Over.mk X.hom)) = k ≫ a)
           (hq : (Over.forget S).map (snd (T).X (Over.mk X.hom)) = k ≫ q),
          lin'.pullbackIso = (pullbackCongr ha).app L.obj ≪≫
            (pullbackComp k a).symm.app L.obj ≪≫ (pullback k).mapIso lin.pullbackIso ≪≫
            (pullbackComp k q).app L.obj ≪≫ (pullbackCongr hq).symm.app L.obj) ∧
        ContactTorsorLine (Q := Q.X) T X L lin' R χ ev B

/-- Restrict a target linearization and descend it with its change-of-section formula. -/
theorem contact_restricted_line {G : Grp (Over S)} (f : T ⟶ G)
    (X : Over S) [act : ModObj G.X X]
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S G.X inferInstance X.left X.hom act L.obj) :
    letI : ModObj (T).X X := Mod.scalarRestriction f.hom.hom X
    let Z := schemeActionEquivariantChowStack T X (𝟙 T)
    ∃ B : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X,
      (∀ x t, (B.pullback x).rank t = 1) ∧ ContactTargetChart f X L lin B := by
  let _ : ModObj G.X (Over.mk X.hom) := act
  let _ : ModObj (T).X X := Mod.scalarRestriction f.hom.hom X
  let k := (Over.forget S).map (f.hom.hom ▷ Over.mk X.hom)
  let a := (Over.forget S).map (ModObj.smul (M := G.X) (X := Over.mk X.hom))
  let q := (Over.forget S).map (snd G.X (Over.mk X.hom))
  obtain ⟨lin', hlin⟩ := CoherentLinearizationGeneral.exists_restrictGroup f.hom.hom X.hom lin
  obtain ⟨B, hr, hb⟩ := contact_quotient_divisor X L lin'
  refine ⟨B, hr, lin', ?_, hb⟩
  apply hlin (fun u v e => ∃ (ha : u = k ≫ a) (hq : v = k ≫ q),
    e = (pullbackCongr ha).app L.obj ≪≫
      (pullbackComp k a).symm.app L.obj ≪≫ (pullback k).mapIso lin.pullbackIso ≪≫
      (pullbackComp k q).app L.obj ≪≫ (pullbackCongr hq).symm.app L.obj)
  refine ⟨rfl, rfl, ?_⟩
  ext1
  simp [pullbackCongr, k, a, q]

end HodgeAtoms
