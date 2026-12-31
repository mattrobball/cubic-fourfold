module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fix_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
open MonoidalCategory Opposite

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)


local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)


/-- The lifted stack action fixes points valued in the chosen fixed component
on every test scheme. -/
theorem bigJFixed_lifted_fix {Y F : SmoothProjectiveComplexVariety}
    [ModObj (T₀).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] {i : F.over ⟶ Y.over}
    (hi : IsTorusFixedComponent Y F i) :
    letI : ModObj (Torus).X Y.over := liftedTorusModObj Y.over
    let M : StackOver SpecC := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let a := (schemeTargetAction Torus Y.over).choose
    ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct (Torus).X M).X.toSchPseudofunctor.obj ⟨op V⟩)
      (f : V ⟶ F.scheme), y.snd.down.as = f ≫ i.left →
      ((a.smul.app ⟨op V⟩).toFunctor.obj y).down.as = y.snd.down.as := by
  rw [liftedTorusModObj_def]
  let : ModObj (Torus).X Y.over := Mod.scalarRestriction (chr ≫ cochr).hom.hom Y.over
  refine fun V y f e => ?_
  have h : y.fst.down.as ≫ (Torus).X.hom = y.snd.down.as ≫ Y.structureMap :=
    Discrete.eq_of_hom y.iso.hom
  let x : Over.mk (f ≫ F.structureMap) ⟶ F.over := Over.homMk f rfl
  let g : Over.mk (f ≫ F.structureMap) ⟶ (Torus).X := Over.homMk y.fst.down.as (by
    rw [h, e, Category.assoc]
    exact congrArg (f ≫ ·) i.w)
  exact ((schemeTargetAction Torus Y.over).choose_spec V y g (x ≫ i) rfl e).trans
    ((congrArg Over.Hom.left (bigJFixed_scalar_fix hi Torus (chr ≫ cochr) g x)).trans e.symm)

end HodgeAtoms.Stack
