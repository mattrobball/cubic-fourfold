module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_fix.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
open MonoidalCategory CartesianMonoidalCategory Opposite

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


/-- After restriction along any homomorphism of groups, every test point of the source of a
morphism equivariant for the trivial action maps to a fixed point. -/
theorem bigJFixed_equivariant_fix {Y F : SmoothProjectiveComplexVariety}
    [ModObj (T₀).X Y.over] {i : F.over ⟶ Y.over}
    (hi : letI : ModObj (T₀).X F.over := ModObj.trivialAction (T₀).X F.over
      IsModHom (T₀).X i) (G : Grp (Over SpecC)) (ρ : G ⟶ T₀) :
    letI : ModObj G.X Y.over := Mod.scalarRestriction ρ.hom.hom Y.over
    ∀ {V : Over SpecC} (l : V ⟶ G.X) (x : V ⟶ F.over), l • (x ≫ i) = x ≫ i := by
  let _ : ModObj (T₀).X F.over := ModObj.trivialAction _ _
  have _ : IsModHom (T₀).X i := hi
  let _ : ModObj G.X Y.over := Mod.scalarRestriction ρ.hom.hom Y.over
  intro V l x
  have h : (l ≫ ρ.hom.hom) • x = x := by
    rw [CategoryTheory.Hom.smul_def]
    exact lift_snd _ _
  have hl : CartesianMonoidalCategory.lift l (x ≫ i) ≫
      MonoidalLeftActionStruct.actionHomLeft ρ.hom.hom Y.over =
      CartesianMonoidalCategory.lift (l ≫ ρ.hom.hom) (x ≫ i) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonoidalLeftActionStruct.actionHomLeft]
  calc
    _ = (l ≫ ρ.hom.hom) • (x ≫ i) := by
      rw [CategoryTheory.Hom.smul_def, CategoryTheory.Hom.smul_def,
        Mod.scalarRestriction_smul, ← Category.assoc, hl]
    _ = _ := by rw [← IsModHom.map_smul, h]

/-- The lifted action on the target fixes every point valued in the source of a morphism whose
normal bundle has a weight decomposition, on every test scheme. -/
theorem bigJFixed_series_fix {Y F : SmoothProjectiveComplexVariety}
    [ModObj (T₀).X Y.over] {i : F.over ⟶ Y.over}
    {W : Finset ℤ} {V : W → FiniteLocallyFreeSheaf F.scheme}
    (hi : IsNormalWeightDecomposition Y F i W V) :
    letI : ModObj (Torus).X Y.over := liftedTorusModObj Y.over
    let M : StackOver SpecC := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let a := (schemeTargetAction Torus Y.over).choose
    ∀ (B : Scheme.{0}) (y : (groupSchemeActionProduct (Torus).X M).X.toSchPseudofunctor.obj ⟨op B⟩)
      (f : B ⟶ F.scheme), y.snd.down.as = f ≫ i.left →
      ((a.smul.app ⟨op B⟩).toFunctor.obj y).down.as = y.snd.down.as := by
  rw [liftedTorusModObj_def]
  let : ModObj (Torus).X Y.over := Mod.scalarRestriction (chr ≫ cochr).hom.hom Y.over
  refine fun B y f e => ?_
  have h : y.fst.down.as ≫ (Torus).X.hom = y.snd.down.as ≫ Y.structureMap :=
    Discrete.eq_of_hom y.iso.hom
  let x : Over.mk (f ≫ F.structureMap) ⟶ F.over := Over.homMk f rfl
  let g : Over.mk (f ≫ F.structureMap) ⟶ (Torus).X := Over.homMk y.fst.down.as (by
    rw [h, e, Category.assoc]
    exact congrArg (f ≫ ·) i.w)
  exact ((schemeTargetAction Torus Y.over).choose_spec B y g (x ≫ i) rfl e).trans
    ((congrArg Over.Hom.left (bigJFixed_equivariant_fix (bigJFixed_normal_equivariant hi) Torus (chr ≫ cochr) g x)).trans e.symm)

end HodgeAtoms.Stack
