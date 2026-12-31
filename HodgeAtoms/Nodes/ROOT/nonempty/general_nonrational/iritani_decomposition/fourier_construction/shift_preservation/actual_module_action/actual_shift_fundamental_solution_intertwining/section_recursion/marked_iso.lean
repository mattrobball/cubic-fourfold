module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_product.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotangent_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_differential
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

local notation "Torus" => T(ℂ,1)
local notation "SpecC" => Spec (CommRingCat.of ℂ)
open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory

/-- The marked cotangent maps identify the selected bundle with the pullback
of the ambient module, for any common realization of the target differentials. -/
def HasMarkedCotangentIso {Y F : Scheme.{0}} {G M : StackInGroupoids.{0}}
    (hG : IsDeligneMumford G) (hM : IsDeligneMumford M)
    (f : Fin 2 → StackInGroupoids.Hom M (schemeStack Y))
    (w : StackInGroupoids.Hom (schemeStack F) G) (inc : StackInGroupoids.Hom G M)
    (i : Fin 2 → (F ⟶ Y)) (hi : ∀ m, w.vcomp (inc.vcomp (f m)) = schemeStackMap (i m))
    (Ω : Y.Modules) (K : F.Modules) (l : ∀ m, K ⟶ (Scheme.Modules.pullback (i m)).obj Ω)
    (A : DifferentialStackModules (schemeStack Y)) (B : DifferentialStackModules M)
    (df : ∀ m, (dmModulePullback (f m) (schemeStack_isDeligneMumford Y) hM).obj A ⟶ B) : Prop :=
    let hY := schemeStack_isDeligneMumford Y
    let hD := schemeStack_isDeligneMumford F
    ∀ ξ : A ≅ (normalChartEtaleModule Y).obj Ω,
    let H := dmModulePullback w hG hD
    let Z := normalChartEtaleModule F
    let ρ := fun m => ((dmModulePullbackComp w (inc.vcomp (f m)) hD hG hY).app A ≪≫
      (dmModulePullbackCongr hY hD (hi m)).app A).inv
    let δ := fun m => H.map ((dmModulePullbackComp inc (f m) hG hM hY).inv.app A ≫
          (dmModulePullback inc hM hG).map (df m))
    let U := fun m => (Scheme.Modules.pullback (i m)).obj Ω
    let J : ∀ m, (dmModulePullback (schemeStackMap (i m)) hY hD).obj A ≅ Z.obj (U m) :=
      fun m => (dmModulePullback (schemeStackMap (i m)) hY hD).mapIso ξ ≪≫
      ((bigJFixed_pullback_comparison (i m)).app Ω).symm
    let d : ∀ m, (dmModulePullback (schemeStackMap (i m)) hY hD).obj A ⟶
        H.obj ((dmModulePullback inc hM hG).obj B) := fun m => ρ m ≫ δ m
    let b := fun m => Z.map (l m) ≫ (J m).inv ≫ d m
    IsIso (∑ m : Fin 2, b m)

theorem HasMarkedCotangentIso.out {Y F : Scheme.{0}} {G M : StackInGroupoids.{0}}
    (hG : IsDeligneMumford G) (hM : IsDeligneMumford M)
    (f : Fin 2 → StackInGroupoids.Hom M (schemeStack Y))
    (w : StackInGroupoids.Hom (schemeStack F) G) (inc : StackInGroupoids.Hom G M)
    (i : Fin 2 → (F ⟶ Y)) (hi : ∀ m, w.vcomp (inc.vcomp (f m)) = schemeStackMap (i m))
    (Ω : Y.Modules) (K : F.Modules) (l : ∀ m, K ⟶ (Scheme.Modules.pullback (i m)).obj Ω)
    (A : DifferentialStackModules (schemeStack Y)) (B : DifferentialStackModules M)
    (df : ∀ m, (dmModulePullback (f m) (schemeStack_isDeligneMumford Y) hM).obj A ⟶ B)
    (h : HasMarkedCotangentIso hG hM f w inc i hi Ω K l A B df) :
    let hY := schemeStack_isDeligneMumford Y
    let hD := schemeStack_isDeligneMumford F
    ∀ ξ : A ≅ (normalChartEtaleModule Y).obj Ω,
    let H := dmModulePullback w hG hD
    let Z := normalChartEtaleModule F
    let ρ := fun m => ((dmModulePullbackComp w (inc.vcomp (f m)) hD hG hY).app A ≪≫
      (dmModulePullbackCongr hY hD (hi m)).app A).inv
    let δ := fun m => H.map ((dmModulePullbackComp inc (f m) hG hM hY).inv.app A ≫
          (dmModulePullback inc hM hG).map (df m))
    let U := fun m => (Scheme.Modules.pullback (i m)).obj Ω
    let J : ∀ m, (dmModulePullback (schemeStackMap (i m)) hY hD).obj A ≅ Z.obj (U m) :=
      fun m => (dmModulePullback (schemeStackMap (i m)) hY hD).mapIso ξ ≪≫
      ((bigJFixed_pullback_comparison (i m)).app Ω).symm
    let d : ∀ m, (dmModulePullback (schemeStackMap (i m)) hY hD).obj A ⟶
        H.obj ((dmModulePullback inc hM hG).obj B) := fun m => ρ m ≫ δ m
    let b := fun m => Z.map (l m) ≫ (J m).inv ≫ d m
    IsIso (∑ m : Fin 2, b m) := h

theorem HasMarkedCotangentIso.intro {Y F : Scheme.{0}} {G M : StackInGroupoids.{0}}
    (hG : IsDeligneMumford G) (hM : IsDeligneMumford M)
    (f : Fin 2 → StackInGroupoids.Hom M (schemeStack Y))
    (w : StackInGroupoids.Hom (schemeStack F) G) (inc : StackInGroupoids.Hom G M)
    (i : Fin 2 → (F ⟶ Y)) (hi : ∀ m, w.vcomp (inc.vcomp (f m)) = schemeStackMap (i m))
    (Ω : Y.Modules) (K : F.Modules) (l : ∀ m, K ⟶ (Scheme.Modules.pullback (i m)).obj Ω)
    (A : DifferentialStackModules (schemeStack Y)) (B : DifferentialStackModules M)
    (df : ∀ m, (dmModulePullback (f m) (schemeStack_isDeligneMumford Y) hM).obj A ⟶ B)
    (h :
    let hY := schemeStack_isDeligneMumford Y
    let hD := schemeStack_isDeligneMumford F
    ∀ ξ : A ≅ (normalChartEtaleModule Y).obj Ω,
    let H := dmModulePullback w hG hD
    let Z := normalChartEtaleModule F
    let ρ := fun m => ((dmModulePullbackComp w (inc.vcomp (f m)) hD hG hY).app A ≪≫
      (dmModulePullbackCongr hY hD (hi m)).app A).inv
    let δ := fun m => H.map ((dmModulePullbackComp inc (f m) hG hM hY).inv.app A ≫
          (dmModulePullback inc hM hG).map (df m))
    let U := fun m => (Scheme.Modules.pullback (i m)).obj Ω
    let J : ∀ m, (dmModulePullback (schemeStackMap (i m)) hY hD).obj A ≅ Z.obj (U m) :=
      fun m => (dmModulePullback (schemeStackMap (i m)) hY hD).mapIso ξ ≪≫
      ((bigJFixed_pullback_comparison (i m)).app Ω).symm
    let d : ∀ m, (dmModulePullback (schemeStackMap (i m)) hY hD).obj A ⟶
        H.obj ((dmModulePullback inc hM hG).obj B) := fun m => ρ m ≫ δ m
    let b := fun m => Z.map (l m) ≫ (J m).inv ≫ d m
    IsIso (∑ m : Fin 2, b m)) :
    HasMarkedCotangentIso hG hM f w inc i hi Ω K l A B df := h

end HodgeAtoms
