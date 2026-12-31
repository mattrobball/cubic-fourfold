module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_split.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_iso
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
open Limits
/-- A marked isomorphism transports simultaneous eigenvector tests. -/
theorem markedIsoEigenComparison {Y F : Scheme.{0}} {G M : StackInGroupoids.{0}}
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
    ∀ (L : K ⟶ K)
      (Φ : ∀ m, (Scheme.Modules.pullback (i m)).obj Ω ⟶ (Scheme.Modules.pullback (i m)).obj Ω),
    (∀ m, L ≫ l m ≫ Φ m = l m) →
    ∀ ξ : A ≅ (normalChartEtaleModule Y).obj Ω,
    let H := dmModulePullback w hG hD
    let Z := normalChartEtaleModule F
    let ρ := fun m => ((dmModulePullbackComp w (inc.vcomp (f m)) hD hG hY).app A ≪≫
      (dmModulePullbackCongr hY hD (hi m)).app A).inv
    let δ := fun m => H.map ((dmModulePullbackComp inc (f m) hG hM hY).inv.app A ≫
          (dmModulePullback inc hM hG).map (df m))
    ∀ α : H.obj ((dmModulePullback inc hM hG).obj B) ⟶ H.obj ((dmModulePullback inc hM hG).obj B),
    fixedEvaluationEigenTests i Ω A Φ _ (fun m => ρ m ≫ δ m) ξ α →
    ∃ e : H.obj ((dmModulePullback inc hM hG).obj B) ≅ Z.obj K,
      α ≫ e.hom = e.hom ≫ Z.map L := by
  intro hY hD L Φ hl ξ H Z ρ δ α hα
  exact fixedEvaluationSumIso i Ω A Φ _ (fun m => ρ m ≫ δ m) ξ α hα K L l hl
    (HasMarkedCotangentIso.out hG hM f w inc i hi Ω K l A B df h ξ)

/-- The two evaluation differentials determine the action on the moving
summand when their selected cotangent arrows give a common isomorphism. -/
theorem fixedMarkedSplitChart (Y : SmoothProjectiveComplexVariety)
    [ModObj (Torus).X Y.over]
    (M : StackOver SpecC) (hM : IsDeligneMumford M.X)
    (act : DmStackGroupAction (G := (Torus).X) M.X M.toBase)
    (hGX : IsDeligneMumford (groupSchemeActionProduct (Torus).X M).X)
    (f : Fin 2 → StackInGroupoids.Hom M.X (schemeStack Y.scheme))
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (D : SmoothProjectiveComplexVariety)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (V : D.scheme.Modules) (L : V ⟶ V)
    (s : 𝟙_ (Over SpecC) ⟶ (Torus).X)
    (i : Fin 2 → (D.over ⟶ Y.over)) :
    let G := (Torus).X
    let P : StackOver G.left := ⟨(groupSchemeActionProduct G M).X, actFst (G := G) M.toBase⟩
    let p : StackInGroupoids.Hom P.X M.X := groupSchemeActionProjectionPseudofunctor G M
    (∀ m, ∃ v : StackInGroupoids.Hom P.X (schemeStack (G ⊗ Y.over).left),
      v.vcomp (schemeStackMap (fst G Y.over).left) = P.toBase ∧
      p.vcomp (f m) = v.vcomp (schemeStackMap (snd G Y.over).left) ∧
      act.smul.vcomp (f m) = v.vcomp (schemeStackMap γ[G, Y.over].left)) →
    let u := (toUnit Y.over ≫ s) • (𝟙 Y.over)
    letI : Y.scheme.Over SpecC := ⟨Y.structureMap⟩
    letI : u.left.IsOver SpecC := ⟨u.w⟩
    ∀ (inc : StackOver.Hom (OnBase F) M)
      (hi : ∀ m, w.left.vcomp (inc.left.vcomp (f m)) = schemeStackMap (i m).left)
      (ca : ∀ m, (i m).left = (i m).left ≫ u.left),
    let hS := schemeStack_isDeligneMumford SpecC
    let hY := schemeStack_isDeligneMumford Y.scheme
    let hD := schemeStack_isDeligneMumford D.scheme
    let y := schemeStackMap Y.structureMap
    let A := dmBaseDifferentials hY y
    let B := dmBaseDifferentials hM M.toBase
    ∀ df : ∀ m, (dmModulePullback (f m) hY hM).obj A ⟶ B,
      (∀ m, DmRelativeDifferentialOnSections hS hY hS hM y M.toBase (f m) (df m)) →
    let Ω := Y.scheme.relativeDifferentials ℂ
    let Φ := fun m => (Scheme.Modules.pullbackCongr (ca m)).hom.app Ω ≫
      (Scheme.Modules.pullbackComp (i m).left u.left).inv.app Ω ≫
      (Scheme.Modules.pullback (i m).left).map (cotangentMap ℂ u.left)
    ∀ (l : ∀ m, V ⟶ (Scheme.Modules.pullback (i m).left).obj Ω),
      (∀ m, L ≫ l m ≫ Φ m = l m) →
      HasMarkedCotangentIso hF.1 hM f w.left inc.left (fun m => (i m).left) hi Ω
        V l A B df →
      bigJFixedActionComparison F hF M hM act hGX inc D w V L s := by
  intro G P p hv u
  let : Y.scheme.Over SpecC := ⟨Y.structureMap⟩
  let : u.left.IsOver SpecC := ⟨u.w⟩
  intro inc hi ca hS hY hD y A B df hdf Ω Φ l hl hIso
  refine fixedStableEvaluationComparison Y 2 M hM act hGX f F hF D w V
    L s i hv inc hi ca df hdf ?_
  exact markedIsoEigenComparison hF.1 hM f w.left inc.left (fun m => (i m).left)
    hi Ω V l A B df hIso L Φ hl

end HodgeAtoms
