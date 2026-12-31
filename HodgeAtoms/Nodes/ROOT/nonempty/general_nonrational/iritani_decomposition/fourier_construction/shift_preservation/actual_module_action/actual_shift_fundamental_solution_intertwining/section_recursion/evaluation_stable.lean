module
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.scheme_aut_fiberwise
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

/-- Eigenvector tests on the cotangent bundle at a family of evaluation
points, transported through one common comparison of sites. -/
def fixedEvaluationEigenTests {Y D : Scheme.{0}} {n : ℕ} (i : Fin n → (D ⟶ Y))
    (Ω : Y.Modules) (A : DifferentialStackModules (schemeStack Y))
    (Φ : ∀ m, (Scheme.Modules.pullback (i m)).obj Ω ⟶ (Scheme.Modules.pullback (i m)).obj Ω)
    (N : DifferentialStackModules (schemeStack D))
    (δ : ∀ m, (dmModulePullback (schemeStackMap (i m)) (schemeStack_isDeligneMumford Y)
        (schemeStack_isDeligneMumford D)).obj A ⟶ N)
    (E : A ≅ (normalChartEtaleModule Y).obj Ω) (α : N ⟶ N) : Prop :=
  ∀ (m : Fin n),
  let C := dmModulePullback (schemeStackMap (i m)) (schemeStack_isDeligneMumford Y)
        (schemeStack_isDeligneMumford D)
  let U := (Scheme.Modules.pullback (i m)).obj Ω
  let J : C.obj A ≅ (normalChartEtaleModule D).obj U :=
    C.mapIso E ≪≫ ((bigJFixed_pullback_comparison (i m)).app Ω).symm
  ∀ (K : D.Modules) (l : K ⟶ U) (τ : K ⟶ K), τ ≫ l ≫ Φ m = l →
    ((normalChartEtaleModule D).map l ≫ J.inv ≫ δ m) ≫ α =
      (normalChartEtaleModule D).map τ ≫ (normalChartEtaleModule D).map l ≫ J.inv ≫ δ m

/-- The differential of an automorphism on the scheme stack is an isomorphism
and is realized by the ordinary cotangent map. -/
theorem fixedEvaluationTranslation (Y : SmoothProjectiveComplexVariety)
    (t : Y.scheme ⟶ Y.scheme) (ht : t ≫ Y.structureMap = Y.structureMap) [IsIso t] :
    letI : Y.scheme.Over SpecC := ⟨Y.structureMap⟩
    letI : t.IsOver SpecC := ⟨ht⟩
    let hS := schemeStack_isDeligneMumford SpecC
    let hY := schemeStack_isDeligneMumford Y.scheme
    let y := schemeStackMap Y.structureMap
    let A := dmBaseDifferentials hY y
    let Ω := Y.scheme.relativeDifferentials ℂ
    let g := schemeStackMap t
    ∃ (d : (dmModulePullback g hY hY).obj A ≅ A)
      (E : A ≅ (normalChartEtaleModule Y.scheme).obj Ω),
      DmRelativeDifferentialOnSections hS hY hS hY y y g d.hom ∧
      d.hom ≫ E.hom = (dmModulePullback g hY hY).map E.hom ≫
        (bigJFixed_pullback_comparison t).inv.app Ω ≫
        (normalChartEtaleModule Y.scheme).map (cotangentMap ℂ t) := by
  let : Y.scheme.Over SpecC := ⟨Y.structureMap⟩
  let : t.IsOver SpecC := ⟨ht⟩
  intro hS hY y A Ω g
  let Y' : StackOver SpecC := ⟨schemeStack Y.scheme, y⟩
  let a : StackOver.Hom Y' Y' := Over.homMk (schemeStackMap t) (by
    change (schemeStackMap t).vcomp (schemeStackMap Y.structureMap) = _
    rw [← schemeStackMap_comp_eq, show t ≫ Y.structureMap = Y.structureMap from ht]
    rfl)
  refine (bigJFixed_cotangent_evaluation hY hY a
    (isFiberwiseEquiv_schemeStackMap_of_iso (asIso t))).elim ?_
  intro d hd
  refine (bigJFixed_scheme_differential Y t ht d hd).elim ?_
  intro E hE
  exact ⟨d, E, hd, hE⟩

/-- A single comparison on the target carries the differential of a
translation to all fixed evaluations simultaneously. -/
theorem fixedEvaluationSchemeFamily (Y D : SmoothProjectiveComplexVariety)
    (n : ℕ) (t : Y.scheme ⟶ Y.scheme) (ht : t ≫ Y.structureMap = Y.structureMap) [IsIso t]
    (i : Fin n → (D.scheme ⟶ Y.scheme)) :
    letI : Y.scheme.Over SpecC := ⟨Y.structureMap⟩
    letI : t.IsOver SpecC := ⟨ht⟩
    ∀ ca : ∀ m, (i m) = (i m) ≫ t,
    let hS := schemeStack_isDeligneMumford SpecC
    let hY := schemeStack_isDeligneMumford Y.scheme
    let hD := schemeStack_isDeligneMumford D.scheme
    let y := schemeStackMap Y.structureMap
    let A := dmBaseDifferentials hY y
    let Ω := Y.scheme.relativeDifferentials ℂ
    let Φ := fun m => (Scheme.Modules.pullbackCongr (ca m)).hom.app Ω ≫
      (Scheme.Modules.pullbackComp (i m) t).inv.app Ω ≫
      (Scheme.Modules.pullback (i m)).map (cotangentMap ℂ t)
    let z := fun m => schemeStackMap (i m)
    let g := schemeStackMap t
    ∃ (d : (dmModulePullback g hY hY).obj A ≅ A) (ha : ∀ m, z m = (z m).vcomp g)
      (E : A ≅ (normalChartEtaleModule Y.scheme).obj Ω),
      DmRelativeDifferentialOnSections hS hY hS hY y y g d.hom ∧
      let φ := fun m => (dmModulePullbackCongr hY hD (ha m)).hom.app A ≫
        (dmModulePullbackComp (z m) g hD hY hY).inv.app A ≫
        (dmModulePullback (z m) hY hD).map d.hom
      ∀ (N : DifferentialStackModules (schemeStack D.scheme))
        (δ : ∀ m, (dmModulePullback (z m) hY hD).obj A ⟶ N) (α : N ⟶ N),
        (∀ m, φ m ≫ δ m ≫ α = δ m) →
        fixedEvaluationEigenTests (i) Ω A Φ N δ E α := by
  let : Y.scheme.Over SpecC := ⟨Y.structureMap⟩
  let : t.IsOver SpecC := ⟨ht⟩
  intro ca hS hY hD y A Ω Φ z g
  have ha (m : Fin n) : z m = (z m).vcomp (schemeStackMap t) := by
    unfold z
    rw [← schemeStackMap_comp_eq, ← ca m]
  refine (fixedEvaluationTranslation Y t ht).elim ?_
  intro d h
  refine h.elim ?_
  intro E hE
  refine ⟨d, ha, E, hE.1, ?_⟩
  intro φ N δ α hα m _ _ _ K l τ hl
  exact fixedEvaluationSchemeTest Y.scheme D.scheme (i m) t (ca m) Ω
    (cotangentMap ℂ t) A (ha m) d E hE.2 K l τ hl N (δ m) α (hα m)

/-- On a stable map chart the action comparison follows from recognition
by ordinary cotangent eigenvectors at the marked evaluations. The comparison
between the two sites is common to every marking. -/
theorem fixedStableEvaluationComparison (Y : SmoothProjectiveComplexVariety)
    [ModObj (Torus).X Y.over] (n : ℕ)
    (M : StackOver SpecC) (hM : IsDeligneMumford M.X)
    (act : DmStackGroupAction (G := (Torus).X) M.X M.toBase)
    (hGX : IsDeligneMumford (groupSchemeActionProduct (Torus).X M).X)
    (f : Fin n → StackInGroupoids.Hom M.X (schemeStack Y.scheme))
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (D : SmoothProjectiveComplexVariety)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (V : D.scheme.Modules) (L : V ⟶ V)
    (s : 𝟙_ (Over SpecC) ⟶ (Torus).X) (i : Fin n → (D.over ⟶ Y.over)) :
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
    let H := dmModulePullback w.left hF.1 hD
    let N := (dmModulePullback inc.left hM hF.1).obj B
    ∀ df : ∀ m, (dmModulePullback (f m) hY hM).obj A ⟶ B,
      (∀ m, DmRelativeDifferentialOnSections hS hY hS hM y M.toBase (f m) (df m)) →
    let Ω := Y.scheme.relativeDifferentials ℂ
    let T := normalChartEtaleModule D.scheme
    let Φ := fun m => (Scheme.Modules.pullbackCongr (ca m)).hom.app Ω ≫
      (Scheme.Modules.pullbackComp (i m).left u.left).inv.app Ω ≫
      (Scheme.Modules.pullback (i m).left).map (cotangentMap ℂ u.left)
    let ρ := fun m => ((dmModulePullbackComp w.left (inc.left.vcomp (f m)) hD hF.1 hY).app A ≪≫
      (dmModulePullbackCongr hY hD (hi m)).app A).inv
    let δ := fun m => H.map ((dmModulePullbackComp inc.left (f m) hF.1 hM hY).inv.app A ≫
          (dmModulePullback inc.left hM hF.1).map (df m))
    (∀ E : A ≅ (normalChartEtaleModule Y.scheme).obj Ω,
      ∀ α : H.obj N ⟶ H.obj N,
        fixedEvaluationEigenTests (fun m => (i m).left) Ω A Φ (H.obj N)
          (fun m => ρ m ≫ δ m) E α →
        ∃ e : H.obj N ≅ T.obj V, α ≫ e.hom = e.hom ≫ T.map L) →
    bigJFixedActionComparison F hF M hM act hGX inc D w V L s := by
  intro G P p hv u
  let : Y.scheme.Over SpecC := ⟨Y.structureMap⟩
  let : u.left.IsOver SpecC := ⟨u.w⟩
  intro inc hi ca hS hY hD y A B H N df hdf Ω T Φ ρ δ recognize
  have ht : (TauCeti.translation Y.over s).hom = u :=
    (Category.id_comp _).symm.trans (TauCeti.comp_translation_hom (𝟙 Y.over) s)
  have : IsIso u.left := by
    rw [← ht]
    exact inferInstanceAs (IsIso (((Over.forget SpecC).mapIso (TauCeti.translation Y.over s)).hom))
  refine (fixedEvaluationSchemeFamily Y D n u.left u.w (fun m => (i m).left) ca).elim ?_
  intro d hd
  refine hd.elim ?_
  intro ha he
  refine he.elim ?_
  intro E hE
  refine fixedEvaluationActionComparison F hF M hM act hGX inc D w V L s Y.over i f hi
    hv df d ha hdf hE.1 ?_
  intro α hα
  refine recognize E α (hE.2 (H.obj N) (fun m => ρ m ≫ δ m) α ?_)
  intro m
  rw [Category.assoc (ρ m)]
  exact hα m

end HodgeAtoms
