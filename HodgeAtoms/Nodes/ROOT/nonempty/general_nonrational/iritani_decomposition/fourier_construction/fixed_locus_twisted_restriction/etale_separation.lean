module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_normal_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conjugate_factor
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory HodgeAtoms.SchemeEtaleZariski
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false
local notation "sm" X:arg => schemeStack_isDeligneMumford X
local notation "Ω[" X "]" => dmBaseDifferentials (sm (SmoothProjectiveComplexVariety.scheme X))
  (schemeStackMap (SmoothProjectiveComplexVariety.structureMap X))

seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in
/-- The torus differential on the restricted étale cotangent module has an
invariant section and separates its complement from the identity. -/
theorem bigJFixed_etale_separation (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (t : 𝟙_ (Over S) ⟶ (T₀).X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv t).val ^ (j : ℤ) ≠ 1)
    (hf : (Ω[F]).IsFiniteType) :
    let hY := sm Y.scheme
    let hF := sm F.scheme
    let hS := sm S
    let p := schemeStackMap Y.structureMap
    let q := schemeStackMap F.structureMap
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    let u := schemeStackMap a.left
    let g := schemeStackMap i.left
    let C := dmModulePullback g hY hF
    let A := dmBaseDifferentials hY p
    ∀ (_cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack F.scheme).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (g.vcomp p) (q.vcomp (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor))),
    ∀ (d : C.obj A ⟶ dmBaseDifferentials hF q), Epi d → DmRelativeDifferentialOnSections hS hY hS hF p q g d →
    ∀ (D : (dmModulePullback u hY hY).obj A ≅ A) (ha : g = g.vcomp u),
    DmRelativeDifferentialOnSections hS hY hS hY p p u D.hom →
    SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack F.scheme).toSchPseudofunctor)) (C.obj A) →
    (C.obj A).IsFiniteType →
    let φ := (dmModulePullbackCongr hY hF ha).hom.app A ≫
      (dmModulePullbackComp g u hF hY hY).inv.app A ≫ C.map D.hom
    ∃ s, s ≫ d = 𝟙 _ ∧ φ ≫ d = d ∧ s ≫ φ = s ∧ IsIso (φ - 𝟙 _ + d ≫ s) := by
  intro hY hF hS p q a u g C A cell d hd hsec D ha hD hq ht' φ
  have hiso : IsIso a.left := (bigJFixed_fixedTranslation Y F i hWt V hV t).1
  have ca : i.left ≫ a.left = 𝟙 _ ≫ i.left := (bigJFixed_fixedTranslation Y F i hWt V hV t).2
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : a.left.IsOver S := ⟨a.w⟩
  let Ω := Y.scheme.relativeDifferentials ℂ
  let Φ := (Scheme.Modules.pullbackCongr (ca.trans (Category.id_comp _)).symm).hom.app Ω ≫
    (Scheme.Modules.pullbackComp i.left a.left).inv.app Ω ≫
    (Scheme.Modules.pullback i.left).map (cotangentMap ℂ a.left)
  refine Exists.elim (bigJFixed_scheme_endomorphism Y F i.left a.left a.w ca ha D hD) fun E hE => ?_
  have hv := bigJFixed_invariantDifferential hY hF hS p q g u ha cell d hsec D.hom hD
  have lift := bigJFixed_realizedSection Y F i hWt V hV t ht hf ca
  have fac := bigJFixed_normal_factor Y F i hWt V hV t ht hf ca
  dsimp only at lift fac
  refine Exists.elim (bigJFixed_conjugate_factor E d φ ((normalChartEtaleModule F.scheme).map Φ)
    hE hv lift fac) fun s hs₀ => ?_
  have hs := hs₀.1
  have hi := hs₀.2.1
  have hc := hs₀.2.2
  exact ⟨s,hs,hv,hi,bigJFixed_normal_separation hF hq ht' d s φ hs hi hc⟩

end HodgeAtoms
