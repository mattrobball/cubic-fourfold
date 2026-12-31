module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import HodgeAtoms.Nodes.def.stack_layer.proper_space_hom
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.construction
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.Sigma.Interval
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.SetTheory.Cardinal.Free

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

/-- The identity conjugation formula for pullback comparisons, stated for an endomorphism
equal to the identity and arbitrary compatibility proofs. -/
private lemma pullback_id_conj_eq_of_eq
    {V T Y : Scheme.{u}} (v : V ⟶ V) (hv : v = 𝟙 V)
    (a : V ⟶ Y) (p : V ⟶ T)
    (M : Y.Modules) (N : T.Modules)
    (hA : v ≫ a = a) (hP : v ≫ p = p)
    (φ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback p).obj N) :
    (Scheme.Modules.pullbackCongr hA).inv.app M ≫
      (Scheme.Modules.pullbackComp v a).inv.app M ≫
      (Scheme.Modules.pullback v).map φ ≫
      (Scheme.Modules.pullbackComp v p).hom.app N ≫
      (Scheme.Modules.pullbackCongr hP).hom.app N = φ := by
  subst hv
  have hAeq : hA = Category.id_comp a := Subsingleton.elim _ _
  have hPeq : hP = Category.id_comp p := Subsingleton.elim _ _
  subst hAeq hPeq
  exact pullback_id_conj_eq a p M N φ

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the chart-conjugation formula when the target module is pushed forward
along a map `v`. -/
private lemma coefficientChart_conj_pullback_map
    {X A T Y : Scheme.{u}} (h : X ⟶ A)
    (fA : A ⟶ Y) (fB : X ⟶ Y) (πA : A ⟶ T) (πB : X ⟶ T)
    (hf : h ≫ fA = fB) (hp : h ≫ πA = πB)
    (Ω : Y.Modules) (J Jnew : T.Modules) (v : J ⟶ Jnew)
    (φ : (Scheme.Modules.pullback fA).obj Ω ⟶ (Scheme.Modules.pullback πA).obj J) :
    let wA := (Scheme.Modules.pullback πA).map v
    let wB := (Scheme.Modules.pullback πB).map v
    ((Scheme.Modules.pullbackCongr hf).inv.app Ω ≫
      (Scheme.Modules.pullbackComp h fA).inv.app Ω ≫
      (Scheme.Modules.pullback h).map φ ≫
      (Scheme.Modules.pullbackComp h πA).hom.app J ≫
      (Scheme.Modules.pullbackCongr hp).hom.app J) ≫ wB =
    ((Scheme.Modules.pullbackCongr hf).inv.app Ω ≫
      (Scheme.Modules.pullbackComp h fA).inv.app Ω ≫
      (Scheme.Modules.pullback h).map (φ ≫ wA) ≫
      (Scheme.Modules.pullbackComp h πA).hom.app Jnew ≫
      (Scheme.Modules.pullbackCongr hp).hom.app Jnew) := by
  intro wA wB
  let cΩ := (Scheme.Modules.pullbackCongr hf).inv.app Ω
  let cF := (Scheme.Modules.pullbackComp h fA).inv.app Ω
  let cJ := (Scheme.Modules.pullbackComp h πA).hom.app J
  let cJ' := (Scheme.Modules.pullbackComp h πA).inv.app J
  let cJnew := (Scheme.Modules.pullbackComp h πA).hom.app Jnew
  let cJp := (Scheme.Modules.pullbackCongr hp).hom.app J
  let cJpnew := (Scheme.Modules.pullbackCongr hp).hom.app Jnew
  have hstep : cJp ≫ wB = (Scheme.Modules.pullback (h ≫ πA)).map v ≫ cJpnew := by
    simpa [cJp, cJpnew, wB] using
      ((Scheme.Modules.pullbackCongr hp).hom.naturality v).symm
  have hstep2 : (Scheme.Modules.pullback (h ≫ πA)).map v =
      cJ' ≫ (Scheme.Modules.pullback h).map wA ≫ cJnew := by
    simpa [cJ', cJnew, wA] using schemeModules_pullback_map_comp h πA v
  have hcancel : cJ ≫ cJ' = 𝟙 _ := by
    simpa [cJ, cJ'] using congrArg (fun t => t.app J)
      (Scheme.Modules.pullbackComp h πA).hom_inv_id
  calc
    ((Scheme.Modules.pullbackCongr hf).inv.app Ω ≫
      (Scheme.Modules.pullbackComp h fA).inv.app Ω ≫
      (Scheme.Modules.pullback h).map φ ≫
      (Scheme.Modules.pullbackComp h πA).hom.app J ≫
      (Scheme.Modules.pullbackCongr hp).hom.app J) ≫ wB =
        cΩ ≫ cF ≫ (Scheme.Modules.pullback h).map φ ≫ cJ ≫ (cJp ≫ wB) := by
          simp only [Category.assoc, cΩ, cF, cJ, cJp]
    _ = cΩ ≫ cF ≫ (Scheme.Modules.pullback h).map φ ≫ cJ ≫
          ((Scheme.Modules.pullback (h ≫ πA)).map v ≫ cJpnew) := by
          rw [hstep]
    _ = cΩ ≫ cF ≫ (Scheme.Modules.pullback h).map φ ≫ cJ ≫
          ((cJ' ≫ (Scheme.Modules.pullback h).map wA ≫ cJnew) ≫ cJpnew) := by
          rw [hstep2]
    _ = cΩ ≫ cF ≫ (Scheme.Modules.pullback h).map φ ≫
          (cJ ≫ cJ') ≫ (Scheme.Modules.pullback h).map wA ≫ cJnew ≫ cJpnew := by
          simp only [Category.assoc]
    _ = cΩ ≫ cF ≫ (Scheme.Modules.pullback h).map (φ ≫ wA) ≫
          cJnew ≫ cJpnew := by
          rw [hcancel]
          simp [Functor.map_comp]
    _ = ((Scheme.Modules.pullbackCongr hf).inv.app Ω ≫
      (Scheme.Modules.pullbackComp h fA).inv.app Ω ≫
      (Scheme.Modules.pullback h).map (φ ≫ wA) ≫
      (Scheme.Modules.pullbackComp h πA).hom.app Jnew ≫
      (Scheme.Modules.pullbackCongr hp).hom.app Jnew) := by
          simp only [Category.assoc, cΩ, cF, cJnew, cJpnew]

/-- Evaluating the internal-Hom section on a chart agrees with evaluating the
chart identification on global sections. -/
private lemma coefficientChart_ihom_eval_down
    {S Y T : Scheme.{u}} (q : Y ⟶ S) [Smooth q]
    (b : T ⟶ S) (J : T.Modules) (hJ : J.IsQuasicoherent)
    {X : AlgSpace.{u}} (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T)
    (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = bX)
    (U : Charts X)
    (D : (coefficientSheaf q b J hJ X bX π hπ f hf).val.obj (op U))
    (x : (quasiCoherentPullback X Y f
        (HodgeAtoms.schemeDifferentialPair q).1
        (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)).val.obj (op U)) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
            (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X Y f Ω
        (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X T π J hJ
    ((SheafOfModules.ihomObjEquiv (R := OS) M N U D).val.app
        (op (Over.mk (𝟙 U))) x).down =
      (coefficientChartEquiv q b J hJ X bX π hπ f hf U D).app ⊤ x.down := by
  intro Ω OS M N
  let fU := schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom f.hom)
  let πU := schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom π.hom)
  let E := coefficientChartEquiv q b J hJ X bX π hπ f hf U
  let r : U ⟶ U := 𝟙 U
  let v := AlgSpace.ofScheme.preimage
    (U.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
  obtain ⟨hΩ, hJ', heval⟩ :=
    coefficientChartEquiv_eval (q := q) (b := b) (J := J) (hJ := hJ)
      (X := X) (bX := bX) (π := π) (hπ := hπ) (f := f) (hf := hf)
      U D r
  have hv : v = 𝟙 U.U := by
    change AlgSpace.ofScheme.preimage
      (U.chart.inv ≫ (𝟙 U.object.V) ≫ U.chart.hom) = 𝟙 U.U
    rw [Category.id_comp, U.chart.inv_hom_id]
    simp
  refine (heval x).trans ?_
  exact congrArg (fun ψ => ψ.app ⊤ x.down)
    (pullback_id_conj_eq_of_eq v hv fU πU Ω J hΩ hJ' (E D))

set_option backward.isDefEq.respectTransparency false in
/-- A map of quasi-coherent modules on the base induces a map of coefficient sheaves which, in terms of the
chart identification, is postcomposition with the pulled back module map; the evaluation of sections
changes accordingly. -/
theorem exists_coefficientSheaf_map_chartEquiv
    {S Y T T₁ T₂ : Scheme.{u}} (q : Y ⟶ S) [Smooth q]
    (b₁ : T₁ ⟶ S) (b₂ : T₂ ⟶ S) (i₁ : T ⟶ T₁) (i₂ : T ⟶ T₂)
    (J : T.Modules) (hJ : J.IsQuasicoherent) (Jnew : T.Modules) (hJnew : Jnew.IsQuasicoherent)
    {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (hf₂ : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (v : J ⟶ Jnew) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
            (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X Y f Ω
        (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let K : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X T π J hJ
    let Knew : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X T π Jnew hJnew
    let F := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q (i₁ ≫ b₁) J hJ X (π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π rfl f hf₁)
    let Fnew := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q (i₂ ≫ b₂) Jnew hJnew X
        (π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π rfl f hf₂)
    ∃ φ : F ⟶ Fnew,
      (∀ (U : Charts X) (D : F.obj.obj (op U)),
        coefficientChartEquiv q (i₂ ≫ b₂) Jnew hJnew X
            (π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π rfl f hf₂ U (φ.hom.app (op U) D) =
          coefficientChartEquiv q (i₁ ≫ b₁) J hJ X
              (π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π rfl f hf₁ U D ≫
            (Scheme.Modules.pullback
              (schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom π.hom))).map v) ∧
      ∀ (U : Charts X) (D : F.obj.obj (op U)) (x : ΩX.val.obj (op U)),
        let t := schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom π.hom)
        let eval := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K U D).val.app (op (Over.mk (𝟙 U)))
        let evalNew := (SheafOfModules.ihomObjEquiv (R := OS) ΩX Knew U (φ.hom.app (op U) D)).val.app
          (op (Over.mk (𝟙 U)))
        evalNew x = ULift.up (((Scheme.Modules.pullback t).map v).app ⊤ (eval x).down) := by
  intro Ω OS ΩX K Knew F Fnew
  let C₁ := coefficientSheaf q (i₁ ≫ b₁) J hJ X
    (π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π rfl f hf₁
  let C₂ := coefficientSheaf q (i₂ ≫ b₂) Jnew hJnew X
    (π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π rfl f hf₂
  let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
  let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
  let fU := fun U : Charts X => schemeChartToBase U fStrong
  let pU := fun U : Charts X => schemeChartToBase U πStrong
  let Eold := fun U : Charts X =>
    coefficientChartEquiv q (i₁ ≫ b₁) J hJ X
      (π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π rfl f hf₁ U
  let Enew := fun U : Charts X =>
    coefficientChartEquiv q (i₂ ≫ b₂) Jnew hJnew X
      (π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π rfl f hf₂ U
  let post := fun U : Charts X =>
    ({ toFun := fun ψ =>
        ψ ≫ (Scheme.Modules.pullback (pU U)).map v
       map_zero' := by simp
       map_add' := by intro a b; simp } :
      ((Scheme.Modules.pullback (fU U)).obj Ω ⟶ (Scheme.Modules.pullback (pU U)).obj J) →+
      ((Scheme.Modules.pullback (fU U)).obj Ω ⟶ (Scheme.Modules.pullback (pU U)).obj Jnew))
  let φObj := fun U : Charts X =>
    ((Enew U).symm.toAddMonoidHom).comp ((post U).comp (Eold U).toAddMonoidHom)
  have hφObj : ∀ (U : Charts X) (D : F.obj.obj (op U)),
      Enew U (φObj U D) =
        (Eold U D) ≫ (Scheme.Modules.pullback (pU U)).map v := by
    intro U D
    change (Enew U) ((Enew U).symm (((post U) ((Eold U) D)))) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  have hnat : ∀ {A V : Charts X} (r : V ⟶ A)
      (D : F.obj.obj (op A)),
      φObj V (F.obj.map r.op D) = Fnew.obj.map r.op (φObj A D) := by
    intro A V r D
    let w := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ A.chart.hom)
    have ha : w ≫ fU A = fU V := by
      simpa [w, fU, fStrong] using
        chartRealizationRestrictionBaseCompatibility (ofAlgSpace X).toSchPseudofunctor
          Y (op A) (op V) r.op fStrong
    have hp : w ≫ pU A = pU V := by
      simpa [w, pU, πStrong] using
        chartRealizationRestrictionBaseCompatibility (ofAlgSpace X).toSchPseudofunctor
          T (op A) (op V) r.op πStrong
    have hF1 : F.obj.map r.op D = C₁.val.map r.op D := rfl
    have hF2 : Fnew.obj.map r.op (φObj A D) = C₂.val.map r.op (φObj A D) := rfl
    have hOld := chartCoefficient_restrict (q := q) (i := i₁) (b' := b₁)
      (X := X) (π := π) (f := f) (hf := hf₁) (J := J) (hJ := hJ) r ha hp
      (D := D)
    have hNew := chartCoefficient_restrict (q := q) (i := i₂) (b' := b₂)
      (X := X) (π := π) (f := f) (hf := hf₂) (J := Jnew) (hJ := hJnew) r ha hp
      (D := φObj A D)
    dsimp only [Eold, fU, pU] at hOld
    dsimp only [Enew, fU, pU] at hNew
    have hConj := coefficientChart_conj_pullback_map (h := w) (fA := fU A) (fB := fU V)
      (πA := pU A) (πB := pU V) (hf := ha) (hp := hp) (Ω := Ω)
      (J := J) (Jnew := Jnew) (v := v) (φ := Eold A D)
    dsimp only at hConj
    apply (Enew V).injective
    rw [hF1, hF2, hφObj V (C₁.val.map r.op D), hOld, hNew, hφObj A D]
    simpa only [Category.assoc] using hConj
  let φ : F ⟶ Fnew := { hom := {
    app := fun U => AddCommGrpCat.ofHom (φObj U.unop)
    naturality := by
      intro Xo Yo f
      apply AddCommGrpCat.ext
      intro D
      exact hnat f.unop D } }
  refine ⟨φ, fun U D => hφObj U D, ?_⟩
  intro U D x
  dsimp only
  apply ULift.ext
  have hOld := coefficientChart_ihom_eval_down (q := q) (b := i₁ ≫ b₁)
    (J := J) (hJ := hJ) (X := X)
    (bX := π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) (π := π) (hπ := rfl)
    (f := f) (hf := hf₁) (U := U) (D := D) (x := x)
  have hNew := coefficientChart_ihom_eval_down (q := q) (b := i₂ ≫ b₂)
    (J := Jnew) (hJ := hJnew) (X := X)
    (bX := π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) (π := π) (hπ := rfl)
    (f := f) (hf := hf₂) (U := U) (D := φ.hom.app (op U) D) (x := x)
  have hφD : φ.hom.app (op U) D = φObj U D := rfl
  have hOld' : ((SheafOfModules.ihomObjEquiv (R := OS) ΩX K U D).val.app
      (op (Over.mk (𝟙 U))) x).down = (Eold U D).app ⊤ x.down := by
    simpa only [Eold] using hOld
  have hNew' : ((SheafOfModules.ihomObjEquiv (R := OS) ΩX Knew U
      (φ.hom.app (op U) D)).val.app (op (Over.mk (𝟙 U))) x).down =
      (Enew U (φ.hom.app (op U) D)).app ⊤ x.down := by
    simpa only [Enew] using hNew
  rw [hNew', hOld']
  rw [hφD, hφObj U D]
  simp only [ULift.down_up]
  exact Scheme.Modules.Hom.comp_val_app_apply (Eold U D)
    ((Scheme.Modules.pullback (pU U)).map v) ⊤ x.down

/-- A map of quasi-coherent ideal modules over the special fibre induces a map of
coefficient sheaves, given on every étale scheme chart by postcomposition with the pulled
back module map. -/
@[blueprint "fixed_source_obstruction_change_ideal_coefficient_map"]
theorem fixedSourceObstructionChangeIdealCoefficientMap
    {S Y T T₁ T₂ : Scheme.{u}} (q : Y ⟶ S) [Smooth q]
    (b₁ : T₁ ⟶ S) (b₂ : T₂ ⟶ S) (i₁ : T ⟶ T₁) (i₂ : T ⟶ T₂)
    (J : T.Modules) (hJ : J.IsQuasicoherent) (Jnew : T.Modules) (hJnew : Jnew.IsQuasicoherent)
    {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (hf₂ : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (v : J ⟶ Jnew) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
            (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X Y f Ω
        (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let K : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X T π J hJ
    let Knew : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X T π Jnew hJnew
    let F := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q (i₁ ≫ b₁) J hJ X (π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π rfl f hf₁)
    let Fnew := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q (i₂ ≫ b₂) Jnew hJnew X
        (π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π rfl f hf₂)
    ∃ φ : F ⟶ Fnew,
      ∀ (U : Charts X) (D : F.obj.obj (op U)) (x : ΩX.val.obj (op U)),
        let t := schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom π.hom)
        let eval := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K U D).val.app (op (Over.mk (𝟙 U)))
        let evalNew := (SheafOfModules.ihomObjEquiv (R := OS) ΩX Knew U (φ.hom.app (op U) D)).val.app
          (op (Over.mk (𝟙 U)))
        evalNew x = ULift.up (((Scheme.Modules.pullback t).map v).app ⊤ (eval x).down) := by
  intro Ω OS ΩX K Knew F Fnew
  obtain ⟨φ, _, hφ⟩ := exists_coefficientSheaf_map_chartEquiv q b₁ b₂ i₁ i₂ J hJ Jnew hJnew π f hf₁ hf₂ v
  exact ⟨φ, hφ⟩

end HodgeAtoms.Stack
