module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution.api
import StacksFrontier.Cotangent.ResolutionIndependence
import StacksFrontier.Cotangent.PolynomialAlgebraSiteCotangentComplex
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackModel
public import Mathlib.Algebra.Category.ModuleCat.Abelian

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false

/-- Any morphism of sectionwise polynomial resolutions induces a quasi-isomorphism on the alternating face complexes of augmented differentials at every object. -/
@[blueprint "HodgeAtoms.Stack.presheafResolutionComparison"]
theorem presheafResolutionComparison {E : Type u} [SmallCategory E]
    {P R : Eᵒᵖ ⥤ CommRingCat.{u}} (b : P ⟶ R)
    {Z Z' : SimplicialObject (Over (Under.mk b))}
    (h : SectionwisePolynomialResolution b Z) (h' : SectionwisePolynomialResolution b Z')
    (f : Z ⟶ Z') (U : Eᵒᵖ) :
    QuasiIso ((alternatingFaceMapComplex _).map (Functor.whiskerRight
      (Functor.whiskerRight f (augmentedDifferentials b))
      (PresheafOfModules.evaluation.{u} (R ⋙ forget₂ CommRingCat RingCat) U))) := by
  classical
  let F : Under P ⥤ CommAlgCat.{u} (P.obj U) :=
    Under.post ((evaluation _ _).obj U) ⋙ (commAlgCatEquivUnder (P.obj U)).inverse
  let B : CommAlgCat.{u} (P.obj U) := F.obj (Under.mk b)
  let evalU : PresheafOfModulesOfCommRing R ⥤ ModuleCat (B : Type u) :=
    PresheafOfModules.evaluation.{u} (R ⋙ forget₂ CommRingCat RingCat.{u}) U
  let ePull (X : Over (Under.mk b)) :
      ((Stacks.PullbackModel.extendScalars X.hom.right).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' X.left.hom)) ≅
      PresheafCotangent.augmentedModule X :=
    (Adjunction.leftAdjointUniq (Stacks.PullbackModel.extendScalarsAdjunction X.hom.right)
      (PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 E)
        (R := R ⋙ forget₂ CommRingCat RingCat.{u})
        (S := X.left.right ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight X.hom.right (forget₂ CommRingCat RingCat)))).app
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' X.left.hom)
  let etaComp (X : Over (Under.mk b)) :
      (PresheafCotangent.augmentedDifferentials b ⋙ evalU).obj X ≅
      (Over.post F ⋙ Stacks.CommAlgCat.overDifferentialsFunctor).obj X :=
    (Functor.mapIso evalU (ePull X)).symm
  have ePull_hom_app_tmul : ∀ (X : Over (Under.mk b)) (x : X.left.right.obj U),
      (ePull X).hom.app U
        (Stacks.PullbackModel.tmul ((X.hom.right).app U).hom 1
          ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' X.left.hom).d x)) =
      PresheafCotangent.generator X U x := by
    intro X x
    let α := X.hom.right
    let M := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' X.left.hom
    let adjE := Stacks.PullbackModel.extendScalarsAdjunction α
    let adjP := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 E)
        (R := R ⋙ forget₂ CommRingCat RingCat.{u})
        (S := X.left.right ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight α (forget₂ CommRingCat RingCat))
    have keyNat := Adjunction.unit_leftAdjointUniq_hom adjE adjP
    have key : adjE.homEquiv M (PresheafCotangent.augmentedModule X)
          ((Adjunction.leftAdjointUniq adjE adjP).hom.app M) =
        adjP.unit.app M := by
      rw [Adjunction.homEquiv_unit]
      exact congrArg (fun t => t.app M) keyNat
    have h := congrArg (fun t => t.app U
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' X.left.hom).d x)) key
    rw [Stacks.PullbackModel.extendScalarsAdjunction_homEquiv_app_apply] at h
    dsimp only [ePull, PresheafCotangent.generator, α, M, adjE, adjP]
    exact h
  have etaComp_hom_generator : ∀ (X : Over (Under.mk b)) (x : X.left.right.obj U),
      (etaComp X).hom (PresheafCotangent.generator X U x) =
        Stacks.CommAlgCat.overDifferentialsMk ((Over.post F).obj X) x := by
    intro X x
    have h := ePull_hom_app_tmul X x
    change (ePull X).inv.app U (PresheafCotangent.generator X U x) =
        Stacks.CommAlgCat.overDifferentialsMk ((Over.post F).obj X) x
    rw [← h]
    have hEq : Stacks.PullbackModel.tmul ((X.hom.right).app U).hom 1
          ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' X.left.hom).d x) =
        Stacks.CommAlgCat.overDifferentialsMk ((Over.post F).obj X) x := rfl
    rw [hEq]
    exact (etaComp X).inv_hom_id_apply _
  have etaComp_naturality : ∀ {X Y : Over (Under.mk b)} (g : X ⟶ Y),
      (PresheafCotangent.augmentedDifferentials b ⋙ evalU).map g ≫ (etaComp Y).hom =
      (etaComp X).hom ≫
        (Over.post F ⋙ Stacks.CommAlgCat.overDifferentialsFunctor).map g := by
    intro X Y g
    rw [← cancel_epi (etaComp X).inv]
    rw [← Category.assoc (etaComp X).inv (etaComp X).hom, Iso.inv_hom_id, Category.id_comp]
    apply Stacks.CommAlgCat.overDifferentials_hom_ext
    intro p
    have hinv : (etaComp X).inv
        (Stacks.CommAlgCat.overDifferentialsMk ((Over.post F).obj X) p) =
        PresheafCotangent.generator X U p := by
      rw [← etaComp_hom_generator X p]
      exact (etaComp X).hom_inv_id_apply _
    have hgen : ((PresheafCotangent.augmentedDifferentials b ⋙ evalU).map g)
        (PresheafCotangent.generator X U p) =
        PresheafCotangent.generator Y U (g.left.right.app U p) :=
      PresheafCotangent.augmentedModuleMap_generator g U p
    have hY := etaComp_hom_generator Y (g.left.right.app U p)
    have hmap' : ((Over.post F ⋙ Stacks.CommAlgCat.overDifferentialsFunctor).map g)
        (Stacks.CommAlgCat.overDifferentialsMk ((Over.post F).obj X) p) =
        Stacks.CommAlgCat.overDifferentialsMk ((Over.post F).obj Y)
          (g.left.right.app U p) := by
      rw [Functor.comp_map]
      change Stacks.CommAlgCat.overDifferentialsPush ((Over.post F).map g).left
          (Stacks.CommAlgCat.augmentationRingHom_comp ((Over.post F).map g))
          (Stacks.CommAlgCat.overDifferentialsMk ((Over.post F).obj X) p) =
        Stacks.CommAlgCat.overDifferentialsMk ((Over.post F).obj Y)
          (g.left.right.app U p)
      have hleft : ((Over.post F).map g).left p = g.left.right.app U p := rfl
      rw [← hleft]
      exact Stacks.CommAlgCat.overDifferentialsPush_mk
        (((Over.post F).map g).left)
        (Stacks.CommAlgCat.augmentationRingHom_comp ((Over.post F).map g)) p
    change (etaComp Y).hom
        (((PresheafCotangent.augmentedDifferentials b ⋙ evalU).map g)
          ((etaComp X).inv
            (Stacks.CommAlgCat.overDifferentialsMk ((Over.post F).obj X) p))) =
      ((Over.post F ⋙ Stacks.CommAlgCat.overDifferentialsFunctor).map g)
        (Stacks.CommAlgCat.overDifferentialsMk ((Over.post F).obj X) p)
    rw [hinv, hgen, hY, hmap']
  let η : (PresheafCotangent.augmentedDifferentials b ⋙ evalU) ≅
      (Over.post F ⋙ Stacks.CommAlgCat.overDifferentialsFunctor) :=
    NatIso.ofComponents (fun X => etaComp X) (fun {X Y} g => etaComp_naturality g)
  let W : SimplicialObject (Over B) := Z ⋙ Over.post F
  let W' : SimplicialObject (Over B) := Z' ⋙ Over.post F
  let ε : W ⋙ Over.forget B ⟶ (SimplicialObject.const _).obj B := {
    app n := (W.obj n).hom
    naturality := fun _ _ θ => (Over.w (W.map θ)).trans (Category.comp_id _).symm }
  let ε' : W' ⋙ Over.forget B ⟶ (SimplicialObject.const _).obj B := {
    app n := (W'.obj n).hom
    naturality := fun _ _ θ => (Over.w (W'.map θ)).trans (Category.comp_id _).symm }
  have hres : Stacks.CommAlgCat.IsResolution (P.obj U) B (W ⋙ Over.forget B) ε := by
    have hU := (sectionwisePolynomialResolution_iff b Z).1 h U
    simpa only [F, B, W, ε] using hU
  have hres' : Stacks.CommAlgCat.IsResolution (P.obj U) B (W' ⋙ Over.forget B) ε' := by
    have hU := (sectionwisePolynomialResolution_iff b Z').1 h' U
    simpa only [F, B, W', ε'] using hU
  let ψ : Stacks.CommAlgCat.resolutionOver ε ⟶ Stacks.CommAlgCat.resolutionOver ε' :=
    Functor.whiskerRight f (Over.post F)
  have hquasi : QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex _).map
      (Functor.whiskerRight ψ Stacks.CommAlgCat.overDifferentialsFunctor)) :=
    Stacks.CommAlgCat.quasiIso_alternatingFaceMapComplex_map_of_isResolution
      ε ε' hres hres' ψ
  let AF := AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} (B : Type u))
  let φTarget := AF.map
      (Functor.whiskerRight (Functor.whiskerRight f (PresheafCotangent.augmentedDifferentials b)) evalU)
  let φOther := AF.map (Functor.whiskerRight ψ Stacks.CommAlgCat.overDifferentialsFunctor)
  let l := AF.mapIso (Functor.isoWhiskerLeft Z η)
  let r := AF.mapIso (Functor.isoWhiskerLeft Z' η)
  have hcomm : φTarget ≫ r.hom = l.hom ≫ φOther := by
    dsimp only [φTarget, φOther, l, r, Functor.mapIso]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply NatTrans.ext
    funext n
    exact etaComp_naturality (f.app n)
  have comm : l.symm.hom ≫ φTarget = φOther ≫ r.symm.hom := by
    calc
      l.symm.hom ≫ φTarget
          = l.symm.hom ≫ (φTarget ≫ r.hom) ≫ r.symm.hom := by
              simp [Category.assoc]
      _ = l.symm.hom ≫ (l.hom ≫ φOther) ≫ r.symm.hom := by rw [hcomm]
      _ = (l.symm.hom ≫ l.hom) ≫ φOther ≫ r.symm.hom := by
              simp [Category.assoc]
      _ = φOther ≫ r.symm.hom := by
              rw [show l.symm.hom ≫ l.hom = 𝟙 _ from l.inv_hom_id, Category.id_comp]
  let e : CategoryTheory.Arrow.mk φOther ≅ CategoryTheory.Arrow.mk φTarget :=
    CategoryTheory.Arrow.isoMk l.symm r.symm comm
  change QuasiIso φTarget
  exact quasiIso_of_arrow_mk_iso φOther φTarget e

end HodgeAtoms.Stack
