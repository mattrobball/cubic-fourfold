module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.ordered_cech_unit_degree_family_data
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_public.orderedCechUnitDegreeFamily.parameters
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.ordered_cech_degree_square
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.QuasiIso
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.Topology.Sheaves.Functors
public import HodgeAtoms.Nodes.«def».ordered_cech_complex.degree_iso
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_public.projectiveSpaceDirectProjSmoothOfRelativeDimension
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_public.scalarChainEndomorphismGeneric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier_public.analytificationOfModule
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# The canonical ordered Čech analytification comparison

The source and target are the existing ordered Čech complexes of the algebraic
local-fraction twisting sheaf and its native analytic pullback. Homology is the native
homology of those same complexes. The geometric and comparison facts are proved separately.
-/

@[expose] public section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial RingHom
open TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HodgeAtoms





/-- The same native ordered Čech complexes, their actual unit degree maps, and their
native complex scalar structures and linear maps. The scalar actions are restricted
along the structure-map constants and their pointwise-evaluation images. At each tuple,
module and linear map are transported together on the fixed native additive group. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.ordered_cech_unit_degree_family"]
noncomputable def orderedCechUnitDegreeFamily (k : ℤ) :
    OrderedCechUnitDegreeFamily ℂ (orderedCechSourceComplex k)
      (orderedCechTargetComplex k) (orderedCechUnitDegreeMap k) := by
  let gradedC := fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n
  letI : GradedRing gradedC := MvPolynomial.gradedAlgebra
  let Y := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) gradedC
  letI : SmoothOfRelativeDimension 5 Y.hom := by
    rw [show Y.hom = Proj.toSpecCoeff gradedC from rfl, Proj.toSpecCoeff_def]
    change SmoothOfRelativeDimension 5
      (Proj.toSpecZero gradedC ≫
        Scheme.Spec.map
          (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toCommRingCatIso.hom.op)
    exact HodgeAtoms.projectiveSpaceDirectProjSmoothOfRelativeDimension
  let L : Y.left.Modules := Proj.twistingSheaf gradedC k
  let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying,
      ComplexPoint.continuous_underlying_to_zariski Y⟩
  letI : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map a
    · exact coverPreserving_opens_map a
  let φ_Y := HodgeAtoms.pointwiseEvaluationRingSheafMorphism Y 5 a rfl
  letI : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_Y
  let V : Fin 6 → Opens (TopCat.of (ComplexPoint Y)) := fun i =>
    (Opens.map a).obj (Proj.basicOpen gradedC (MvPolynomial.X i))
  let η := (SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L
  let F : (TopCat.of Y.left).Presheaf AddCommGrpCat :=
    (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of Y.left)).obj
      ((SheafOfModules.toSheaf Y.left.ringCatSheaf).obj L)
  let A := HodgeAtoms.analytificationOfModule Y 5 L
  let Ranalytic := (sheafCompose _ (forget₂ CommRingCat RingCat)).obj
    (TauCeti.holomorphicStructureSheaf (modelWithCornersSelf ℂ (Fin 5 → ℂ)) (ComplexPoint Y))
  let G : (TopCat.of (ComplexPoint Y)).Presheaf AddCommGrpCat :=
    (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of (ComplexPoint Y))).obj
      ((SheafOfModules.toSheaf Ranalytic).obj A)
  let U : Fin 6 → Opens Y.left.toTopCat := fun i =>
    Proj.basicOpen gradedC (MvPolynomial.X i)
  let source := (strictMonoCechComplexFunctor U).obj F
  let target := (strictMonoCechComplexFunctor V).obj G
  let sourceScalarComm (q : ℕ) (t : Fin (q + 1) ↪o Fin 6) : CommRingCat.of ℂ ⟶
      Y.left.presheaf.obj (op (⨅ j : Fin (q + 1), U (t j))) :=
    (Scheme.ΓSpecIso ↧ℂ).inv ≫ Scheme.Hom.appTop Y.hom ≫
      Y.left.presheaf.map (homOfLE (show (⨅ j : Fin (q + 1), U (t j)) ≤ ⊤ from le_top)).op
  let sourceScalar (q : ℕ) (t : Fin (q + 1) ↪o Fin 6) : RingCat.of ℂ ⟶
      Y.left.ringCatSheaf.obj.obj (op (⨅ j : Fin (q + 1), U (t j))) :=
    (forget₂ CommRingCat RingCat).map (sourceScalarComm q t)
  let sourceSectionModule (q : ℕ) (t : Fin (q + 1) ↪o Fin 6) :=
    (ModuleCat.restrictScalars (RingCat.Hom.hom (sourceScalar q t))).obj
      (L.val.obj (op (⨅ j : Fin (q + 1), U (t j))))
  -- the degree groups read as families over the increasing tuples (`orderedCechDegreeIso`)
  let sourceFamilies (q : ℕ) : ↑(source.X q) ≃+
      (∀ t : Fin (q + 1) ↪o Fin 6, F.obj (op (⨅ j : Fin (q + 1), U (t j)))) :=
    (orderedCechDegreeIso F U q).symm.addCommGroupIsoToAddEquiv
  let targetFamilies (q : ℕ) : ↑(target.X q) ≃+
      (∀ t : Fin (q + 1) ↪o Fin 6, G.obj (op (⨅ j : Fin (q + 1), V (t j)))) :=
    (orderedCechDegreeIso G V q).symm.addCommGroupIsoToAddEquiv
  let sourceModules : ∀ q : ℕ, Module ℂ ↑(source.X q) := fun q => by
    letI (t : Fin (q + 1) ↪o Fin 6) : Module ℂ
        ↑(F.obj (op (⨅ j : Fin (q + 1), U (t j)))) := (sourceSectionModule q t).isModule
    exact (sourceFamilies q).module ℂ
  let targetScalar (q : ℕ) (t : Fin (q + 1) ↪o Fin 6) : RingCat.of ℂ ⟶
      Ranalytic.obj.obj (op ((Opens.map a).obj (⨅ j : Fin (q + 1), U (t j)))) := by
    exact sourceScalar q t ≫ φ_Y.hom.app (op (⨅ j : Fin (q + 1), U (t j)))
  let targetSectionModule := fun (q : ℕ) (t : Fin (q + 1) ↪o Fin 6) =>
    (ModuleCat.restrictScalars (RingCat.Hom.hom (targetScalar q t))).obj
      (A.val.obj (op ((Opens.map a).obj (⨅ j : Fin (q + 1), U (t j)))))
  let linearComponent (q : ℕ) (t : Fin (q + 1) ↪o Fin 6) :
      sourceSectionModule q t →ₗ[ℂ] targetSectionModule q t :=
    ModuleCat.Hom.hom ((ModuleCat.restrictScalars
      (RingCat.Hom.hom (sourceScalar q t))).map
        (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L).val.app
          (op (⨅ j : Fin (q + 1), U (t j)))))
  let inverseImageIntersection (q : ℕ) (t : Fin (q + 1) ↪o Fin 6) :
      (Opens.map a).obj (⨅ j : Fin (q + 1), U (t j)) =
        (⨅ j : Fin (q + 1), V (t j)) := by
    apply Opens.ext
    ext z
    rw [TopologicalSpace.Opens.map_coe, TopologicalSpace.Opens.coe_iInf,
      TopologicalSpace.Opens.coe_iInf]
    simp only [Set.mem_preimage, Set.mem_iInter, V]
    constructor
    · intro h i
      exact (TopologicalSpace.Opens.mem_map).2 (h i)
    · intro h i
      exact (TopologicalSpace.Opens.mem_map).1 (h i)
  let transportedSectionMap (q : ℕ) (t : Fin (q + 1) ↪o Fin 6) :
      Σ M : Module ℂ ↑(G.obj (op (⨅ j : Fin (q + 1), V (t j)))),
        letI : Module ℂ ↑(F.obj (op (⨅ j : Fin (q + 1), U (t j)))) :=
          (sourceSectionModule q t).isModule
        letI := M
        ↑(F.obj (op (⨅ j : Fin (q + 1), U (t j)))) →ₗ[ℂ]
          ↑(G.obj (op (⨅ j : Fin (q + 1), V (t j)))) := by
    let motive := fun W : Opens (TopCat.of (ComplexPoint Y)) =>
      Σ M : Module ℂ ↑(G.obj (op W)),
        letI : Module ℂ ↑(F.obj (op (⨅ j : Fin (q + 1), U (t j)))) :=
          (sourceSectionModule q t).isModule
        letI := M
        ↑(F.obj (op (⨅ j : Fin (q + 1), U (t j)))) →ₗ[ℂ] ↑(G.obj (op W))
    let pair : motive ((Opens.map a).obj (⨅ j : Fin (q + 1), U (t j))) :=
      ⟨(targetSectionModule q t).isModule, linearComponent q t⟩
    exact Eq.ndrec (motive := motive) pair (inverseImageIntersection q t)
  let targetModules : ∀ q : ℕ, Module ℂ ↑(target.X q) := fun q => by
    letI (t : Fin (q + 1) ↪o Fin 6) : Module ℂ
        ↑(G.obj (op (⨅ j : Fin (q + 1), V (t j)))) := (transportedSectionMap q t).1
    exact (targetFamilies q).module ℂ
  let linearMaps : ∀ q : ℕ, ↑(source.X q) →ₗ[ℂ] ↑(target.X q) := fun q => by
    letI (t : Fin (q + 1) ↪o Fin 6) : Module ℂ
        ↑(F.obj (op (⨅ j : Fin (q + 1), U (t j)))) := (sourceSectionModule q t).isModule
    letI (t : Fin (q + 1) ↪o Fin 6) : Module ℂ
        ↑(G.obj (op (⨅ j : Fin (q + 1), V (t j)))) := (transportedSectionMap q t).1
    exact ((targetFamilies q).linearEquiv ℂ).symm.toLinearMap ∘ₗ
      LinearMap.piMap (fun t => (transportedSectionMap q t).2) ∘ₗ
        ((sourceFamilies q).linearEquiv ℂ).toLinearMap
  have ndrec_sigma_snd_apply : ∀ {Z : TopCat.{0}} (G : Z.Presheaf AddCommGrpCat.{0})
      {W₀ W₁ : Opens Z} (h : W₀ = W₁) {M : Type} {instA : AddCommGroup M} {instM : Module ℂ M}
      (N : Module ℂ ↑(G.obj (op W₀)))
      (l : @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) M ↑(G.obj (op W₀))
        instA.toAddCommMonoid _ instM N) (y : M),
      (Eq.ndrec (motive := fun W : Opens Z => Σ N : Module ℂ ↑(G.obj (op W)),
          @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) M ↑(G.obj (op W)) instA.toAddCommMonoid _ instM N)
          (⟨N, l⟩ : Σ N : Module ℂ ↑(G.obj (op W₀)),
            @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) M ↑(G.obj (op W₀))
              instA.toAddCommMonoid _ instM N) h).2 y =
        (G.map (eqToHom h.symm : W₁ ⟶ W₀).op).hom (l y) := by
    intro Z G W₀ W₁ h M instA instM N l y
    subst h
    simp
  -- the transported linear maps have the comparison's degree maps as underlying additive maps
  let linearMap_apply_proof : ∀ (q : ℕ) (x : ↑(source.X q)),
      linearMaps q x = (orderedCechUnitDegreeMap k q).hom x := fun q x => by
    have hdeg : AddCommGrpCat.ofHom (linearMaps q).toAddMonoidHom =
        orderedCechUnitDegreeMap k q := by
      let unitAb := (SheafOfModules.toSheaf _).map
        ((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L)
      let Q := ((SheafOfModules.toSheaf _).obj ((SheafOfModules.pullback φ_Y).obj L)).obj
      have hI : ∀ t : Fin (q + 1) ↪o Fin 6,
          (Opens.map a).obj (⨅ j, U (t j)) = ⨅ j, (Opens.map a).obj (U (t j)) := by
        intro t
        apply Opens.ext
        ext z
        rw [TopologicalSpace.Opens.map_coe, TopologicalSpace.Opens.coe_iInf,
          TopologicalSpace.Opens.coe_iInf]
        simp only [Set.mem_preimage, Set.mem_iInter]
        constructor
        · intro h i
          exact (TopologicalSpace.Opens.mem_map).2 (h i)
        · intro h i
          exact (TopologicalSpace.Opens.mem_map).1 (h i)
      let r : ∀ t : Fin (q + 1) ↪o Fin 6,
          (⨅ j, (Opens.map a).obj (U (t j))) ⟶ (Opens.map a).obj (⨅ j, U (t j)) :=
        fun t => eqToHom (hI t).symm
      let α : F ⟶ (Opens.map a).op ⋙ Q := unitAb.hom
      have hG : ∀ (n : ℕ) (x : Fin (n + 1) → Fin 6),
          IsIso (piComparison (Opens.map a) fun j ↦ U (x j)) := by
        intro n x
        refine ⟨homOfLE ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
        classical
        have key : (Finset.univ.inf fun j => U (x j)) ≤ ∏ᶜ fun j => U (x j) :=
          leOfHom (Pi.lift fun j => homOfLE (Finset.inf_le (Finset.mem_univ j)))
        intro p hp
        apply key
        rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
        simp only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_pos, Set.iInf_eq_iInter,
          Set.mem_iInter, Function.comp_apply, SetLike.mem_coe]
        exact fun j => leOfHom (Pi.π (fun j => (Opens.map a).obj (U (x j))) j) hp
      refine Eq.trans ?_ (orderedCechDegreeSquare a F Q α U hG q
        (fun t => (Q.map (r t).op).hom.comp (α.app (op (⨅ j, U (t j)))).hom) r
        (fun _ _ => rfl))
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
      refine congrArg (orderedCechDegreeIso Q (fun i => (Opens.map a).obj (U i)) q).hom.hom
        (funext fun t => ?_)
      exact ndrec_sigma_snd_apply Q (hI t) _ _ _
    exact ConcreteCategory.congr_hom hdeg x
  exact
    { sourceModules := sourceModules
      targetModules := targetModules
      linearMaps := linearMaps
      linearMap_apply := linearMap_apply_proof }

/-- The actual algebraic alternating differential respects the exported complex scalars. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.ordered_cech_algebraic_differential_complex_linear"]
theorem orderedCechAlgebraicDifferentialComplexLinear (k : ℤ) (q : ℕ) (c : ℂ)
    (x : ↑((orderedCechUnitDegreeFamily k).source.X q)) :
    ((orderedCechUnitDegreeFamily k).source.d q (q + 1)).hom
        (@SMul.smul ℂ _ ((orderedCechUnitDegreeFamily k).sourceModules q).toSMul c x) =
      @SMul.smul ℂ _ ((orderedCechUnitDegreeFamily k).sourceModules (q + 1)).toSMul c
        (((orderedCechUnitDegreeFamily k).source.d q (q + 1)).hom x) := by
  let gradedC := fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n
  let P : Scheme.{0} := Proj gradedC
  let L : P.Modules := Proj.twistingSheaf gradedC k
  let F_sh : CategoryTheory.Sheaf (Opens.grothendieckTopology P.toTopCat) AddCommGrpCat.{0} :=
    (SheafOfModules.toSheaf P.ringCatSheaf).obj L
  let U : Fin 6 → Opens P.toTopCat := fun i => Proj.basicOpen gradedC (MvPolynomial.X i)
  let cg : Γ(P, ⊤) := Scheme.Hom.appTop (Proj.toSpecCoeff gradedC)
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
  let m := (SheafOfModules.toSheaf P.ringCatSheaf).map (L.globalSectionsSmul cg)
  let act (V : P.Opens) (y : ↑(L.val.obj (op V))) : ↑(L.val.obj (op V)) :=
    (show P.ringCatSheaf.obj.obj (op V) from P.presheaf.map V.leTop.op cg) • y
  have hm (V : P.Opens) (y : ↑(L.val.obj (op V))) :
      (m.hom.app (op V)).hom y = act V y := by
    have h := Scheme.Modules.globalSectionsSmul_app L cg V
    change ((L.globalSectionsSmul cg).app V).hom y = _
    rw [h]
    rfl
  have key : ∀ (n : ℕ) (z : ↑((orderedCechUnitDegreeFamily k).source.X n)),
      @SMul.smul ℂ _ ((orderedCechUnitDegreeFamily k).sourceModules n).toSMul c z =
        (((strictMonoCechComplexFunctor U).map m.hom).f n).hom z := by
    intro n z
    let e := orderedCechDegreeIso F_sh.obj U n
    have hinj : Function.Injective e.inv.hom :=
      (ConcreteCategory.bijective_of_isIso e.inv).1
    apply hinj
    funext t
    let w : ∀ t' : Fin (n + 1) ↪o Fin 6, F_sh.obj.obj (op (⨅ j : Fin (n + 1), U (t' j))) :=
      fun t' => act _ (e.inv.hom z t')
    have hw : @SMul.smul ℂ _ ((orderedCechUnitDegreeFamily k).sourceModules n).toSMul c z =
        e.hom.hom w := by
      change e.hom.hom _ = e.hom.hom w
      refine congrArg e.hom.hom (funext fun t' => ?_)
      let S : RingCat.of ℂ ⟶ P.ringCatSheaf.obj.obj (op (⨅ j : Fin (n + 1), U (t' j))) :=
        (forget₂ CommRingCat RingCat).map ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
          Scheme.Hom.appTop (Proj.toSpecCoeff gradedC) ≫
          P.presheaf.map (homOfLE (show (⨅ j : Fin (n + 1), U (t' j)) ≤ ⊤ from le_top)).op)
      have h0 := ModuleCat.restrictScalars.smul_def (RingCat.Hom.hom S)
        (M := L.val.obj (op (⨅ j : Fin (n + 1), U (t' j)))) c (e.inv.hom z t')
      have hS : RingCat.Hom.hom S c =
          (show P.ringCatSheaf.obj.obj (op (⨅ j : Fin (n + 1), U (t' j))) from
            P.presheaf.map (Opens.leTop _).op cg) := rfl
      refine Eq.trans h0 ?_
      exact congrArg (fun s : P.ringCatSheaf.obj.obj (op (⨅ j : Fin (n + 1), U (t' j))) =>
        (s • (show ↑(L.val.obj (op (⨅ j : Fin (n + 1), U (t' j)))) from e.inv.hom z t') :
          ↑(L.val.obj (op (⨅ j : Fin (n + 1), U (t' j)))))) hS
    have hL : e.inv.hom (e.hom.hom w) = w := ConcreteCategory.congr_hom e.hom_inv_id w
    let ρ : (op (∏ᶜ fun j : Fin (n + 1) => U (t j))) ⟶ op (⨅ j : Fin (n + 1), U (t j)) :=
      (homOfLE (Pi.lift (fun j => homOfLE (iInf_le (fun i => U (t i)) j)) :
        (⨅ i, U (t i)) ⟶ ∏ᶜ fun j => U (t j)).le).op
    let π' := TauCeti.CategoryTheory.strictMonoCechComplexπ U F_sh.obj
      (⟨t, t.strictMono⟩ : {a : Fin (n + 1) → Fin 6 // StrictMono a})
    have h1 : ((strictMonoCechComplexFunctor U).map m.hom).f n ≫ π' ≫ F_sh.obj.map ρ =
        π' ≫ F_sh.obj.map ρ ≫ m.hom.app _ := by
      rw [← Category.assoc, TauCeti.CategoryTheory.strictMonoCechComplexFunctor_map_f_π,
        Category.assoc, m.hom.naturality]
    have hR : e.inv.hom ((((strictMonoCechComplexFunctor U).map m.hom).f n).hom z) t = w t :=
      (ConcreteCategory.congr_hom h1 z).trans (hm _ _)
    rw [hw, hL]
    exact hR.symm
  rw [key q x, key (q + 1)]
  exact ConcreteCategory.congr_hom (((strictMonoCechComplexFunctor U).map m.hom).comm q (q + 1)) x




/-- The native complex module on the homology of the fixed algebraic ordered Čech complex. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.ordered_cech_algebraic_homology_module", instance_reducible]
noncomputable def orderedCechAlgebraicHomologyModule (k : ℤ) (q : ℕ) :
    Module ℂ ↑((orderedCechUnitDegreeFamily k).source.homology q) := by
  let D := orderedCechUnitDegreeFamily k
  exact Module.compHom ↑(D.source.homology q)
    (scalarChainHomologyEndRingHom D.source D.sourceModules
    (fun i j hij => by
      have hj : j = i + 1 := by
        simpa [ComplexShape.up, ComplexShape.up'] using hij.symm
      subst j
      intro c x
      let : Module ℂ ↑(D.source.X i) := D.sourceModules i
      let : Module ℂ ↑(D.source.X (i + 1)) := D.sourceModules (i + 1)
      exact orderedCechAlgebraicDifferentialComplexLinear k i c x) q)














end HodgeAtoms
