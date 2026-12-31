module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_seed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seed_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] Abelian.hasFiniteBiproducts Limits.hasBinaryBiproducts_of_finite_biproducts

open CategoryTheory.Limits Opposite MarkedCurveSections
open scoped ZeroObject
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

/-- A map pulled back along the identity and brought back by the unit
comparisons is the map itself. -/
theorem bigJFixed_unit_value {M Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (t : StackInGroupoids.Hom M Y) (Z : D[Y]) {A : D[M]}
    (mv : A ⟶ (dmStackDerivedPullback t hY hM).obj Z) :
    ((dmDerivedPullbackIdentityIso M hM).app A).symm.hom ≫
      (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) hM hM).map mv ≫
      ((dmDerivedPullbackCompIso t (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) hY hM hM).symm ≪≫
        dmEtaleDerivedTwoMorphism hY hM (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t)).hom.app Z =
      mv := by
  have h := congrArg (fun e => e.hom.app Z) (dmEtaleDerivedPullbackLeftUnit hY hM t)
  have hl : (dmEtaleDerivedTwoMorphism hY hM (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t)).hom.app Z =
      (dmDerivedPullbackCompIso t (𝟙 M.toSchPseudofunctor) hY hM hM).hom.app Z ≫
        (dmDerivedPullbackIdentityIso M hM).hom.app ((dmStackDerivedPullback t hY hM).obj Z) := by
    simpa using h
  have hl' : (dmEtaleDerivedTwoMorphism hY hM (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t)).hom.app Z =
      (dmDerivedPullbackCompIso t (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) hY hM hM).hom.app Z ≫
        (dmDerivedPullbackIdentityIso M hM).hom.app ((dmStackDerivedPullback t hY hM).obj Z) := hl
  have hn := (dmDerivedPullbackIdentityIso M hM).inv.naturality mv
  rw [Functor.id_map] at hn
  simp only [Iso.symm_hom, Iso.app_inv, Iso.trans_hom, NatTrans.comp_app]
  rw [hl', ← Category.assoc ((dmDerivedPullbackIdentityIso M hM).inv.app A), ← hn]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

variable {F Y : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)} (i : F.over ⟶ Y.over)
    (T : PrestableTheory F m β) (μ : T.CurveModel)
    (hQ : IsSeparatedDMFiniteType M(F,m,β))
    (AF : RelativeDmCotangentPresentation (schemeStackMap F.structureMap))
    (Z : D[schemeStack Y.scheme])
    (R₀ : Retract (complexDual (AF.cotangentObject (SDM F.scheme) (SDM base).isAlgebraicStack))
      ((dmStackDerivedPullback (schemeStackMap i.left) (SDM Y.scheme) (SDM F.scheme)).obj Z))

seal stableMapDMRealization in
/-- The centre of the product in the coordinates of the ambient target. On the
moduli stack of the fixed target, the sections of the tangent complex of the
fixed target are a retract of the sections of the ambient complex `Z`, the
ambient sections carry the marked values of the curve model, and the value of
a fixed section at a mark, written through the ambient value and the
retraction, satisfies the evaluation identity with zero moving part. -/
theorem bigJFixed_centre_marks :
    let K := AF.cotangentObject (SDM F.scheme) (SDM base).isAlgebraicStack
    let M₀ := M(F,m,β).X
    let U := twoFibreProductStack T.p T.q
    let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
    let X₂ := (R*(π,T.theory.hM,T.theory.hU)).obj
      ((dmStackDerivedPullback T.theory.F (SDM F.scheme) T.theory.hU).obj (complexDual K))
    let V₂ := DerivedCategory.Q.obj T.theory.pot.resolution
    let Fa : StackInGroupoids.Hom U (schemeStack Y.scheme) :=
      T.theory.F.vcomp (schemeStackMap i.left)
    let A := (R*(π,T.theory.hM,T.theory.hU)).obj
      ((dmStackDerivedPullback Fa (SDM Y.scheme) T.theory.hU).obj Z)
    let Rs : Retract X₂ A := ((R₀.map (dmStackDerivedPullback T.theory.F (SDM F.scheme) T.theory.hU)).trans
      ((dmDerivedPullbackCompIso (schemeStackMap i.left) T.theory.F (SDM Y.scheme) (SDM F.scheme)
        T.theory.hU).app Z).symm.retract).map (R*(π,T.theory.hM,T.theory.hU))
    let x : StackOver.Hom M(F,m,β) M(F,m,β) := 𝟙 M(F,m,β).toOver
    let u₁ : A ≅ (dmStackDerivedPullback x.left T.theory.hM hQ.1).obj A :=
      ((dmDerivedPullbackIdentityIso M₀ T.theory.hM).app A).symm
    ∀ (Θ : V₂ ≅ complexDual X₂),
    bigJFixed_curve_recovery T.theory AF (Iso.refl K) Θ →
    ∃ k₂ : V₂ ⊞ (0 : D[M₀]) ≅ V₂, (biprod.inl : V₂ ⟶ V₂ ⊞ (0 : D[M₀])) ≫ k₂.hom = 𝟙 V₂ ∧
    ∃ v : ∀ (j : Fin m) (t : StackInGroupoids.Hom M₀ (schemeStack Y.scheme)),
        Cell(M₀,schemeStack Y.scheme; x.left.vcomp (value(F,m,β,j).vcomp (schemeStackMap i.left)), t) →
          (A ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z),
      bigJFixed_model_marks hQ Z i x A v T μ Fa u₁ ∧
      ∀ (j : Fin m)
        (ζ : Cell(M₀,schemeStack Y.scheme;
          x.left.vcomp (value(F,m,β,j).vcomp (schemeStackMap i.left)),
          value(F,m,β,j).vcomp (schemeStackMap i.left))),
      ∃ dt : Cell(M₀,schemeStack base; value(F,m,β,j).vcomp (schemeStackMap F.structureMap),
          T.p.vcomp T.theory.b),
        pullbackToDual T.theory.hM (SDM F.scheme) value(F,m,β,j) K ≫
            complexDualMap (Rs.i ≫ v j (value(F,m,β,j).vcomp (schemeStackMap i.left)) ζ ≫
              (dmDerivedPullbackCompIso (schemeStackMap i.left) value(F,m,β,j) (SDM Y.scheme)
                (SDM F.scheme) T.theory.hM).hom.app Z ≫
              (dmStackDerivedPullback value(F,m,β,j) (SDM F.scheme) T.theory.hM).map R₀.r) ≫
            Θ.inv ≫ ((biprod.inl : V₂ ⟶ V₂ ⊞ (0 : D[M₀])) ≫ k₂.hom ≫ T.theory.pot.morphism) =
          (RelativeDmCotangentDescent (SDM F.scheme) T.theory.hM (SDM base).isAlgebraicStack
            T.theory.hB (schemeStackMap F.structureMap) T.p value(F,m,β,j) T.theory.b dt AF
            T.theory.pot.presentation).val := by
  intro K M₀ U π X₂ V₂ Fa A Rs x u₁ Θ recov
  have H := fun j => bigJFixed_actual_mark μ j
  choose r b hr hε using H
  let ε := fun j => (hε j).some
  let s := fun j => pulledCurveSection T.p (r j) (b j)
  let c := fun j => pulledCurveSection_over T.p (r j) (b j)
  let η' : ∀ j, Cell(M₀,schemeStack Y.scheme; (s j).vcomp Fa,
      value(F,m,β,j).vcomp (schemeStackMap i.left)) := fun j =>
    (Bicategory.associator (B := SchPseudofunctor.{0}) (s j) T.theory.F (schemeStackMap i.left)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (ε j) (schemeStackMap i.left)
  let mv := fun j => mapValue T.theory.hM T.theory.hU (SDM Y.scheme) π Fa (s j) (c j) (η' j) Z
  let v : ∀ (j : Fin m) (t : StackInGroupoids.Hom M₀ (schemeStack Y.scheme)),
      Cell(M₀,schemeStack Y.scheme; x.left.vcomp (value(F,m,β,j).vcomp (schemeStackMap i.left)), t) →
        (A ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z) := fun j t ζ =>
    u₁.hom ≫ (dmStackDerivedPullback x.left T.theory.hM hQ.1).map (mv j) ≫
      ((dmDerivedPullbackCompIso (value(F,m,β,j).vcomp (schemeStackMap i.left)) x.left (SDM Y.scheme)
        T.theory.hM hQ.1).symm ≪≫ dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z
  refine ⟨(isoBiprodZero (isZero_zero D[M₀])).symm, biprod.inl_fst, v, ?_, ?_⟩
  · exact (bigJFixed_model_marks_iff hQ Z i x A v T μ Fa u₁).mpr fun j =>
      ⟨s j, c j, η' j, hr j, fun t ζ => rfl⟩
  · intro j ζ
    obtain ⟨a, ha⟩ := pulledCurveSection_marking T.p (r j) (b j)
    obtain ⟨dt, hmark⟩ := bigJFixed_seed_mark T.theory AF (Iso.refl K) Θ recov (s j) (c j) (r j) (b j)
      a ha (ε j)
    refine ⟨dt, ?_⟩
    have hζ : ζ = Bicategory.leftUnitor (B := SchPseudofunctor.{0})
        (value(F,m,β,j).vcomp (schemeStackMap i.left)) := Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)
    have hv : v j (value(F,m,β,j).vcomp (schemeStackMap i.left)) ζ = mv j := by
      rw [hζ]
      exact bigJFixed_unit_value T.theory.hM (SDM Y.scheme) _ Z (mv j)
    have hval := bigJFixed_centre_value (SDM Y.scheme) (SDM F.scheme) T.theory.hU T.theory.hM
      (schemeStackMap i.left) π T.theory.F (s j) (c j) (ε j) (η' j) Z R₀
    have ha₂ : Rs.i ≫ v j (value(F,m,β,j).vcomp (schemeStackMap i.left)) ζ ≫
        (dmDerivedPullbackCompIso (schemeStackMap i.left) value(F,m,β,j) (SDM Y.scheme)
          (SDM F.scheme) T.theory.hM).hom.app Z ≫
        (dmStackDerivedPullback value(F,m,β,j) (SDM F.scheme) T.theory.hM).map R₀.r =
        mapValue T.theory.hM T.theory.hU (SDM F.scheme) π T.theory.F (s j) (c j) (ε j)
          (complexDual K) := by
      rw [hv]
      exact hval.symm
    have hk : (biprod.inl : V₂ ⟶ V₂ ⊞ (0 : D[M₀])) ≫
        (isoBiprodZero (isZero_zero D[M₀])).symm.hom ≫ T.theory.pot.morphism =
        T.theory.pot.morphism := by
      erw [← Category.assoc, biprod.inl_fst, Category.id_comp]
    erw [ha₂, hk, hmark, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

end HodgeAtoms.Stack
