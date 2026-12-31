module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_marks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_side_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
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


/-- Pulling back along a map the inverse of the identity comparison, then applying the triangle
comparison of the right unit cell, is the identity. -/
theorem bigJFixed_right_unit_triangle {M B : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hB : IsDeligneMumford B) (l : StackInGroupoids.Hom B M) (A : D[M]) :
    (dmStackDerivedPullback l hM hB).mapIso ((dmDerivedPullbackIdentityIso M hM).app A).symm ≪≫
      (dmEtaleDerivedTriangleComparison (𝟙 M.toSchPseudofunctor) l l
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) l) hM hM hB).app A = Iso.refl _ := by
  have h := congrArg (fun e => e.hom.app A) (dmEtaleDerivedPullbackRightUnit hM hB l)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at h
  have hs : (dmEtaleDerivedTriangleComparison (𝟙 M.toSchPseudofunctor) l l
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) l) hM hM hB).hom.app A =
      ((dmDerivedPullbackCompIso (𝟙 M.toSchPseudofunctor) l hM hM hB).symm ≪≫
        dmEtaleDerivedTwoMorphism hM hB
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) l)).hom.app A := by
    rw [dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2]
  ext1
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    Iso.refl_hom]
  rw [hs]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [h]
  simp only [Iso.inv_hom_id_app_assoc]
  exact (congrArg (fun k => (dmStackDerivedPullback l hM hB).map
      ((dmDerivedPullbackIdentityIso M hM).inv.app A) ≫ k) (Category.comp_id _)).trans
    (((dmStackDerivedPullback l hM hB).map_comp _ _).symm.trans
      ((congrArg (dmStackDerivedPullback l hM hB).map
        ((dmDerivedPullbackIdentityIso M hM).inv_hom_id_app A)).trans
        ((dmStackDerivedPullback l hM hB).map_id _)))

variable {F Y : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)} (i : F.over ⟶ Y.over)
    (T : PrestableTheory F m β) (μ : T.CurveModel)
    (hQ : IsSeparatedDMFiniteType M(F,m,β))
    (AF : RelativeDmCotangentPresentation (schemeStackMap F.structureMap))
    (Z : D[schemeStack Y.scheme])
    (R₀ : Retract (complexDual (AF.cotangentObject (SDM F.scheme) (SDM base).isAlgebraicStack))
      ((dmStackDerivedPullback (schemeStackMap i.left) (SDM Y.scheme) (SDM F.scheme)).obj Z))
    {B : StackOver base} (hB : IsSeparatedDMFiniteType B) (g : StackOver.Hom B M(F,m,β))
    {A' : D[B.X]}
    (u₂ : A' ≅ (dmStackDerivedPullback g.left T.theory.hM hB.1).obj
      ((R*(fst(T.p,T.q),T.theory.hM,T.theory.hU)).obj
        ((dmStackDerivedPullback (T.theory.F.vcomp (schemeStackMap i.left)) (SDM Y.scheme)
          T.theory.hU).obj Z)))
    (w : ∀ (j : Fin m) (t : StackInGroupoids.Hom B.X (schemeStack Y.scheme)),
      Cell(B.X,schemeStack Y.scheme;
        g.left.vcomp (value(F,m,β,j).vcomp (schemeStackMap i.left)), t) →
        (A' ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hB.1).obj Z))

include hQ in
seal stableMapDMRealization in
/-- The centre of the product on the ordered part. The sections of the tangent complex of the
fixed target on the moduli stack of the fixed target have a value at every mark that satisfies
the evaluation identity with zero moving part, and the pullback of this value to the ordered
part is the value of the ambient sections of the ordered part on the pulled back summand,
restricted to the fixed target in the coordinate of its power. -/
theorem bigJFixed_class_centre
    (hw : bigJFixed_model_marks hB Z i g A' w T μ (T.theory.F.vcomp (schemeStackMap i.left)) u₂)
    {P C : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (hC : IsDeligneMumford C)
    (y : StackInGroupoids.Hom P M(F,m,β).X) (h : StackInGroupoids.Hom B.X P)
    (c₁ : Cell(B.X,M(F,m,β).X; h.vcomp y,g.left))
    (q : Fin m → StackInGroupoids.Hom P (schemeStack F.scheme))
    (pr : Fin m → StackInGroupoids.Hom C (schemeStack F.scheme))
    (uB : StackInGroupoids.Hom B.X C)
    (ε : ∀ j, Cell(P,schemeStack F.scheme; y.vcomp value(F,m,β,j),q j))
    (η : ∀ j, Cell(B.X,schemeStack F.scheme; h.vcomp (q j),uB.vcomp (pr j))) :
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
    ∀ (Θ : V₂ ≅ complexDual X₂),
    bigJFixed_curve_recovery T.theory AF (Iso.refl K) Θ →
    ∃ k₂ : V₂ ⊞ (0 : D[M₀]) ≅ V₂, (biprod.inl : V₂ ⟶ V₂ ⊞ (0 : D[M₀])) ≫ k₂.hom = 𝟙 V₂ ∧
    ∃ a₂ : ∀ j : Fin m, X₂ ⟶
        (dmStackDerivedPullback value(F,m,β,j) (SDM F.scheme) T.theory.hM).obj (complexDual K),
      (∀ j : Fin m, ∃ dt : Cell(M₀,schemeStack base;
          value(F,m,β,j).vcomp (schemeStackMap F.structureMap), T.p.vcomp T.theory.b),
        pullbackToDual T.theory.hM (SDM F.scheme) value(F,m,β,j) K ≫
            complexDualMap (a₂ j) ≫
            Θ.inv ≫ ((biprod.inl : V₂ ⟶ V₂ ⊞ (0 : D[M₀])) ≫ k₂.hom ≫ T.theory.pot.morphism) =
          (RelativeDmCotangentDescent (SDM F.scheme) T.theory.hM (SDM base).isAlgebraicStack
            T.theory.hB (schemeStackMap F.structureMap) T.p value(F,m,β,j) T.theory.b dt AF
            T.theory.pot.presentation).val) ∧
      ∀ (j : Fin m) (ζ' : Cell(B.X,schemeStack Y.scheme;
          g.left.vcomp (value(F,m,β,j).vcomp (schemeStackMap i.left)),
          (uB.vcomp (pr j)).vcomp (schemeStackMap i.left))),
        (dmStackDerivedPullback h hP hB.1).map
            ((dmStackDerivedPullback y T.theory.hM hP).map (a₂ j) ≫
              ((dmDerivedPullbackCompIso value(F,m,β,j) y (SDM F.scheme) T.theory.hM hP).symm ≪≫
                dmEtaleDerivedTwoMorphism (SDM F.scheme) hP (ε j)).hom.app (complexDual K)) ≫
          (dmEtaleDerivedTriangleComparison (q j) h (uB.vcomp (pr j)) (η j) hP (SDM F.scheme)
            hB.1).hom.app (complexDual K) ≫
          (dmDerivedPullbackCompIso (pr j) uB (SDM F.scheme) hC hB.1).hom.app (complexDual K) =
        (dmEtaleDerivedTriangleComparison y h g.left c₁ hP T.theory.hM hB.1).hom.app X₂ ≫
          ((Rs.map (dmStackDerivedPullback g.left T.theory.hM hB.1)).trans u₂.symm.retract).i ≫
          (w j ((uB.vcomp (pr j)).vcomp (schemeStackMap i.left)) ζ' ≫
            (dmDerivedPullbackCompIso (schemeStackMap i.left) (uB.vcomp (pr j)) (SDM Y.scheme)
              (SDM F.scheme) hB.1).hom.app Z ≫
            (dmDerivedPullbackCompIso (pr j) uB (SDM F.scheme) hC hB.1).hom.app
              ((dmStackDerivedPullback (schemeStackMap i.left) (SDM Y.scheme) (SDM F.scheme)).obj Z)) ≫
          (dmStackDerivedPullback uB hC hB.1).map
            ((dmStackDerivedPullback (pr j) (SDM F.scheme) hC).map R₀.r) := by
  intro K M₀ U π X₂ V₂ Fa A Rs Θ recov
  obtain ⟨k₂,hk₂,v,hv,H⟩ := bigJFixed_centre_marks i T μ hQ AF Z R₀ Θ recov
  let x : StackOver.Hom M(F,m,β) M(F,m,β) := 𝟙 M(F,m,β).toOver
  let ζ := fun j : Fin m => Bicategory.leftUnitor (B := SchPseudofunctor.{0})
    (value(F,m,β,j).vcomp (schemeStackMap i.left))
  refine ⟨k₂,hk₂,fun j => Rs.i ≫ v j (value(F,m,β,j).vcomp (schemeStackMap i.left)) (ζ j) ≫
      (dmDerivedPullbackCompIso (schemeStackMap i.left) value(F,m,β,j) (SDM Y.scheme)
        (SDM F.scheme) T.theory.hM).hom.app Z ≫
      (dmStackDerivedPullback value(F,m,β,j) (SDM F.scheme) T.theory.hM).map R₀.r,
    fun j => H j (ζ j), ?_⟩
  intro j ζ'
  let c : Cell(B.X,M₀; g.left.vcomp x.left,g.left) :=
    Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g.left
  have δ : Cell(B.X,schemeStack F.scheme; g.left.vcomp value(F,m,β,j),uB.vcomp (pr j)) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₁.symm value(F,m,β,j) ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) h y value(F,m,β,j) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) h (ε j) ≪≫ η j
  have ηY : Cell(B.X,schemeStack Y.scheme; g.left.vcomp (value(F,m,β,j).vcomp (schemeStackMap i.left)),
      (uB.vcomp (pr j)).vcomp (schemeStackMap i.left)) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) g.left value(F,m,β,j) (schemeStackMap i.left)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) δ (schemeStackMap i.left)
  have hm := bigJFixed_marked_side_value hQ hB Z i x g g.left c T μ Fa _ u₂ v w hv hw hP hC
    (schemeStackMap i.left) value(F,m,β,j) y h (q j) (pr j) uB c₁ (ε j) (η j) δ j (ζ j) ζ' ηY
    R₀.r Rs (Iso.refl ((dmStackDerivedPullback y T.theory.hM hP).obj X₂))
  extract_lets e a at hm
  have he0 := bigJFixed_right_unit_triangle T.theory.hM hB.1 g.left A
  have he : e = u₂.symm :=
    (Iso.trans_assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≪≫ u₂.symm) he0).trans (Iso.refl_trans _))
  rw [he] at hm
  simp only [Iso.refl_hom, Category.id_comp, Functor.mapIso_refl, Iso.refl_trans, Iso.app_hom] at hm
  exact hm

end HodgeAtoms.Stack
