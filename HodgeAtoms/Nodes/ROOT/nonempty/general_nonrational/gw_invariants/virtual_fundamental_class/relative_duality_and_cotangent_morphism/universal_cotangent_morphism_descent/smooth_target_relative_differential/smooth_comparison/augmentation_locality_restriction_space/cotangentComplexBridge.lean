module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplex
import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseCotangentSheafification
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open PresheafOfModulesOfCommRing.DifferentialsConstruction

universe w

/-- Degreewise ring equivalence between the `n`-th stage of the presheaf polynomial
comonad resolution of `φ : A ⟶ B` at `U` and the `n`-th stage of the StacksFrontier
sectionwise `standardTower` at `U`. -/
private def presheafResolutionTowerEquiv
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B) (U : Cᵒᵖ) :
    ∀ n : ℕ,
      ((((Adjunction.adjunctionOfEquivLeft
            (PresheafPolynomial.homEquiv A.obj)
            (PresheafPolynomial.homEquiv_natural A.obj)).toComonad.resolutionStage n).obj
          (Under.mk φ.hom)).right.obj U) ≃+*
        Stacks.CommAlgCat.standardTower.{w, w} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra.{w, w, w} J φ U) n :=
  Nat.rec (RingEquiv.refl _) fun _ ih =>
    (MvPolynomial.renameEquiv (A.obj.obj U) ih.toEquiv).toRingEquiv

/-- Naturality in `U`, face compatibility, and degeneracy compatibility for
`presheafResolutionTowerEquiv`. -/
private theorem presheafResolutionTowerEquiv_compat
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B) :
    let Gpre : Comonad (Under A.obj) :=
      (Adjunction.adjunctionOfEquivLeft
        (PresheafPolynomial.homEquiv A.obj)
        (PresheafPolynomial.homEquiv_natural A.obj)).toComonad
    let stage (n : ℕ) : Under A.obj := (Gpre.resolutionStage n).obj (Under.mk φ.hom)
    let sAlg (U : Cᵒᵖ) : CommAlgCat.{w} (A.obj.obj U) :=
      Stacks.CategoryTheory.Sheaf.sectionsAlgebra.{w, w, w} J φ U
    let te (U : Cᵒᵖ) (n : ℕ) := presheafResolutionTowerEquiv φ U n
    (∀ (n : ℕ) {U V : Cᵒᵖ} (g : U ⟶ V) (p : (stage n).right.obj U),
      te V n ((stage n).right.map g p) =
        Stacks.CommAlgCat.standardTowerMap.{w, w, w}
          (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare.{w, w, w} J φ g) n
          (te U n p)) ∧
    (∀ (n : ℕ) (j : Fin (n + 1)) (U : Cᵒᵖ) (p : (stage (n + 1)).right.obj U),
      te U n (((Gpre.resolutionFace n j).app (Under.mk φ.hom)).right.app U p) =
        Stacks.CommAlgCat.standardTowerFace.{w, w} (A.obj.obj U) (sAlg U) n j
          (te U (n + 1) p)) ∧
    (∀ (n : ℕ) (j : Fin (n + 1)) (U : Cᵒᵖ) (p : (stage (n + 1)).right.obj U),
      te U (n + 2) (((Gpre.resolutionDegeneracy n j).app (Under.mk φ.hom)).right.app U p) =
        Stacks.CommAlgCat.standardTowerDegeneracy.{w, w} (A.obj.obj U) (sAlg U) n j
          (te U (n + 1) p)) := by
  intro Gpre stage sAlg te
  let tower (U : Cᵒᵖ) (n : ℕ) : CommAlgCat.{w} (A.obj.obj U) :=
    Stacks.CommAlgCat.standardTower.{w, w} (A.obj.obj U) (sAlg U) n
  have hte_C : ∀ (U : Cᵒᵖ) (n : ℕ) (a : A.obj.obj U),
      te U (n + 1) (MvPolynomial.C a) = algebraMap (A.obj.obj U) (tower U (n + 1)) a :=
    fun U n a => by
      change MvPolynomial.rename (te U n) (MvPolynomial.C a) = _
      rw [MvPolynomial.rename_C, Stacks.CommAlgCat.standardTower_algebraMap_succ]
  have hte_X : ∀ (U : Cᵒᵖ) (n : ℕ) (q : (stage n).right.obj U),
      te U (n + 1) (MvPolynomial.X q) =
        Stacks.CommAlgCat.standardTowerX.{w, w} (A.obj.obj U) (sAlg U) n (te U n q) :=
    fun U n q => MvPolynomial.rename_X _ q
  refine ⟨?_, ?_, ?_⟩
  · -- Naturality in `U`.
    intro n
    induction n with
    | zero => intro U V g p; rfl
    | succ n ih =>
      intro U V g p
      let lhs : (stage (n + 1)).right.obj U →+* tower V (n + 1) :=
        (te V (n + 1)).toRingHom.comp ((stage (n + 1)).right.map g).hom
      let rhs : (stage (n + 1)).right.obj U →+* tower V (n + 1) :=
        (Stacks.CommAlgCat.standardTowerMap.{w, w, w}
          (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare.{w, w, w} J φ g) (n + 1)).comp
          (te U (n + 1)).toRingHom
      change lhs p = rhs p
      suffices lhs = rhs by rw [this]
      apply MvPolynomial.ringHom_ext
      · intro a
        have h1 : ((stage (n + 1)).right.map g) (MvPolynomial.C a) =
            MvPolynomial.C ((A.obj.map g).hom a) := by
          change MvPolynomial.map (A.obj.map g).hom (MvPolynomial.rename _ (MvPolynomial.C a)) = _
          rw [MvPolynomial.rename_C, MvPolynomial.map_C]
        refine (congrArg (te V (n + 1)) h1).trans ?_
        refine (hte_C V n ((A.obj.map g).hom a)).trans ?_
        refine (Stacks.CommAlgCat.standardTower_algebraMap_succ.{w, w}
          (A.obj.obj V) (sAlg V) n _).trans ?_
        refine (Stacks.CommAlgCat.mvPolynomialMapRename_C
          (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare.{w, w, w} J φ g).base
          (Stacks.CommAlgCat.standardTowerMap.{w, w, w}
            (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare.{w, w, w} J φ g) n) a).symm.trans ?_
        exact congrArg (Stacks.CommAlgCat.mvPolynomialMapRename _ _)
          ((Stacks.CommAlgCat.standardTower_algebraMap_succ.{w, w}
            (A.obj.obj U) (sAlg U) n a).symm.trans (hte_C U n a).symm)
      · intro q
        have h1 : ((stage (n + 1)).right.map g) (MvPolynomial.X q) =
            MvPolynomial.X (((stage n).right.map g) q) := by
          change MvPolynomial.map (A.obj.map g).hom (MvPolynomial.rename _ (MvPolynomial.X q)) = _
          rw [MvPolynomial.rename_X, MvPolynomial.map_X]
          rfl
        refine (congrArg (te V (n + 1)) h1).trans ?_
        refine (hte_X V n _).trans ?_
        refine (congrArg MvPolynomial.X (ih g q)).trans ?_
        refine (Stacks.CommAlgCat.mvPolynomialMapRename_X
          (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare.{w, w, w} J φ g).base
          (Stacks.CommAlgCat.standardTowerMap.{w, w, w}
            (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare.{w, w, w} J φ g) n)
          (te U n q)).symm.trans ?_
        exact congrArg (Stacks.CommAlgCat.mvPolynomialMapRename _ _) (hte_X U n q).symm
  · -- Face compatibility.
    intro n
    induction n with
    | zero =>
      intro j U p
      fin_cases j
      let lhs : (stage 1).right.obj U →+* tower U 0 :=
        (te U 0).toRingHom.comp
          (((Gpre.resolutionFace 0 0).app (Under.mk φ.hom)).right.app U).hom
      let rhs : (stage 1).right.obj U →+* tower U 0 :=
        (Stacks.CommAlgCat.standardTowerFace.{w, w} (A.obj.obj U) (sAlg U) 0 0).hom.toRingHom.comp
          (te U 1).toRingHom
      change lhs p = rhs p
      suffices lhs = rhs by rw [this]
      apply MvPolynomial.ringHom_ext
      · intro a
        have h1 : (((Gpre.resolutionFace 0 0).app (Under.mk φ.hom)).right.app U) (MvPolynomial.C a) =
            (φ.hom.app U).hom a := by
          rw [Comonad.resolutionFace_zero_app]
          exact MvPolynomial.eval₂Hom_C _ _ a
        refine h1.trans ?_
        exact ((Stacks.CommAlgCat.standardTowerFace.{w, w}
          (A.obj.obj U) (sAlg U) 0 0).hom.commutes a).symm.trans
          (congrArg _ (hte_C U 0 a).symm)
      · intro q
        have h1 : (((Gpre.resolutionFace 0 0).app (Under.mk φ.hom)).right.app U) (MvPolynomial.X q) =
            q := by
          rw [Comonad.resolutionFace_zero_app]
          exact MvPolynomial.eval₂Hom_X' _ _ q
        refine h1.trans ?_
        exact (Stacks.CommAlgCat.standardTowerFace_zero_standardTowerX.{w, w}
          (A.obj.obj U) (sAlg U) 0 q).symm.trans (congrArg _ (hte_X U 0 q).symm)
    | succ n ih =>
      intro j U p
      refine Fin.cases ?_ ?_ j
      · let lhs : (stage (n + 2)).right.obj U →+* tower U (n + 1) :=
          (te U (n + 1)).toRingHom.comp
            (((Gpre.resolutionFace (n + 1) 0).app (Under.mk φ.hom)).right.app U).hom
        let rhs : (stage (n + 2)).right.obj U →+* tower U (n + 1) :=
          (Stacks.CommAlgCat.standardTowerFace.{w, w} (A.obj.obj U) (sAlg U) (n + 1) 0).hom.toRingHom.comp
            (te U (n + 2)).toRingHom
        change lhs p = rhs p
        suffices lhs = rhs by rw [this]
        apply MvPolynomial.ringHom_ext
        · intro a
          have h1 : (((Gpre.resolutionFace (n + 1) 0).app (Under.mk φ.hom)).right.app U)
              (MvPolynomial.C a) = MvPolynomial.C a := by
            rw [Comonad.resolutionFace_zero_app]
            exact MvPolynomial.eval₂Hom_C _ _ a
          refine (congrArg (te U (n + 1)) h1).trans ((hte_C U n a).trans ?_)
          exact ((Stacks.CommAlgCat.standardTowerFace.{w, w}
            (A.obj.obj U) (sAlg U) (n + 1) 0).hom.commutes a).symm.trans
            (congrArg _ (hte_C U (n + 1) a).symm)
        · intro q
          have h1 : (((Gpre.resolutionFace (n + 1) 0).app (Under.mk φ.hom)).right.app U)
              (MvPolynomial.X q) = q := by
            rw [Comonad.resolutionFace_zero_app]
            exact MvPolynomial.eval₂Hom_X' _ _ q
          refine (congrArg (te U (n + 1)) h1).trans ?_
          exact (Stacks.CommAlgCat.standardTowerFace_zero_standardTowerX.{w, w}
            (A.obj.obj U) (sAlg U) (n + 1) (te U (n + 1) q)).symm.trans
            (congrArg _ (hte_X U (n + 1) q).symm)
      · intro j'
        let lhs : (stage (n + 2)).right.obj U →+* tower U (n + 1) :=
          (te U (n + 1)).toRingHom.comp
            (((Gpre.resolutionFace (n + 1) j'.succ).app (Under.mk φ.hom)).right.app U).hom
        let rhs : (stage (n + 2)).right.obj U →+* tower U (n + 1) :=
          (Stacks.CommAlgCat.standardTowerFace.{w, w} (A.obj.obj U) (sAlg U) (n + 1) j'.succ).hom.toRingHom.comp
            (te U (n + 2)).toRingHom
        change lhs p = rhs p
        suffices lhs = rhs by rw [this]
        apply MvPolynomial.ringHom_ext
        · intro a
          have h1 : (((Gpre.resolutionFace (n + 1) j'.succ).app (Under.mk φ.hom)).right.app U)
              (MvPolynomial.C a) = MvPolynomial.C a := by
            rw [Comonad.resolutionFace_succ_app]
            exact MvPolynomial.eval₂Hom_C _ _ a
          refine (congrArg (te U (n + 1)) h1).trans ((hte_C U n a).trans ?_)
          exact ((Stacks.CommAlgCat.standardTowerFace.{w, w}
            (A.obj.obj U) (sAlg U) (n + 1) j'.succ).hom.commutes a).symm.trans
            (congrArg _ (hte_C U (n + 1) a).symm)
        · intro q
          have h1 : (((Gpre.resolutionFace (n + 1) j'.succ).app (Under.mk φ.hom)).right.app U)
              (MvPolynomial.X q) =
              MvPolynomial.X (((Gpre.resolutionFace n j').app (Under.mk φ.hom)).right.app U q) := by
            rw [Comonad.resolutionFace_succ_app]
            exact MvPolynomial.eval₂Hom_X' _ _ q
          refine (congrArg (te U (n + 1)) h1).trans ((hte_X U n _).trans ?_)
          refine (congrArg (Stacks.CommAlgCat.standardTowerX.{w, w} (A.obj.obj U) (sAlg U) n)
            (ih j' U q)).trans ?_
          refine (Stacks.CommAlgCat.polynomialComonad_map_standardTowerX.{w, w}
            (A.obj.obj U) (sAlg U)
            (Stacks.CommAlgCat.standardTowerFace.{w, w} (A.obj.obj U) (sAlg U) n j')
            (te U (n + 1) q)).symm.trans ?_
          rw [← Stacks.CommAlgCat.standardTowerFace_succ]
          exact congrArg _ (hte_X U (n + 1) q).symm
  · -- Degeneracy compatibility.
    intro n
    induction n with
    | zero =>
      intro j U p
      fin_cases j
      let lhs : (stage 1).right.obj U →+* tower U 2 :=
        (te U 2).toRingHom.comp
          (((Gpre.resolutionDegeneracy 0 0).app (Under.mk φ.hom)).right.app U).hom
      let rhs : (stage 1).right.obj U →+* tower U 2 :=
        (Stacks.CommAlgCat.standardTowerDegeneracy.{w, w} (A.obj.obj U) (sAlg U) 0 0).hom.toRingHom.comp
          (te U 1).toRingHom
      change lhs p = rhs p
      suffices lhs = rhs by rw [this]
      apply MvPolynomial.ringHom_ext
      · intro a
        have h1 : (((Gpre.resolutionDegeneracy 0 0).app (Under.mk φ.hom)).right.app U)
            (MvPolynomial.C a) = MvPolynomial.C a := by
          rw [Comonad.resolutionDegeneracy_zero_app]
          exact MvPolynomial.eval₂Hom_C _ _ a
        refine (congrArg (te U 2) h1).trans ((hte_C U 1 a).trans ?_)
        exact ((Stacks.CommAlgCat.standardTowerDegeneracy.{w, w}
          (A.obj.obj U) (sAlg U) 0 0).hom.commutes a).symm.trans
          (congrArg _ (hte_C U 0 a).symm)
      · intro q
        have h1 : (((Gpre.resolutionDegeneracy 0 0).app (Under.mk φ.hom)).right.app U)
            (MvPolynomial.X q) = MvPolynomial.X (MvPolynomial.X q) := by
          rw [Comonad.resolutionDegeneracy_zero_app]
          exact MvPolynomial.eval₂Hom_X' _ _ q
        refine (congrArg (te U 2) h1).trans ((hte_X U 1 (MvPolynomial.X q)).trans ?_)
        refine (congrArg (Stacks.CommAlgCat.standardTowerX.{w, w} (A.obj.obj U) (sAlg U) 1)
          (hte_X U 0 q)).trans ?_
        exact (Stacks.CommAlgCat.standardTowerDegeneracy_zero_standardTowerX.{w, w}
          (A.obj.obj U) (sAlg U) 0 (te U 0 q)).symm.trans (congrArg _ (hte_X U 0 q).symm)
    | succ n ih =>
      intro j U p
      refine Fin.cases ?_ ?_ j
      · let lhs : (stage (n + 2)).right.obj U →+* tower U (n + 3) :=
          (te U (n + 3)).toRingHom.comp
            (((Gpre.resolutionDegeneracy (n + 1) 0).app (Under.mk φ.hom)).right.app U).hom
        let rhs : (stage (n + 2)).right.obj U →+* tower U (n + 3) :=
          (Stacks.CommAlgCat.standardTowerDegeneracy.{w, w} (A.obj.obj U) (sAlg U) (n + 1) 0).hom.toRingHom.comp
            (te U (n + 2)).toRingHom
        change lhs p = rhs p
        suffices lhs = rhs by rw [this]
        apply MvPolynomial.ringHom_ext
        · intro a
          have h1 : (((Gpre.resolutionDegeneracy (n + 1) 0).app (Under.mk φ.hom)).right.app U)
              (MvPolynomial.C a) = MvPolynomial.C a := by
            rw [Comonad.resolutionDegeneracy_zero_app]
            exact MvPolynomial.eval₂Hom_C _ _ a
          refine (congrArg (te U (n + 3)) h1).trans ((hte_C U (n + 2) a).trans ?_)
          exact ((Stacks.CommAlgCat.standardTowerDegeneracy.{w, w}
            (A.obj.obj U) (sAlg U) (n + 1) 0).hom.commutes a).symm.trans
            (congrArg _ (hte_C U (n + 1) a).symm)
        · intro q
          have h1 : (((Gpre.resolutionDegeneracy (n + 1) 0).app (Under.mk φ.hom)).right.app U)
              (MvPolynomial.X q) = MvPolynomial.X (MvPolynomial.X q) := by
            rw [Comonad.resolutionDegeneracy_zero_app]
            exact MvPolynomial.eval₂Hom_X' _ _ q
          refine (congrArg (te U (n + 3)) h1).trans ((hte_X U (n + 2) (MvPolynomial.X q)).trans ?_)
          refine (congrArg (Stacks.CommAlgCat.standardTowerX.{w, w} (A.obj.obj U) (sAlg U) (n + 2))
            (hte_X U (n + 1) q)).trans ?_
          exact (Stacks.CommAlgCat.standardTowerDegeneracy_zero_standardTowerX.{w, w}
            (A.obj.obj U) (sAlg U) (n + 1) (te U (n + 1) q)).symm.trans
            (congrArg _ (hte_X U (n + 1) q).symm)
      · intro j'
        let lhs : (stage (n + 2)).right.obj U →+* tower U (n + 3) :=
          (te U (n + 3)).toRingHom.comp
            (((Gpre.resolutionDegeneracy (n + 1) j'.succ).app (Under.mk φ.hom)).right.app U).hom
        let rhs : (stage (n + 2)).right.obj U →+* tower U (n + 3) :=
          (Stacks.CommAlgCat.standardTowerDegeneracy.{w, w} (A.obj.obj U) (sAlg U) (n + 1) j'.succ).hom.toRingHom.comp
            (te U (n + 2)).toRingHom
        change lhs p = rhs p
        suffices lhs = rhs by rw [this]
        apply MvPolynomial.ringHom_ext
        · intro a
          have h1 : (((Gpre.resolutionDegeneracy (n + 1) j'.succ).app (Under.mk φ.hom)).right.app U)
              (MvPolynomial.C a) = MvPolynomial.C a := by
            rw [Comonad.resolutionDegeneracy_succ_app]
            exact MvPolynomial.eval₂Hom_C _ _ a
          refine (congrArg (te U (n + 3)) h1).trans ((hte_C U (n + 2) a).trans ?_)
          exact ((Stacks.CommAlgCat.standardTowerDegeneracy.{w, w}
            (A.obj.obj U) (sAlg U) (n + 1) j'.succ).hom.commutes a).symm.trans
            (congrArg _ (hte_C U (n + 1) a).symm)
        · intro q
          have h1 : (((Gpre.resolutionDegeneracy (n + 1) j'.succ).app (Under.mk φ.hom)).right.app U)
              (MvPolynomial.X q) =
              MvPolynomial.X (((Gpre.resolutionDegeneracy n j').app (Under.mk φ.hom)).right.app U q) := by
            rw [Comonad.resolutionDegeneracy_succ_app]
            exact MvPolynomial.eval₂Hom_X' _ _ q
          refine (congrArg (te U (n + 3)) h1).trans ((hte_X U (n + 2) _).trans ?_)
          refine (congrArg (Stacks.CommAlgCat.standardTowerX.{w, w} (A.obj.obj U) (sAlg U) (n + 2))
            (ih j' U q)).trans ?_
          refine (Stacks.CommAlgCat.polynomialComonad_map_standardTowerX.{w, w}
            (A.obj.obj U) (sAlg U)
            (Stacks.CommAlgCat.standardTowerDegeneracy.{w, w} (A.obj.obj U) (sAlg U) n j')
            (te U (n + 1) q)).symm.trans ?_
          rw [← Stacks.CommAlgCat.standardTowerDegeneracy_succ]
          exact congrArg _ (hte_X U (n + 1) q).symm

/-- On any small site `(C, J)` with sections in the same universe `w`, the project
cotangent cochain complex `cotangentCochainComplexOfSheafMap` of a morphism of
sheaves of commutative rings is isomorphic to the StacksFrontier sheaf cotangent
complex `Stacks.CategoryTheory.Sheaf.cotangentComplex`. -/
theorem cotangentCochainComplexOfSheafMap_iso_stacksCotangentComplex
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B) :
    Nonempty (cotangentCochainComplexOfSheafMap.{w} φ ≅
      Stacks.CategoryTheory.Sheaf.cotangentComplex.{w, w, w} J φ) := by
  let Gpre : Comonad (Under A.obj) :=
    (Adjunction.adjunctionOfEquivLeft
      (PresheafPolynomial.homEquiv A.obj)
      (PresheafPolynomial.homEquiv_natural A.obj)).toComonad
  let Pproj : SimplicialObject.Augmented (Under A.obj) :=
    Gpre.augmentedSimplicialResolution.obj (Under.mk φ.hom)
  let stage (n : ℕ) : Under A.obj := (Gpre.resolutionStage n).obj (Under.mk φ.hom)
  let sAlg (U : Cᵒᵖ) : CommAlgCat.{w} (A.obj.obj U) :=
    Stacks.CategoryTheory.Sheaf.sectionsAlgebra.{w, w, w} J φ U
  let tower (U : Cᵒᵖ) (n : ℕ) : CommAlgCat.{w} (A.obj.obj U) :=
    Stacks.CommAlgCat.standardTower.{w, w} (A.obj.obj U) (sAlg U) n
  let towerEquiv (U : Cᵒᵖ) (n : ℕ) := presheafResolutionTowerEquiv φ U n
  have ⟨hte_nat, hte_face, hte_deg⟩ := presheafResolutionTowerEquiv_compat φ
  have hte_zero : ∀ (U : Cᵒᵖ) (b : (stage 0).right.obj U), towerEquiv U 0 b = b := fun _ _ => rfl
  have hte_succ_C : ∀ (U : Cᵒᵖ) (n : ℕ) (a : A.obj.obj U),
      towerEquiv U (n + 1) (MvPolynomial.C a) =
        algebraMap (A.obj.obj U) (tower U (n + 1)) a := fun U n a => by
    change MvPolynomial.rename (towerEquiv U n) (MvPolynomial.C a) = _
    rw [MvPolynomial.rename_C, Stacks.CommAlgCat.standardTower_algebraMap_succ]
  -- Assemble the presheaf isomorphism `resIso i : (Pproj.left.obj i).right ≅ sectionsResolutionPresheaf J φ i`.
  let resIsoApp (i : SimplexCategoryᵒᵖ) (U : Cᵒᵖ) :
      (Pproj.left.obj i).right.obj U ≅
        (Stacks.CategoryTheory.Sheaf.sectionsResolutionPresheaf.{w, w, w} J φ i).obj U :=
    let n := i.unop.len
    let h1 : (Pproj.left.obj i).right.obj U = (stage (n + 1)).right.obj U :=
      congrArg (fun X : Under A.obj => X.right.obj U)
        (Comonad.simplicialResolution_obj_obj Gpre (Under.mk φ.hom) n)
    let e1 : (Pproj.left.obj i).right.obj U ≅ CommRingCat.of (tower U (n + 1)) :=
      eqToIso h1 ≪≫ (towerEquiv U (n + 1)).toCommRingCatIso
    let h2 : (Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.obj i =
        tower U (n + 1) :=
      Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w} (A.obj.obj U) (sAlg U) n
    let e2 : CommRingCat.of (tower U (n + 1)) ≅
        (Stacks.CategoryTheory.Sheaf.sectionsResolutionPresheaf.{w, w, w} J φ i).obj U :=
      (forget₂ (CommAlgCat.{w} (A.obj.obj U)) CommRingCat.{w}).mapIso (eqToIso h2).symm
    e1 ≪≫ e2
  let resIso (i : SimplexCategoryᵒᵖ) :
      (Pproj.left.obj i).right ≅
        Stacks.CategoryTheory.Sheaf.sectionsResolutionPresheaf.{w, w, w} J φ i :=
    NatIso.ofComponents (resIsoApp i) (fun {U V} g => by
      apply CommRingCat.hom_ext
      refine RingHom.ext fun p => ?_
      let n := i.unop.len
      change (eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w}
          (A.obj.obj V) (sAlg V) n).symm)
          (towerEquiv V (n + 1) ((stage (n + 1)).right.map g p)) =
        (Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
          (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare.{w, w, w} J φ g)).resolution i
          ((eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w}
            (A.obj.obj U) (sAlg U) n).symm) (towerEquiv U (n + 1) p))
      rw [hte_nat (n + 1) g p]
      change _ = Stacks.CommAlgCat.standardResolutionSquareMap.{w, w, w}
          (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare.{w, w, w} J φ g) (op ⦋n⦌) _
      rw [Stacks.CommAlgCat.standardResolutionSquareMap_apply,
        Stacks.CommAlgCat.eqToHom_eqToHom_apply])
  -- Simplicial naturality of `resIso` over all arrows of `SimplexCategory`.
  have hres_simplicial : ∀ {i j : SimplexCategoryᵒᵖ} (g : i ⟶ j) (U : Cᵒᵖ)
      (p : (Pproj.left.obj i).right.obj U),
      ((resIso j).hom.app U).hom (((Pproj.left.map g).right.app U).hom p) =
        ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.map g).hom
          (((resIso i).hom.app U).hom p) := by
    let W : MorphismProperty SimplexCategory := fun {a b} f =>
      ∀ (U : Cᵒᵖ) (p : (Pproj.left.obj (op b)).right.obj U),
        ((resIso (op a)).hom.app U).hom (((Pproj.left.map f.op).right.app U).hom p) =
          ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.map f.op).hom
            (((resIso (op b)).hom.app U).hom p)
    have hW_id : ∀ a : SimplexCategory, W (𝟙 a) := fun a U p => by
      change ((resIso (op a)).hom.app U).hom (((Pproj.left.map (𝟙 (op a))).right.app U).hom p) =
        ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.map
          (𝟙 (op a))).hom (((resIso (op a)).hom.app U).hom p)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rfl
    have hW_comp : ∀ {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c),
        W f → W g → W (f ≫ g) := fun {a b c} f g hf hg U p => by
      change ((resIso (op a)).hom.app U).hom
          (((Pproj.left.map (g.op ≫ f.op)).right.app U).hom p) =
        ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.map
          (g.op ≫ f.op)).hom (((resIso (op c)).hom.app U).hom p)
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      exact (hf U _).trans (congrArg _ (hg U p))
    have : W.ContainsIdentities := ⟨hW_id⟩
    have : W.IsStableUnderComposition := ⟨fun _ _ hf hg => hW_comp _ _ hf hg⟩
    have : W.IsMultiplicative := ⟨⟩
    have hW_top : W = ⊤ := SimplexCategory.morphismProperty_eq_top W
      (fun {n} j U p => by
        change (eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w}
            (A.obj.obj U) (sAlg U) n).symm)
            (towerEquiv U (n + 1) ((Pproj.left.δ j).right.app U p)) =
          ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.δ j)
            ((eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w}
              (A.obj.obj U) (sAlg U) (n + 1)).symm) (towerEquiv U (n + 2) p))
        rw [Stacks.CommAlgCat.standardResolution_delta_apply,
          Stacks.CommAlgCat.eqToHom_eqToHom_apply]
        congr 1
        have hδ : (Pproj.left.δ j).right.app U p =
            ((Gpre.resolutionFace (n + 1) j).app (Under.mk φ.hom)).right.app U p :=
          congrArg (fun k : Pproj.left.obj (op ⦋n + 1⦌) ⟶ Pproj.left.obj (op ⦋n⦌) =>
            k.right.app U p) (Comonad.simplicialResolution_δ Gpre (Under.mk φ.hom) j)
        rw [hδ]
        exact hte_face (n + 1) j U p)
      (fun {n} j U p => by
        change (eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w}
            (A.obj.obj U) (sAlg U) (n + 1)).symm)
            (towerEquiv U (n + 2) ((Pproj.left.σ j).right.app U p)) =
          ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.σ j)
            ((eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w}
              (A.obj.obj U) (sAlg U) n).symm) (towerEquiv U (n + 1) p))
        rw [Stacks.CommAlgCat.standardResolution_sigma_apply,
          Stacks.CommAlgCat.eqToHom_eqToHom_apply]
        congr 1
        have hσ : (Pproj.left.σ j).right.app U p =
            ((Gpre.resolutionDegeneracy n j).app (Under.mk φ.hom)).right.app U p :=
          congrArg (fun k : Pproj.left.obj (op ⦋n⦌) ⟶ Pproj.left.obj (op ⦋n + 1⦌) =>
            k.right.app U p) (Comonad.simplicialResolution_σ Gpre (Under.mk φ.hom) j)
        rw [hσ]
        exact hte_deg n j U p)
    intro i j g U p
    have hg : W g.unop := by rw [hW_top]; trivial
    exact hg U p
  -- Compatibility of `resIso` with base maps `A.obj ⟶ ·` and augmentations `· ⟶ B.obj`.
  have hres_base : ∀ (i : SimplexCategoryᵒᵖ),
      (Pproj.left.obj i).hom ≫ (resIso i).hom =
        Stacks.CategoryTheory.Sheaf.sectionsResolutionBase.{w, w, w} J φ i := by
    intro i
    refine NatTrans.ext (funext fun U => CommRingCat.hom_ext (RingHom.ext fun a => ?_))
    let n := i.unop.len
    change (eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w}
        (A.obj.obj U) (sAlg U) n).symm) (towerEquiv U (n + 1) (MvPolynomial.C a)) =
      algebraMap (A.obj.obj U)
        ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.obj i) a
    rw [hte_succ_C, AlgHom.commutes]
  have hres_aug : ∀ (i : SimplexCategoryᵒᵖ),
      (resIso i).hom ≫ Stacks.CategoryTheory.Sheaf.sectionsResolutionAugmentation.{w, w, w} J φ i =
        (Pproj.hom.app i).right := by
    intro i
    refine NatTrans.ext (funext fun U => CommRingCat.hom_ext (RingHom.ext fun p => ?_))
    let c0 : ⦋0⦌ ⟶ i.unop := SimplexCategory.const ⦋0⦌ i.unop 0
    have hP : (Pproj.left.map c0.op).right.app U ≫ (Pproj.hom.app (op ⦋0⦌)).right.app U =
        (Pproj.hom.app i).right.app U := by
      have h := congrArg (fun k : Pproj.left.obj i ⟶ Under.mk φ.hom => k.right.app U)
        (Pproj.hom.naturality c0.op)
      exact h.trans (Category.comp_id _)
    have hS : ∀ (q : (Stacks.CategoryTheory.Sheaf.sectionsResolutionPresheaf.{w, w, w} J φ i).obj U),
        Stacks.CommAlgCat.standardResolutionAugmentationHom.{w, w} (A.obj.obj U) (sAlg U) (op ⦋0⦌)
          (((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.map c0.op) q) =
        Stacks.CommAlgCat.standardResolutionAugmentationHom.{w, w} (A.obj.obj U) (sAlg U) i q := by
      intro q
      have h := congrArg (fun k => k.hom q)
        ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).hom.naturality c0.op)
      exact h.trans rfl
    have h0 : ∀ q : (Pproj.left.obj (op ⦋0⦌)).right.obj U,
        Stacks.CommAlgCat.standardResolutionAugmentationHom.{w, w} (A.obj.obj U) (sAlg U) (op ⦋0⦌)
          (((resIso (op ⦋0⦌)).hom.app U).hom q) =
        ((Pproj.hom.app (op ⦋0⦌)).right.app U).hom q := by
      intro q
      have hε_eq : Pproj.hom.app (op ⦋0⦌) = (Gpre.resolutionFace 0 0).app (Under.mk φ.hom) :=
        (Comonad.simplicialResolutionAugmentation_app_zero Gpre (Under.mk φ.hom)).trans
          (Comonad.resolutionFace_zero_app Gpre 0 (Under.mk φ.hom)).symm
      have hε : ((Pproj.hom.app (op ⦋0⦌)).right.app U).hom q =
          (((Gpre.resolutionFace 0 0).app (Under.mk φ.hom)).right.app U).hom q :=
        congrArg (fun k : Pproj.left.obj (op ⦋0⦌) ⟶ Under.mk φ.hom => k.right.app U q) hε_eq
      rw [hε]
      have hf := hte_face 0 0 U q
      rw [hte_zero] at hf
      rw [hf]
      change ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).hom.app (op ⦋0⦌))
          ((eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w}
            (A.obj.obj U) (sAlg U) 0).symm) (towerEquiv U 1 q)) = _
      rw [Stacks.CommAlgCat.standardResolution_augmentation, CommAlgCat.comp_apply]
      exact congrArg _
        (Stacks.CommAlgCat.eqToHom_eqToHom_apply (X := tower U 1) _ _ (towerEquiv U 1 q))
    change Stacks.CommAlgCat.standardResolutionAugmentationHom.{w, w} (A.obj.obj U) (sAlg U) i
        (((resIso i).hom.app U).hom p) = ((Pproj.hom.app i).right.app U).hom p
    rw [← hS (((resIso i).hom.app U).hom p), ← hres_simplicial c0.op U p, h0]
    exact congrArg (fun k => k p) hP
  -- Compare the simplicial module `cotangentSimplicialModuleOfSheafMap φ` with
  -- `(Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule J φ).object` via derivations.
  let Sproj : SimplicialObject (Stacks.CategoryTheory.Sheaf.targetModules.{w, w, w} J B) :=
    cotangentSimplicialModuleOfSheafMap.{w} φ
  let Sstacks : SimplicialObject (Stacks.CategoryTheory.Sheaf.targetModules.{w, w, w} J B) :=
    (Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).object
  let Rring := ringCatSheaf B
  let stages := presheafCotangentAugmentedStages φ.hom
  have hshAdj := PresheafOfModules.sheafificationAdjunction.{w} (𝟙 Rring.obj)
  let projDerivEquiv (i : SimplexCategoryᵒᵖ)
      (M : Stacks.CategoryTheory.Sheaf.targetModules.{w, w, w} J B) :
      (Sproj.obj i ⟶ M) ≃
        Stacks.CategoryTheory.Sheaf.sectionsResolutionDerivations.{w, w, w} J φ i M :=
    let Pi := stages.obj i
    let eSh : (Sproj.obj i ⟶ M) ≃ (PresheafCotangent.augmentedModule Pi ⟶ M.val) :=
      hshAdj.homEquiv (PresheafCotangent.augmentedModule Pi) M
    let eExt : (PresheafCotangent.augmentedModule Pi ⟶ M.val) ≃
        (relativeDifferentials' Pi.left.hom ⟶
          (PresheafOfModules.pushforward.{w} (F := 𝟭 C)
            (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
            (Functor.whiskerRight Pi.hom.right (forget₂ CommRingCat RingCat))).obj M.val) :=
      (PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
        (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
        (S := Pi.left.right ⋙ forget₂ CommRingCat RingCat.{w})
        (Functor.whiskerRight Pi.hom.right (forget₂ CommRingCat RingCat))).homEquiv _ _
    let eDer : (relativeDifferentials' Pi.left.hom ⟶
          (PresheafOfModules.pushforward.{w} (F := 𝟭 C)
            (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
            (Functor.whiskerRight Pi.hom.right (forget₂ CommRingCat RingCat))).obj M.val) ≃
        PresheafOfModulesOfCommRing.Derivation'
          ((PresheafOfModules.pushforward.{w} (F := 𝟭 C)
            (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
            (Functor.whiskerRight Pi.hom.right (forget₂ CommRingCat RingCat))).obj M.val)
          Pi.left.hom :=
      { toFun := fun g => (derivation' Pi.left.hom).postcomp g
        invFun := fun D => (isUniversal' Pi.left.hom).desc D
        left_inv := fun g => (isUniversal' Pi.left.hom).postcomp_injective _ g
          ((isUniversal' Pi.left.hom).fac _)
        right_inv := fun D => (isUniversal' Pi.left.hom).fac D }
    let eTrans :
        PresheafOfModulesOfCommRing.Derivation'
          ((PresheafOfModules.pushforward.{w} (F := 𝟭 C)
            (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
            (Functor.whiskerRight Pi.hom.right (forget₂ CommRingCat RingCat))).obj M.val)
          Pi.left.hom ≃
        Stacks.CategoryTheory.Sheaf.sectionsResolutionDerivations.{w, w, w} J φ i M :=
      { toFun := fun D =>
          { d := fun {U} => (D.d (X := U)).comp ((resIso i).inv.app U).hom.toAddMonoidHom
            d_mul := fun {U} x y => by
              refine (congrArg (D.d (X := U)) (map_mul ((resIso i).inv.app U).hom x y)).trans ?_
              refine (D.d_mul (((resIso i).inv.app U).hom x) (((resIso i).inv.app U).hom y)).trans ?_
              have haug (z : (Stacks.CategoryTheory.Sheaf.sectionsResolutionPresheaf.{w, w, w}
                  J φ i).obj U) :
                  ((Pproj.hom.app i).right.app U).hom (((resIso i).inv.app U).hom z) =
                    ((Stacks.CategoryTheory.Sheaf.sectionsResolutionAugmentation.{w, w, w}
                      J φ i).app U).hom z := by
                have h := congrArg (fun k : (Pproj.left.obj i).right ⟶ B.obj =>
                  (k.app U).hom (((resIso i).inv.app U).hom z)) (hres_aug i).symm
                refine h.trans ?_
                have hinv := congrArg (fun k => (k.app U).hom z) (resIso i).inv_hom_id
                change ((Stacks.CategoryTheory.Sheaf.sectionsResolutionAugmentation.{w, w, w}
                    J φ i).app U).hom (((resIso i).hom.app U).hom (((resIso i).inv.app U).hom z)) = _
                rw [show ((resIso i).hom.app U).hom (((resIso i).inv.app U).hom z) = z from hinv]
              change (show B.obj.obj U from ((Pproj.hom.app i).right.app U).hom (((resIso i).inv.app U).hom x)) •
                  (show M.val.obj U from D.d (((resIso i).inv.app U).hom y)) +
                (show B.obj.obj U from ((Pproj.hom.app i).right.app U).hom (((resIso i).inv.app U).hom y)) •
                  (show M.val.obj U from D.d (((resIso i).inv.app U).hom x)) = _
              rw [haug x, haug y]
              rfl
            d_map := fun {U V} g x => by
              have hnat : ((resIso i).inv.app V).hom
                  ((Stacks.CategoryTheory.Sheaf.sectionsResolutionPresheaf.{w, w, w} J φ i).map g x) =
                  (Pi.left.right.map g).hom (((resIso i).inv.app U).hom x) :=
                NatTrans.naturality_apply (resIso i).inv g x
              exact (congrArg (D.d (X := V)) hnat).trans (D.d_map g (((resIso i).inv.app U).hom x))
            d_app := fun {U} a => by
              have hba : ((resIso i).inv.app U).hom
                  (((Stacks.CategoryTheory.Sheaf.sectionsResolutionBase.{w, w, w} J φ i).app U).hom a) =
                  ((Pproj.left.obj i).hom.app U).hom a := by
                have h1 := congrArg (fun k => (k.app U).hom a) (hres_base i).symm
                rw [h1]
                exact congrArg (fun k => (k.app U).hom (((Pproj.left.obj i).hom.app U).hom a))
                  (resIso i).hom_inv_id
              exact (congrArg (D.d (X := U)) hba).trans (D.d_app a) }
        invFun := fun D =>
          { d := fun {U} => (D.d (X := U)).comp ((resIso i).hom.app U).hom.toAddMonoidHom
            d_mul := fun {U} x y => by
              refine (congrArg (D.d (X := U)) (map_mul ((resIso i).hom.app U).hom x y)).trans ?_
              refine (D.d_mul (((resIso i).hom.app U).hom x) (((resIso i).hom.app U).hom y)).trans ?_
              have haug (z : (Pproj.left.obj i).right.obj U) :
                  ((Stacks.CategoryTheory.Sheaf.sectionsResolutionAugmentation.{w, w, w}
                    J φ i).app U).hom (((resIso i).hom.app U).hom z) =
                    ((Pproj.hom.app i).right.app U).hom z :=
                congrArg (fun k : (Pproj.left.obj i).right ⟶ B.obj => (k.app U).hom z) (hres_aug i)
              change ((Stacks.CategoryTheory.Sheaf.sectionsResolutionAugmentation.{w, w, w}
                  J φ i).app U).hom (((resIso i).hom.app U).hom x) •
                  (show M.val.obj U from D.d (((resIso i).hom.app U).hom y)) +
                ((Stacks.CategoryTheory.Sheaf.sectionsResolutionAugmentation.{w, w, w}
                  J φ i).app U).hom (((resIso i).hom.app U).hom y) •
                  (show M.val.obj U from D.d (((resIso i).hom.app U).hom x)) = _
              rw [haug x, haug y]
              rfl
            d_map := fun {U V} g x => by
              have hnat : ((resIso i).hom.app V).hom ((Pi.left.right.map g).hom x) =
                  ((Stacks.CategoryTheory.Sheaf.sectionsResolutionPresheaf.{w, w, w} J φ i).map g).hom
                    (((resIso i).hom.app U).hom x) :=
                NatTrans.naturality_apply (resIso i).hom g x
              exact (congrArg (D.d (X := V)) hnat).trans (D.d_map g (((resIso i).hom.app U).hom x))
            d_app := fun {U} a => by
              have hba : ((resIso i).hom.app U).hom ((Pi.left.hom.app U).hom a) =
                  ((Stacks.CategoryTheory.Sheaf.sectionsResolutionBase.{w, w, w} J φ i).app U).hom a :=
                congrArg (fun k => (k.app U).hom a) (hres_base i)
              exact (congrArg (D.d (X := U)) hba).trans (D.d_app a) }
        left_inv := fun D => PresheafOfModulesOfCommRing.Derivation.ext (funext fun U =>
          AddMonoidHom.ext fun x => congrArg D.d (congrArg (fun k => (k.app U).hom x)
            (resIso i).hom_inv_id))
        right_inv := fun D => PresheafOfModulesOfCommRing.Derivation.ext (funext fun U =>
          AddMonoidHom.ext fun x => congrArg D.d (congrArg (fun k => (k.app U).hom x)
            (resIso i).inv_hom_id)) }
    (eSh.trans (eExt.trans (eDer.trans eTrans)))
  have hprojDeriv_d : ∀ (i : SimplexCategoryᵒᵖ)
      (M : Stacks.CategoryTheory.Sheaf.targetModules.{w, w, w} J B)
      (f : Sproj.obj i ⟶ M) (U : Cᵒᵖ)
      (x : (Stacks.CategoryTheory.Sheaf.sectionsResolutionPresheaf.{w, w, w} J φ i).obj U),
      (projDerivEquiv i M f).d x =
        ((hshAdj.homEquiv (PresheafCotangent.augmentedModule (stages.obj i)) M f).app U).hom
          (PresheafCotangent.generator (stages.obj i) U (((resIso i).inv.app U).hom x)) := by
    intro i M f U x
    change (((PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
        (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
        (S := (stages.obj i).left.right ⋙ forget₂ CommRingCat RingCat.{w})
        (Functor.whiskerRight (stages.obj i).hom.right (forget₂ CommRingCat RingCat))).homEquiv
          _ _ (hshAdj.homEquiv _ _ f)).app U).hom
        ((derivation' (stages.obj i).left.hom).d (((resIso i).inv.app U).hom x)) = _
    rw [Adjunction.homEquiv_unit]
    rfl
  let homEquiv (i : SimplexCategoryᵒᵖ)
      (M : Stacks.CategoryTheory.Sheaf.targetModules.{w, w, w} J B) :
      (Sproj.obj i ⟶ M) ≃ (Sstacks.obj i ⟶ M) :=
    (projDerivEquiv i M).trans
      ((Stacks.CategoryTheory.Sheaf.resolutionDerivationsEquiv.{w, w, w} J φ i.unop.len M).symm.trans
        ((Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).derivationEquiv i M).symm)
  have hhomEquiv_nat_M : ∀ (i : SimplexCategoryᵒᵖ)
      {M N : Stacks.CategoryTheory.Sheaf.targetModules.{w, w, w} J B}
      (f : Sproj.obj i ⟶ M) (h : M ⟶ N),
      homEquiv i N (f ≫ h) = homEquiv i M f ≫ h := by
    intro i M N f h
    apply ((Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).derivationEquiv i N).injective
    apply (Stacks.CategoryTheory.Sheaf.resolutionDerivationsEquiv.{w, w, w} J φ i.unop.len N).injective
    rw [show (Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).derivationEquiv i N
        (homEquiv i N (f ≫ h)) =
        (Stacks.CategoryTheory.Sheaf.resolutionDerivationsEquiv.{w, w, w} J φ i.unop.len N).symm
          (projDerivEquiv i N (f ≫ h)) from Equiv.apply_symm_apply _ _]
    rw [Equiv.apply_symm_apply]
    rw [(Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).naturality i]
    rw [show (Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).derivationEquiv i M
        (homEquiv i M f) =
        (Stacks.CategoryTheory.Sheaf.resolutionDerivationsEquiv.{w, w, w} J φ i.unop.len M).symm
          (projDerivEquiv i M f) from Equiv.apply_symm_apply _ _]
    refine PresheafOfModulesOfCommRing.Derivation.ext (funext fun U => AddMonoidHom.ext fun x => ?_)
    rw [hprojDeriv_d]
    have hnat : hshAdj.homEquiv (PresheafCotangent.augmentedModule (stages.obj i)) N (f ≫ h) =
        hshAdj.homEquiv (PresheafCotangent.augmentedModule (stages.obj i)) M f ≫ h.val :=
      Adjunction.homEquiv_naturality_right hshAdj f h
    refine (congrArg (fun k : PresheafCotangent.augmentedModule (stages.obj i) ⟶ N.val =>
      (k.app U).hom (PresheafCotangent.generator (stages.obj i) U
        (((resIso i).inv.app U).hom x))) hnat).trans ?_
    change (h.val.app U).hom (((hshAdj.homEquiv _ _ f).app U).hom _) =
      (h.val.app U).hom (((Stacks.CategoryTheory.Sheaf.resolutionDerivationsEquiv.{w, w, w}
        J φ i.unop.len M)
        ((Stacks.CategoryTheory.Sheaf.resolutionDerivationsEquiv.{w, w, w}
          J φ i.unop.len M).symm (projDerivEquiv i M f))).d x)
    rw [Equiv.apply_symm_apply, hprojDeriv_d]
    rfl
  have hhomEquiv_nat_i : ∀ {i j : SimplexCategoryᵒᵖ} (g : i ⟶ j)
      (M : Stacks.CategoryTheory.Sheaf.targetModules.{w, w, w} J B)
      (f : Sproj.obj j ⟶ M),
      homEquiv i M (Sproj.map g ≫ f) = Sstacks.map g ≫ homEquiv j M f := by
    intro i j g M f
    apply ((Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).derivationEquiv i M).injective
    apply (Stacks.CategoryTheory.Sheaf.resolutionDerivationsEquiv.{w, w, w} J φ i.unop.len M).injective
    rw [show (Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).derivationEquiv i M
        (homEquiv i M (Sproj.map g ≫ f)) =
        (Stacks.CategoryTheory.Sheaf.resolutionDerivationsEquiv.{w, w, w} J φ i.unop.len M).symm
          (projDerivEquiv i M (Sproj.map g ≫ f)) from Equiv.apply_symm_apply _ _]
    rw [Equiv.apply_symm_apply]
    refine PresheafOfModulesOfCommRing.Derivation.ext (funext fun U => AddMonoidHom.ext fun x => ?_)
    rw [hprojDeriv_d]
    have hL : ((hshAdj.homEquiv (PresheafCotangent.augmentedModule (stages.obj i)) M
        (Sproj.map g ≫ f)).app U).hom
        (PresheafCotangent.generator (stages.obj i) U (((resIso i).inv.app U).hom x)) =
      ((hshAdj.homEquiv (PresheafCotangent.augmentedModule (stages.obj j)) M f).app U).hom
        (PresheafCotangent.generator (stages.obj j) U
          (((Pproj.left.map g).right.app U).hom (((resIso i).inv.app U).hom x))) := by
      have h1 : hshAdj.homEquiv (PresheafCotangent.augmentedModule (stages.obj i)) M
          (Sproj.map g ≫ f) =
          PresheafCotangent.augmentedModuleMap (stages.map g) ≫
            hshAdj.homEquiv (PresheafCotangent.augmentedModule (stages.obj j)) M f :=
        Adjunction.homEquiv_naturality_left hshAdj
          ((presheafCotangentSimplicialModule φ.hom).map g) f
      rw [h1]
      exact congrArg
        (((hshAdj.homEquiv (PresheafCotangent.augmentedModule (stages.obj j)) M f).app U).hom)
        (PresheafCotangent.augmentedModuleMap_generator (stages.map g) U
          (((resIso i).inv.app U).hom x))
    refine hL.trans ?_
    change _ = ((Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).derivationEquiv
        i M (Sstacks.map g ≫ homEquiv j M f)).d
      (((Stacks.CategoryTheory.Sheaf.sectionsResolutionComparison.{w, w, w} J φ i).app U).hom x)
    rw [(Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).simplex_naturality g]
    have hcomm : (((Stacks.CategoryTheory.Sheaf.standardResolution.{w, w, w} J φ).left.map g).right.hom.app U)
        (((Stacks.CategoryTheory.Sheaf.sectionsResolutionComparison.{w, w, w} J φ i).app U).hom x) =
      ((Stacks.CategoryTheory.Sheaf.sectionsResolutionComparison.{w, w, w} J φ j).app U).hom
        (((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.map g).hom x) := by
      have hnat := congrArg (fun k => k.hom x)
        ((Stacks.CategoryTheory.Sheaf.resolutionSectionsComparison.{w, w, w} J φ U).naturality g)
      exact hnat.symm
    rw [hcomm]
    change _ = ((Stacks.CategoryTheory.Sheaf.resolutionDerivationsEquiv.{w, w, w} J φ j.unop.len M)
      ((Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).derivationEquiv j M
        (homEquiv j M f))).d _
    rw [show (Stacks.CategoryTheory.Sheaf.cotangentSimplicialModule.{w, w, w} J φ).derivationEquiv j M
        (homEquiv j M f) =
        (Stacks.CategoryTheory.Sheaf.resolutionDerivationsEquiv.{w, w, w} J φ j.unop.len M).symm
          (projDerivEquiv j M f) from Equiv.apply_symm_apply _ _]
    rw [Equiv.apply_symm_apply]
    have hx : ((Pproj.left.map g).right.app U).hom (((resIso i).inv.app U).hom x) =
        ((resIso j).inv.app U).hom
          (((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.map g).hom x) := by
      have h1 := hres_simplicial g U (((resIso i).inv.app U).hom x)
      have h2 : ((resIso i).hom.app U).hom (((resIso i).inv.app U).hom x) = x :=
        congrArg (fun k => (k.app U).hom x) (resIso i).inv_hom_id
      rw [h2] at h1
      have h3 := congrArg (((resIso j).inv.app U).hom) h1
      have h4 : ((resIso j).inv.app U).hom (((resIso j).hom.app U).hom
          (((Pproj.left.map g).right.app U).hom (((resIso i).inv.app U).hom x))) =
          ((Pproj.left.map g).right.app U).hom (((resIso i).inv.app U).hom x) :=
        congrArg (fun k => (k.app U).hom
          (((Pproj.left.map g).right.app U).hom (((resIso i).inv.app U).hom x)))
          (resIso j).hom_inv_id
      exact h4.symm.trans h3
    refine (congrArg (fun y => ((hshAdj.homEquiv (PresheafCotangent.augmentedModule (stages.obj j)) M f).app U).hom
      (PresheafCotangent.generator (stages.obj j) U y)) hx).trans ?_
    exact (hprojDeriv_d j M f U
      (((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U) (sAlg U)).left.map g).hom x)).symm
  -- Build the simplicial isomorphism `Sproj ≅ Sstacks`.
  let simpIsoApp (i : SimplexCategoryᵒᵖ) : Sproj.obj i ≅ Sstacks.obj i :=
    { hom := (homEquiv i (Sstacks.obj i)).symm (𝟙 (Sstacks.obj i))
      inv := homEquiv i (Sproj.obj i) (𝟙 (Sproj.obj i))
      hom_inv_id := by
        apply (homEquiv i (Sproj.obj i)).injective
        rw [hhomEquiv_nat_M, Equiv.apply_symm_apply, Category.id_comp]
      inv_hom_id := by
        rw [← hhomEquiv_nat_M, Category.id_comp, Equiv.apply_symm_apply] }
  let simpIso : Sproj ≅ Sstacks :=
    NatIso.ofComponents simpIsoApp (fun {i j} g => by
      apply (homEquiv i (Sstacks.obj j)).injective
      rw [hhomEquiv_nat_i, hhomEquiv_nat_M]
      dsimp [simpIsoApp]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id, Category.id_comp])
  -- Apply `alternatingFaceMapComplex` and extend to `ℤ`.
  let altIso : (AlgebraicTopology.alternatingFaceMapComplex _).obj Sproj ≅
      (AlgebraicTopology.alternatingFaceMapComplex _).obj Sstacks :=
    (AlgebraicTopology.alternatingFaceMapComplex _).mapIso simpIso
  have hemb : ComplexShape.embeddingDownNat = ComplexShape.embeddingUpIntLE 0 := by
    ext n
    simp
  refine ⟨?_⟩
  change ((AlgebraicTopology.alternatingFaceMapComplex _).obj Sproj).extend
      ComplexShape.embeddingDownNat ≅
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj Sstacks).extend
      (ComplexShape.embeddingUpIntLE 0)
  rw [hemb]
  exact ((ComplexShape.embeddingUpIntLE (0 : ℤ)).extendFunctor _).mapIso altIso

end HodgeAtoms.Stack
