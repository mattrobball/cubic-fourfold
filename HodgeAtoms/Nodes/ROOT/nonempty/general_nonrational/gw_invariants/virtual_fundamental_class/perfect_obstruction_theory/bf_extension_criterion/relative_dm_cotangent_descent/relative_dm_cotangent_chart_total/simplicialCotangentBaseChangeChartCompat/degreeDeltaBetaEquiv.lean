module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSectionPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentBaseChangeChartCompat.degreeDeltaBeta
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.geometric_unit_yoneda_section_eval

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
theorem degreeDeltaBetaEquiv
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (H : Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
    (s : (((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
        (algebraicSpace_isDeligneMumford (Y.obj n))
        (algebraicSpace_isDeligneMumford (X.obj n))).geometric.R.obj H).obj.obj (op W))) :
    inducedEtaleR_equiv_degreePullback a n H W s =
      yonedaEquiv ((sheafificationAdjunction
          (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
          (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) H
          ((degreeDeltaBetaIso a n W).inv ≫
            (((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
                (algebraicSpace_isDeligneMumford (Y.obj n))
                (algebraicSpace_isDeligneMumford (X.obj n))).geometric.adj.homEquiv
                ((presheafToSheaf (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
                  (Type (u + 1))).obj (yoneda.obj W)) H).symm
              (degreeDeltaBetaClassify
                (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor) W
                ((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
                    (algebraicSpace_isDeligneMumford (Y.obj n))
                    (algebraicSpace_isDeligneMumford (X.obj n))).geometric.R.obj H) s)))) := by
  have hm : ∀ (d : AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (z : ((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n))).obj W).obj.obj (op d)),
      (s : (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n))).obj W ⟶ H).hom.app (op d) z =
        ((((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).geometric.adj.homEquiv
            ((presheafToSheaf (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
              (Type (u + 1))).obj (yoneda.obj W)) H).symm
          (degreeDeltaBetaClassify
            (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor) W
            ((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
                (algebraicSpace_isDeligneMumford (Y.obj n))
                (algebraicSpace_isDeligneMumford (X.obj n))).geometric.R.obj H) s)).hom.app
          (op d)
          ((degreeDeltaBetaRepIso (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
              (algebraicSpace_isDeligneMumford (Y.obj n))
              (algebraicSpace_isDeligneMumford (X.obj n)) W).inv.hom.app (op d) z)) := by
    intro d z
    letI : HasBinaryProducts (AlgebraicSpaceEtaleObject
        (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :=
      etaleSite_hasBinaryProducts (ofAlgSpace (Y.obj n)) (algebraicSpace_isDeligneMumford (Y.obj n))
    letI : HasPullbacks (AlgebraicSpaceEtaleObject
        (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :=
      etaleSite_hasPullbacks _
    letI : PreservesLimitsOfShape (Discrete WalkingPair)
        (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n))) :=
      sectionPairFunctor_preservesBinaryProducts (SpaceMap (a.app n)) (algebraicSpace_isDeligneMumford (Y.obj n)) (algebraicSpace_isDeligneMumford (X.obj n))
    letI : PreservesLimitsOfShape WalkingCospan
        (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n))) :=
      sectionPairFunctor_preservesPullbacks (SpaceMap (a.app n)) (algebraicSpace_isDeligneMumford (Y.obj n)) (algebraicSpace_isDeligneMumford (X.obj n))
    letI : HasWeakSheafify (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (Type (u + 1)) :=
      (instHasSheafifyType (J := etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1}
        (Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    letI : Epi (Sigma.desc fun V : AlgebraicSpaceEtaleObject
        (ofAlgSpace (Y.obj n)).toSchPseudofunctor =>
        terminal.from ((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n))).obj V)) :=
      sectionPair_globalCoproductEpi (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n)) (algebraicSpace_isDeligneMumford (Y.obj n)) (algebraicSpace_isDeligneMumford (X.obj n))
    have hcov : ∀ (c : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
        (S : Sieve c), S ∈ etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor c →
        Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject
            (ofAlgSpace (Y.obj n)).toSchPseudofunctor, {a' : d ⟶ c // S.arrows a'}) =>
          (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).map i.2.1) := by
      intro c S hS
      have hcov' := sectionPair_coveringSieve_epi (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n)) (algebraicSpace_isDeligneMumford (Y.obj n)) (algebraicSpace_isDeligneMumford (X.obj n)) c S hS
      letI := hcov'
      let reindex := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
        Sigma.ι (fun j : Σ d : AlgebraicSpaceEtaleObject
            (ofAlgSpace (Y.obj n)).toSchPseudofunctor, {a' : d ⟶ c // S.arrows a'} =>
            (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
              (algebraicSpace_isDeligneMumford (Y.obj n))
              (algebraicSpace_isDeligneMumford (X.obj n))).obj j.1)
          ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
      apply epi_of_epi_fac (f := reindex)
        (h := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
          (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).map i.1.2))
      apply Sigma.hom_ext
      intro i
      simp [reindex]
    let x0 : (((presheafToSheaf (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj W)).obj).obj (op W) :=
      ((sheafificationAdjunction (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
        (Type (u + 1))).unit.app (yoneda.obj W)).app (op W) (𝟙 W)
    have hx0 : (degreeDeltaBetaClassify
        (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor) W
        ((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).geometric.R.obj H) s).hom.app
        (op W) x0 = s :=
      degreeDeltaBetaClassify_apply_canonical _ _ _ _
    have hmap1 : ((sheafificationAdjunction
        (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
        (yoneda.obj W)
        ((presheafToSheaf (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
          (Type (u + 1))).obj (yoneda.obj W))).symm (yonedaEquiv.symm x0) =
        𝟙 ((presheafToSheaf (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
          (Type (u + 1))).obj (yoneda.obj W)) :=
      degreeDeltaBetaHomEquivSymm_canonical _ _
    have hmate := f_u_mate_section_eval
      (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
        (algebraicSpace_isDeligneMumford (Y.obj n))
        (algebraicSpace_isDeligneMumford (X.obj n))) hcov
      ((presheafToSheaf (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj W)) H
      (degreeDeltaBetaClassify
        (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor) W
        ((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).geometric.R.obj H) s)
      ((((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n))).geometric.adj.homEquiv
          ((presheafToSheaf (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
            (Type (u + 1))).obj (yoneda.obj W)) H).symm
        (degreeDeltaBetaClassify
          (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor) W
          ((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
              (algebraicSpace_isDeligneMumford (Y.obj n))
              (algebraicSpace_isDeligneMumford (X.obj n))).geometric.R.obj H) s)))
      (Equiv.apply_symm_apply _ _).symm W d x0 z
    dsimp only at hmate
    erw [hx0, hmap1] at hmate
    erw [CategoryTheory.Functor.map_id] at hmate
    have hη : (inverse_image_sheafified_representable
        (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
        (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n)) (algebraicSpace_isDeligneMumford (X.obj n))) hcov W).inv =
      (degreeDeltaBetaRepIso (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n)) (algebraicSpace_isDeligneMumford (X.obj n)) W).inv := by
      rw [degreeDeltaBetaRepIso_inv_eq, inverse_image_sheafified_representable_inv,
        sectionPairsToEtaleInverseImage_eq]
      simp [Functor.mapIso_hom]
    erw [hη] at hmate
    exact hmate
  have hm_eq : (s : (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
        (algebraicSpace_isDeligneMumford (Y.obj n))
        (algebraicSpace_isDeligneMumford (X.obj n))).obj W ⟶ H) =
      (degreeDeltaBetaRepIso (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n)) W).inv ≫
        ((((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).geometric.adj.homEquiv
            ((presheafToSheaf (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
              (Type (u + 1))).obj (yoneda.obj W)) H).symm
          (degreeDeltaBetaClassify
            (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor) W
            ((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
                (algebraicSpace_isDeligneMumford (Y.obj n))
                (algebraicSpace_isDeligneMumford (X.obj n))).geometric.R.obj H) s))) := by
    apply Sheaf.hom_ext
    ext d z
    exact hm d.unop z
  have hdef : inducedEtaleR_equiv_degreePullback a n H W s =
      yonedaEquiv ((sectionPairPresheafIsoPullbackYoneda a n W).inv ≫
        (s : (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).obj W ⟶ H).hom) := by
    apply (inducedEtaleR_equiv_degreePullback a n H W).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Sheaf.hom_ext
    ext d z
    calc ((s : (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).obj W ⟶ H).hom.app d) z
        = H.obj.map (((sectionPairPresheafIsoPullbackYoneda a n W).hom.app (op d.unop) z).op)
            (yonedaEquiv ((sectionPairPresheafIsoPullbackYoneda a n W).inv ≫
              (s : (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
                  (algebraicSpace_isDeligneMumford (Y.obj n))
                  (algebraicSpace_isDeligneMumford (X.obj n))).obj W ⟶ H).hom)) := by
          erw [yonedaEquiv_naturality]
          show ((s : (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
                  (algebraicSpace_isDeligneMumford (Y.obj n))
                  (algebraicSpace_isDeligneMumford (X.obj n))).obj W ⟶ H).hom.app (op d.unop)) z =
            ((yoneda.map ((sectionPairPresheafIsoPullbackYoneda a n W).hom.app (op d.unop) z) ≫
              (sectionPairPresheafIsoPullbackYoneda a n W).inv ≫
              (s : (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
                  (algebraicSpace_isDeligneMumford (Y.obj n))
                  (algebraicSpace_isDeligneMumford (X.obj n))).obj W ⟶ H).hom).app (op d.unop)) (𝟙 d.unop)
          simp only [NatTrans.comp_app, types_comp_apply]
          have hz : (sectionPairPresheafIsoPullbackYoneda a n W).inv.app (op d.unop)
              ((sectionPairPresheafIsoPullbackYoneda a n W).hom.app (op d.unop) z) = z :=
            ConcreteCategory.congr_hom (NatTrans.congr_app
              ((sectionPairPresheafIsoPullbackYoneda a n W).hom_inv_id) (op d.unop)) z
          simp [hz]
          rfl
      _ = (((inducedEtaleR_equiv_degreePullback a n H W).symm
            (yonedaEquiv ((sectionPairPresheafIsoPullbackYoneda a n W).inv ≫
              (s : (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
                  (algebraicSpace_isDeligneMumford (Y.obj n))
                  (algebraicSpace_isDeligneMumford (X.obj n))).obj W ⟶ H).hom))).hom.app d) z :=
          (inducedEtaleR_equiv_degreePullback_symm_apply a n H W _ d.unop z).symm
  have hmhom : (s : (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
        (algebraicSpace_isDeligneMumford (Y.obj n))
        (algebraicSpace_isDeligneMumford (X.obj n))).obj W ⟶ H).hom =
      (degreeDeltaBetaRepIso (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n)) W).inv.hom ≫
        ((((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).geometric.adj.homEquiv
            ((presheafToSheaf (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
              (Type (u + 1))).obj (yoneda.obj W)) H).symm
          (degreeDeltaBetaClassify
            (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor) W
            ((inducedEtaleRingedToposMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
                (algebraicSpace_isDeligneMumford (Y.obj n))
                (algebraicSpace_isDeligneMumford (X.obj n))).geometric.R.obj H) s))).hom :=
    congrArg (fun f => f.hom) hm_eq
  have hmap : ∀ {P Q : Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (Type (u + 1))} (f : P ⟶ Q),
      (sheafToPresheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (Type (u + 1))).map f = f.hom := fun f => rfl
  have hcomp_hom : ∀ {P Q R : Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (Type (u + 1))} (f : P ⟶ Q) (g : Q ⟶ R), (f ≫ g).hom = f.hom ≫ g.hom :=
    fun f g => rfl
  rw [hdef]
  congr 1
  rw [Adjunction.homEquiv_apply]
  simp only [degreeDeltaBetaIso_inv, NatTrans.comp_app, hmhom, ← Category.assoc,
    CategoryTheory.Functor.map_comp, hmap, hcomp_hom, degreeDeltaBetaSheafIso_inv_unit]

end HodgeAtoms.Stack
