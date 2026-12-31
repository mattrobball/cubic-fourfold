module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.CoverLifting

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

universe u

/-- Local summand decomposition for the degree-zero section-pair coproduct
comparison: epimorphy gives, through every point, an étale refinement at
which a section pair comes from a single summand indexed by an arrow of the
sieve. -/
@[blueprint "sectionPair_local_summand"]
theorem sectionPairLocalSummand
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S' : Sieve V) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    letI : HasWeakSheafify
      (etaleTopology (ofAlgSpace (D.obj (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor)
      (Type (u + 1)) := (instHasSheafifyType _).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1}
      (Sheaf (etaleTopology (ofAlgSpace (D.obj (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor) (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }) =>
      (sectionPairFunctor
        (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) hX
        (algebraicSpace_isDeligneMumford _)).map i.2.1) →
    ∀ (W : AlgebraicSpaceEtaleObject
        (ofAlgSpace (D.obj (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor)
      (s : ((sectionPairFunctor
        (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) hX
        (algebraicSpace_isDeligneMumford _)).obj V).obj.obj (Opposite.op W))
      (w : Points W.V.obj),
      ∃ (W' : AlgebraicSpaceEtaleObject
          (ofAlgSpace (D.obj (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor)
        (e : W' ⟶ W)
        (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k })
        (t : ((sectionPairFunctor
          (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) hX
          (algebraicSpace_isDeligneMumford _)).obj i.1).obj.obj (Opposite.op W'))
        (w' : Points W'.V.obj),
        (ConcreteCategory.hom
          (((sectionPairFunctor
            (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) hX
            (algebraicSpace_isDeligneMumford _)).map i.2.1).hom.app (Opposite.op W'))) t =
          (ConcreteCategory.hom
            (((sectionPairFunctor
              (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) hX
              (algebraicSpace_isDeligneMumford _)).obj V).obj.map e.op)) s ∧
        Points.map e.φ.hom w' = w := by
  intro D hEpi W s w
  classical
  let n0 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 0)
  let J0 := etaleTopology (ofAlgSpace (D.obj n0)).toSchPseudofunctor
  letI : HasWeakSheafify J0 (Type (u + 1)) := (@instHasSheafifyType _ _ J0).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J0 (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let SP : AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ Sheaf J0 (Type (u + 1)) :=
    sectionPairFunctor (relativeCechSourceAugmentation hS f hf a n0) hX
      (algebraicSpace_isDeligneMumford _)
  let descSP : (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }) => SP.obj i.1) ⟶ SP.obj V :=
    Sigma.desc fun i => SP.map i.2.1
  haveI : Sheaf.IsLocallySurjective descSP :=
    (Sheaf.isLocallySurjective_iff_epi descSP).mpr hEpi
  have hT : Presheaf.imageSieve descSP.hom s ∈ J0 W :=
    Presheaf.imageSieve_mem J0 descSP.hom s
  obtain ⟨W1, e1, he1, w1, hw1⟩ := etaleTopology_pointSurj_of_mem
    (ofAlgSpace (D.obj n0)) (algebraicSpace_isDeligneMumford _) hT w
  obtain ⟨tC, htC⟩ := he1
  set isoCop : (presheafToSheaf J0 (Type (u + 1))).obj
        (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj) ≅
      ∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => SP.obj i.1 :=
    IsColimit.coconePointsIsoOfNatIso
      (isColimitOfPreserves (presheafToSheaf J0 (Type (u + 1)))
        (colimit.isColimit _))
      (colimit.isColimit _)
      ((eqToIso (by
        apply Discrete.functor_ext
        intro i
        rfl :
        (Discrete.functor
            (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)) ⋙
          presheafToSheaf J0 (Type (u + 1)) =
        (Discrete.functor
            (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              { k : d ⟶ V // S'.arrows k }) => SP.obj i.1)) ⋙
          sheafToPresheaf J0 (Type (u + 1)) ⋙ presheafToSheaf J0 (Type (u + 1)))).trans
        ((Functor.isoWhiskerLeft (Discrete.functor
          (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { k : d ⟶ V // S'.arrows k }) => SP.obj i.1))
          (NatIso.ofComponents (fun G =>
            asIso ((sheafificationAdjunction J0 (Type (u + 1))).counit.app G))
            (fun f => (sheafificationAdjunction J0 (Type (u + 1))).counit.naturality f))).trans
          (eqToIso (Functor.comp_id _)))) with hisoCopEq
  let tC' : ((presheafToSheaf J0 (Type (u + 1))).obj
        (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)).obj.obj
        (op W1) :=
    isoCop.inv.hom.app _ tC
  haveI : Presheaf.IsLocallySurjective J0
      ((sheafificationAdjunction J0 (Type (u + 1))).unit.app
        (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)) :=
    Presheaf.isLocallySurjective_toSheafify' J0
      (P := ∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)
  have hT2 : Presheaf.imageSieve
        ((sheafificationAdjunction J0 (Type (u + 1))).unit.app
          (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)) tC' ∈ J0 W1 :=
    Presheaf.imageSieve_mem J0
      ((sheafificationAdjunction J0 (Type (u + 1))).unit.app
        (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)) tC'
  obtain ⟨W2, e2, he2, w2, hw2⟩ := etaleTopology_pointSurj_of_mem
    (ofAlgSpace (D.obj n0)) (algebraicSpace_isDeligneMumford _) hT2 w1
  obtain ⟨tC2, htC2⟩ := he2
  let Fd := Discrete.functor (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)
  let eEval := colimitObjIsoColimitCompEvaluation Fd (op W2)
  let cSig := CofanTypes.sigma (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      { k : d ⟶ V // S'.arrows k }) => ((SP.obj i.1).obj).obj (op W2))
  let fam2 : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      { k : d ⟶ V // S'.arrows k }) → Type (u + 1) :=
    fun i => ((SP.obj i.1).obj).obj (op W2)
  let hcSigIs : IsColimit ((Discrete.functor fam2).coconeTypesEquiv cSig) :=
    Classical.choice ((Functor.CoconeTypes.isColimit_iff cSig).mp
      (CofanTypes.isColimit_sigma fam2))
  set eTy : colimit (Fd ⋙ (evaluation _ _).obj (op W2)) ≅ cSig.pt :=
    (colimit.isColimit _).coconePointsIsoOfNatIso hcSigIs
      (eqToIso (by apply Discrete.functor_ext; intro i; rfl)) with heTyEq
  let z2 : (Σ i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      { k : d ⟶ V // S'.arrows k }), ((SP.obj i.1).obj).obj (op W2)) :=
    (ConcreteCategory.hom eTy.hom) ((ConcreteCategory.hom eEval.hom) tC2)
  obtain ⟨iC, tiC, hz2⟩ : ∃ (i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      { k : d ⟶ V // S'.arrows k })) (ti : ((SP.obj i.1).obj).obj (op W2)),
    (⟨i, ti⟩ : (Σ i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      { k : d ⟶ V // S'.arrows k }), ((SP.obj i.1).obj).obj (op W2))) =
      (ConcreteCategory.hom eTy.hom) ((ConcreteCategory.hom eEval.hom) tC2) :=
    ⟨z2.1, z2.2, rfl⟩
  have hz2eq : (ConcreteCategory.hom eTy.hom) ((ConcreteCategory.hom eEval.hom) tC2) =
      ⟨iC, tiC⟩ := hz2.symm
  have hιeq : (ConcreteCategory.hom eTy.hom)
        ((ConcreteCategory.hom eEval.hom)
          ((Sigma.ι (fun i => (SP.obj i.1).obj) iC).app (op W2) tiC)) =
      ⟨iC, tiC⟩ := by
    have h1 := ConcreteCategory.congr_hom
      (colimitObjIsoColimitCompEvaluation_ι_app_hom Fd ⟨iC⟩ (op W2)) tiC
    simp only [types_comp_apply] at h1
    have h2 := ConcreteCategory.congr_hom
      ((colimit.isColimit (Fd ⋙ (evaluation _ _).obj (op W2))).comp_coconePointsIsoOfNatIso_hom
        hcSigIs (eqToIso (by apply Discrete.functor_ext; intro i; rfl)) ⟨iC⟩) tiC
    simp only [types_comp_apply] at h2
    have h3 : cSig.ι ⟨iC⟩ tiC = (⟨iC, tiC⟩ : cSig.pt) := rfl
    rw [h1]
    simpa [heTyEq, h3] using h2
  have htC2eq : (Sigma.ι (fun i => (SP.obj i.1).obj) iC).app (op W2) tiC = tC2 := by
    have hbij : Function.Bijective (fun x => (ConcreteCategory.hom eTy.hom)
        ((ConcreteCategory.hom eEval.hom) x)) :=
      (ConcreteCategory.bijective_of_isIso eTy.hom).comp
        (ConcreteCategory.bijective_of_isIso eEval.hom)
    exact hbij.injective (hιeq.trans hz2eq.symm)
  have hisoι : (presheafToSheaf J0 (Type (u + 1))).map
        (Sigma.ι (fun i => (SP.obj i.1).obj) iC) ≫ isoCop.hom =
      (sheafificationAdjunction J0 (Type (u + 1))).counit.app (SP.obj iC.1) ≫
        Sigma.ι (fun i => SP.obj i.1) iC := by
    have h := (isColimitOfPreserves (presheafToSheaf J0 (Type (u + 1)))
      (colimit.isColimit (Discrete.functor
        (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)))).comp_coconePointsIsoOfNatIso_hom
      (colimit.isColimit (Discrete.functor
        (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => SP.obj i.1)))
      (((eqToIso (by
        apply Discrete.functor_ext
        intro i
        rfl :
        (Discrete.functor
            (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)) ⋙
          presheafToSheaf J0 (Type (u + 1)) =
        (Discrete.functor
            (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              { k : d ⟶ V // S'.arrows k }) => SP.obj i.1)) ⋙
          sheafToPresheaf J0 (Type (u + 1)) ⋙ presheafToSheaf J0 (Type (u + 1)))).trans
        ((Functor.isoWhiskerLeft (Discrete.functor
          (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { k : d ⟶ V // S'.arrows k }) => SP.obj i.1))
          (NatIso.ofComponents (fun G =>
            asIso ((sheafificationAdjunction J0 (Type (u + 1))).counit.app G))
            (fun f => (sheafificationAdjunction J0 (Type (u + 1))).counit.naturality f))).trans
          (eqToIso (Functor.comp_id _))))) ⟨iC⟩
    simpa [hisoCopEq] using h
  let a1 := ((sheafificationAdjunction J0 (Type (u + 1))).unit.app
    ((SP.obj iC.1).obj)).app (op W2) tiC
  have htri : (ConcreteCategory.hom
        (((sheafToPresheaf J0 (Type (u + 1))).map
          ((sheafificationAdjunction J0 (Type (u + 1))).counit.app
            (SP.obj iC.1))).app (op W2))) a1 = tiC := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        ((sheafificationAdjunction J0 (Type (u + 1))).right_triangle_components
          (SP.obj iC.1)) (op W2)) tiC
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have hClaim1 : (ConcreteCategory.hom (isoCop.hom.hom.app (op W2)))
        ((ConcreteCategory.hom
          (((sheafificationAdjunction J0 (Type (u + 1))).unit.app
            (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)).app (op W2))) tC2) =
      (ConcreteCategory.hom
        ((Sigma.ι (fun i => SP.obj i.1) iC).hom.app (op W2))) tiC := by
    have hunit : (ConcreteCategory.hom
            (((sheafificationAdjunction J0 (Type (u + 1))).unit.app
              (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)).app (op W2))) tC2 =
        (ConcreteCategory.hom
          (((presheafToSheaf J0 (Type (u + 1))).map
            (Sigma.ι (fun i => (SP.obj i.1).obj) iC)).hom.app (op W2))) a1 := by
      rw [← htC2eq]
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          ((sheafificationAdjunction J0 (Type (u + 1))).unit.naturality
            (Sigma.ι (fun i => (SP.obj i.1).obj) iC)) (op W2)) tiC
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h
    rw [hunit]
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (congrArg (sheafToPresheaf J0 (Type (u + 1))).map hisoι) (op W2)) a1
    simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at h2
    rw [htri] at h2
    exact h2
  have hunit2 : (ConcreteCategory.hom (isoCop.hom.hom.app (op W2)))
        ((ConcreteCategory.hom
          (((sheafificationAdjunction J0 (Type (u + 1))).unit.app
            (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => (SP.obj i.1).obj)).app (op W2))) tC2) =
      (ConcreteCategory.hom
        (((∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => SP.obj i.1).obj).map
          e2.op)) tC := by
    rw [htC2]
    have hnat := ConcreteCategory.congr_hom (isoCop.hom.hom.naturality e2.op) tC'
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
    refine hnat.trans ?_
    congr 1
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (congrArg (sheafToPresheaf J0 (Type (u + 1))).map isoCop.inv_hom_id)
        (op W1)) tC
    simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.id_apply] at h
    exact h
  have hιt : (ConcreteCategory.hom ((Sigma.ι (fun i => SP.obj i.1) iC).hom.app (op W2))) tiC =
      (ConcreteCategory.hom
        (((∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => SP.obj i.1).obj).map e2.op)) tC :=
    hClaim1.symm.trans hunit2
  have hdesc : (ConcreteCategory.hom (descSP.hom.app (op W2)))
        ((ConcreteCategory.hom ((Sigma.ι (fun i => SP.obj i.1) iC).hom.app (op W2))) tiC) =
      (ConcreteCategory.hom ((SP.map iC.2.1).hom.app (op W2))) tiC := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (congrArg (sheafToPresheaf J0 (Type (u + 1))).map
          (Sigma.ι_comp_desc (fun i => SP.map i.2.1) iC)) (op W2)) tiC
    simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have hfinal : (ConcreteCategory.hom ((SP.map iC.2.1).hom.app (op W2))) tiC =
      (ConcreteCategory.hom ((SP.obj V).obj.map (e2 ≫ e1).op)) s := by
    rw [← hdesc, hιt]
    have hnat := ConcreteCategory.congr_hom (descSP.hom.naturality e2.op) tC
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
    rw [hnat, htC]
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  refine ⟨W2, e2 ≫ e1, iC, tiC, w2, hfinal, ?_⟩
  calc Points.map (e2 ≫ e1).φ.hom w2
      = Points.map e1.φ.hom (Points.map e2.φ.hom w2) :=
        pointsMap_comp e2.φ.hom e1.φ.hom w2
    _ = Points.map e1.φ.hom w1 := by rw [hw2]
    _ = w := hw1

end HodgeAtoms.Stack
