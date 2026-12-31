module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.SheafLevelComplexOfAFamily
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.scheme_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.lemma_b_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Sections of the direct image of `dI W M` over a chart are the sections of `M` over a chart
`Z` of the product of `W` with the cartesian chart. -/
theorem exists_directImageEval_addEquiv {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    [HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)]
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (hcart : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective (fun a : W ⟶ U => (sectionPairPresheaf f V hS hX).map a.op s))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    {W Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (j : Z ≅ W ⨯ U) :
    ∃ E : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj
          ((Stacks.CechSite.SheafLevel.directImage
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) W).obj M)).val.obj
          (op V) ≃+ M.val.obj (op Z),
      ∀ x, E x = M.val.map j.hom.op (directImageEval f hS hX V U s
        ((Stacks.CechSite.SheafLevel.directImage
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) W).obj M) x) := by
  let N := (Stacks.CechSite.SheafLevel.directImage
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) W).obj M
  let F : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj N).val.obj
      (op V) → M.val.obj (op Z) := fun x =>
    M.val.map j.hom.op (show M.val.obj (op (W ⨯ U)) from directImageEval f hS hX V U s N x)
  have hadd : ∀ x y, F (x + y) = F x + F y := fun x y =>
    (congrArg (fun z : M.val.obj (op (W ⨯ U)) => M.val.map j.hom.op z)
      (directImageEval_add f hS hX V U s N x y)).trans (map_add (M.val.map j.hom.op).hom _ _)
  have hbij : Function.Bijective F := by
    haveI : IsIso (M.val.presheaf.map j.hom.op) := inferInstance
    exact (ConcreteCategory.bijective_of_isIso (M.val.presheaf.map j.hom.op)).comp
      (directImageEval_bijective f hS hX V U s hcart N)
  exact ⟨AddEquiv.ofBijective (AddMonoidHom.mk' F hadd) hbij, fun _ => rfl⟩

/-- The sections of the direct image of `dI W M` over a scheme chart `S` of `T`, with their
functions, are the sections of `M` over the chart `W ×_T S` of `Y`. -/
theorem exists_schemeChart_eval {Y T Sw S : Scheme.{u}} (g : Y ⟶ T)
    (W : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (w : Sw ⟶ Y) [Etale w] (φW : W ≅ schemeEtaleObj Y w) (e : S ⟶ T) [Etale e]
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))
    [HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)] :
    ∃ (s : (sectionPairPresheaf (schemeStackMap g) (schemeEtaleObj T e)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).obj
            (op (schemeEtaleObj Y (Limits.pullback.fst g e))))
      (j : schemeEtaleObj Y (Limits.pullback.fst (w ≫ g) e ≫ w) ≅
        W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e))
      (q : Limits.pullback (w ≫ g) e ⟶ Limits.pullback g e)
      (E : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
            (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj
          ((Stacks.CechSite.SheafLevel.directImage
            (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W).obj
              M)).val.obj (op (schemeEtaleObj T e)) ≃+
          M.val.obj (op (schemeEtaleObj Y (Limits.pullback.fst (w ≫ g) e ≫ w)))),
      s.1 = AlgSpace.ofScheme.map (Limits.pullback.snd g e) ∧
      (∀ x, E x = M.val.map j.hom.op (directImageEval (schemeStackMap g)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y) (schemeEtaleObj T e)
        (schemeEtaleObj Y (Limits.pullback.fst g e)) s
        ((Stacks.CechSite.SheafLevel.directImage
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W).obj M)
        x)) ∧
      (∀ (t : Γ(S, ⊤)) x,
        E ((show (ringCatSheaf (structureSheafCommRing
            (schemeStack T).toSchPseudofunctor)).obj.obj (op (schemeEtaleObj T e))
              from schemeEtaleRingEquiv T e t) • x) =
          (show (ringCatSheaf (structureSheafCommRing
            (schemeStack Y).toSchPseudofunctor)).obj.obj
              (op (schemeEtaleObj Y (Limits.pullback.fst (w ≫ g) e ≫ w)))
            from schemeEtaleRingEquiv Y (Limits.pullback.fst (w ≫ g) e ≫ w)
              ((Limits.pullback.snd (w ≫ g) e).appTop t)) • E x) ∧
      (j.hom ≫ prod.fst ≫ φW.hom).φ = AlgSpace.ofScheme.map (Limits.pullback.fst (w ≫ g) e) ∧
      (j.hom ≫ prod.snd).φ = AlgSpace.ofScheme.map q ∧
      q ≫ Limits.pullback.fst g e = Limits.pullback.fst (w ≫ g) e ≫ w ∧
      q ≫ Limits.pullback.snd g e = Limits.pullback.snd (w ≫ g) e := by
  obtain ⟨s, hs, hcart⟩ := exists_schemeSectionPair_pullback g e
  obtain ⟨i, q, hif, his, hqf, hqs⟩ := exists_schemeEtaleObj_prod_iso g e w
  let j : schemeEtaleObj Y (Limits.pullback.fst (w ≫ g) e ≫ w) ≅
      W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e) :=
    i ≪≫ prod.mapIso φW.symm (Iso.refl _)
  have hjf : j.hom ≫ prod.fst ≫ φW.hom = i.hom ≫ prod.fst := by
    simp only [j, Iso.trans_hom, prod.mapIso_hom, Iso.symm_hom, Category.assoc,
      prod.map_fst_assoc, Iso.inv_hom_id, Category.comp_id]
  have hjs : j.hom ≫ prod.snd = i.hom ≫ prod.snd := by
    simp only [j, Iso.trans_hom, prod.mapIso_hom, Iso.refl_hom, Category.assoc,
      prod.map_snd, Category.comp_id]
  obtain ⟨E, hE⟩ := exists_directImageEval_addEquiv (schemeStackMap g)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y) (schemeEtaleObj T e)
    (schemeEtaleObj Y (Limits.pullback.fst g e)) s hcart M j
  refine ⟨s, j, q, E, hs, hE, fun t x => ?_, by rw [hjf, hif], by rw [hjs, his], hqf, hqs⟩
  let N := (Stacks.CechSite.SheafLevel.directImage
    (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W).obj M
  let ev := directImageEval (schemeStackMap g)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y) (schemeEtaleObj T e)
    (schemeEtaleObj Y (Limits.pullback.fst g e)) s N
  let r : (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)).obj.obj
      (op (schemeEtaleObj Y (Limits.pullback.fst g e))) :=
    schemeEtaleRingEquiv Y (Limits.pullback.fst g e) ((Limits.pullback.snd g e).appTop t)
  have h1 : ev ((show (ringCatSheaf (structureSheafCommRing
        (schemeStack T).toSchPseudofunctor)).obj.obj (op (schemeEtaleObj T e))
          from schemeEtaleRingEquiv T e t) • x) = r • ev x :=
    directImageEval_smul_scheme g (Limits.pullback.fst g e) e (Limits.pullback.snd g e) s hs
      N t x
  have h2 : (ringCatSheaf (structureSheafCommRing
        (schemeStack Y).toSchPseudofunctor)).obj.map (j.hom ≫ prod.snd).op r =
      schemeEtaleRingEquiv Y (Limits.pullback.fst (w ≫ g) e ≫ w)
        ((Limits.pullback.snd (w ≫ g) e).appTop t) := by
    refine (schemeEtaleRingEquiv_restrict (T := Y) (j.hom ≫ prod.snd) q
      (by rw [hjs, his]) ((Limits.pullback.snd g e).appTop t)).trans
      (congrArg (schemeEtaleRingEquiv Y (Limits.pullback.fst (w ≫ g) e ≫ w)) ?_)
    rw [← hqs, Scheme.Hom.comp_appTop]
    rfl
  let m : M.val.obj (op (W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e))) := ev x
  have h3 : (show M.val.obj (op (W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e))) from
        r • ev x) =
      (ringCatSheaf (structureSheafCommRing
        (schemeStack Y).toSchPseudofunctor)).obj.map (prod.snd :
          W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e) ⟶ _).op r • m := rfl
  have h4 : M.val.map j.hom.op ((ringCatSheaf (structureSheafCommRing
        (schemeStack Y).toSchPseudofunctor)).obj.map (prod.snd :
          W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e) ⟶ _).op r • m) =
      (ringCatSheaf (structureSheafCommRing
        (schemeStack Y).toSchPseudofunctor)).obj.map (j.hom ≫ prod.snd).op r •
        M.val.map j.hom.op m := by
    refine (M.val.map_smul j.hom.op _ m).trans ?_
    rw [op_comp, Functor.map_comp]
    rfl
  rw [hE, hE]
  change M.val.map j.hom.op (show M.val.obj
    (op (W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e))) from ev _) = _
  rw [h1, h3, h4, h2]
  rfl

/-- **Lemma B, degree zero on a scheme chart:** for `T` affine, `W` étale over `Y` isomorphic
to an affine scheme chart `w : Sw ⟶ Y`, `M` quasi-coherent, and `e : S ⟶ T` étale from an
affine scheme, restriction of sections of `(dI W ⋙ pi) M` from the identity chart to the
chart of `e` is a base change along `O(T₀) ⟶ O(chart)`. -/
theorem directImageComp_baseChange_schemeChart {Y T Sw S : Scheme.{u}} (g : Y ⟶ T)
    [QuasiCompact g] [QuasiSeparated g] (hT : IsAffine T)
    (W : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (w : Sw ⟶ Y) [Etale w] (hSw : IsAffine Sw) (φW : W ≅ schemeEtaleObj Y w)
    (e : S ⟶ T) [Etale e] (hS : IsAffine S)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) M)
    [HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)] :
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive :=
        _root_.Child1 _
    let O := (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj
    let G := ((Stacks.CechSite.SheafLevel.directImage
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W ⋙
        Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj M)
    letI : Algebra (O.obj (op (schemeEtaleObj T (𝟙 T)))) (O.obj (op (schemeEtaleObj T e))) :=
      (O.map ((schemeEtaleObjIdentityIsTerminal T).from (schemeEtaleObj T e)).op).hom.toAlgebra
    letI : Module (O.obj (op (schemeEtaleObj T (𝟙 T)))) (G.val.obj (op (schemeEtaleObj T e))) :=
      Module.compHom _ (O.map ((schemeEtaleObjIdentityIsTerminal T).from
        (schemeEtaleObj T e)).op).hom
    ∀ [IsScalarTower (O.obj (op (schemeEtaleObj T (𝟙 T)))) (O.obj (op (schemeEtaleObj T e)))
      (G.val.obj (op (schemeEtaleObj T e)))],
      IsBaseChange (O.obj (op (schemeEtaleObj T e)))
        (show G.val.obj (op (schemeEtaleObj T (𝟙 T))) →ₗ[O.obj (op (schemeEtaleObj T (𝟙 T)))]
          G.val.obj (op (schemeEtaleObj T e)) from
          (G.val.map ((schemeEtaleObjIdentityIsTerminal T).from (schemeEtaleObj T e)).op).hom) := by
  intro O G instTower
  haveI : IsAffine T := hT
  haveI : IsAffine Sw := hSw
  haveI : IsAffine S := hS
  let T₀ := schemeEtaleObj T (𝟙 T)
  let V1 := schemeEtaleObj T e
  let a1 : V1 ⟶ T₀ := (schemeEtaleObjIdentityIsTerminal T).from V1
  have hv : ∀ {A B : Scheme.{u}} (v : A ⟶ B) [Etale v],
      homOfStrongTrans (schemeEtaleObj B v).v = yoneda.map v := by
    intro A B v _
    ext C x
    exact homOfStrongTrans_app (schemeEtaleObj B v).v C x
  have ha1 : a1.φ = AlgSpace.ofScheme.map e := by
    apply ObjectProperty.hom_ext
    have h := schemeEtaleHom_over a1
    change a1.φ.hom ≫ homOfStrongTrans (schemeEtaleObj T (𝟙 T)).v =
      homOfStrongTrans (schemeEtaleObj T e).v at h
    rw [hv, hv, yoneda.map_id] at h
    exact ((Category.comp_id _).symm.trans h).trans (AlgSpace.ofScheme_map_hom e).symm
  obtain ⟨s0, j0, q0, E0, hs0, hE0ev, hE0smul, hj0f, hj0s, hq0f, hq0s⟩ :=
    exists_schemeChart_eval g W w φW (𝟙 T) M
  obtain ⟨s1, j1, q1, E1, hs1, hE1ev, hE1smul, hj1f, hj1s, hq1f, hq1s⟩ :=
    exists_schemeChart_eval g W w φW e M
  let h : Limits.pullback (w ≫ g) e ⟶ Limits.pullback (w ≫ g) (𝟙 T) :=
    Limits.pullback.lift (Limits.pullback.fst (w ≫ g) e) (Limits.pullback.snd (w ≫ g) e ≫ e)
      (by rw [Category.comp_id, Limits.pullback.condition])
  have hhf : h ≫ Limits.pullback.fst (w ≫ g) (𝟙 T) = Limits.pullback.fst (w ≫ g) e :=
    Limits.pullback.lift_fst _ _ _
  have hhs : h ≫ Limits.pullback.snd (w ≫ g) (𝟙 T) = Limits.pullback.snd (w ≫ g) e ≫ e :=
    Limits.pullback.lift_snd _ _ _
  obtain ⟨c, hc⟩ := exists_schemeEtaleHom
    (A := schemeEtaleObj Y (Limits.pullback.fst (w ≫ g) e ≫ w))
    (B := schemeEtaleObj Y (Limits.pullback.fst (w ≫ g) (𝟙 T) ≫ w))
    (AlgSpace.ofScheme.map h) (by
      rw [hv, hv]
      exact (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w) hhf))))
  let bm : Limits.pullback g e ⟶ Limits.pullback g (𝟙 T) :=
    Limits.pullback.lift (Limits.pullback.fst g e) (Limits.pullback.snd g e ≫ e)
      (by rw [Category.comp_id, Limits.pullback.condition])
  have hbf : bm ≫ Limits.pullback.fst g (𝟙 T) = Limits.pullback.fst g e :=
    Limits.pullback.lift_fst _ _ _
  have hbs : bm ≫ Limits.pullback.snd g (𝟙 T) = Limits.pullback.snd g e ≫ e :=
    Limits.pullback.lift_snd _ _ _
  obtain ⟨b, hb⟩ := exists_schemeEtaleHom
    (A := schemeEtaleObj Y (Limits.pullback.fst g e))
    (B := schemeEtaleObj Y (Limits.pullback.fst g (𝟙 T)))
    (AlgSpace.ofScheme.map bm) (by
      rw [hv, hv]
      exact (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map hbf))
  -- the two product charts are compatible with the restriction maps
  have hsq : j1.hom ≫ prod.map (𝟙 W) b = c ≫ j0.hom := by
    apply Limits.prod.hom_ext
    · rw [← cancel_mono φW.hom]
      simp only [Category.assoc, prod.map_fst_assoc, Category.id_comp]
      refine schemeEtaleHom_ext Y _ _ ?_
      change (j1.hom ≫ prod.fst ≫ φW.hom).φ = c.φ ≫ (j0.hom ≫ prod.fst ≫ φW.hom).φ
      rw [hj1f, hc, hj0f]
      exact (congrArg AlgSpace.ofScheme.map hhf).symm.trans (AlgSpace.ofScheme.map_comp _ _)
    · simp only [Category.assoc, prod.map_snd]
      rw [← Category.assoc j1.hom]
      refine schemeEtaleHom_ext Y _ _ ?_
      change (j1.hom ≫ prod.snd).φ ≫ b.φ = c.φ ≫ (j0.hom ≫ prod.snd).φ
      rw [hj1s, hb, hc, hj0s]
      refine (AlgSpace.ofScheme.map_comp _ _).symm.trans
        ((congrArg AlgSpace.ofScheme.map (Limits.pullback.hom_ext ?_ ?_)).trans
          (AlgSpace.ofScheme.map_comp _ _))
      · exact (Category.assoc q1 bm _).trans ((congrArg (q1 ≫ ·) hbf).trans (hq1f.trans
          ((congrArg (· ≫ w) hhf.symm).trans ((Category.assoc h _ w).trans
            ((congrArg (h ≫ ·) hq0f.symm).trans (Category.assoc h q0 _).symm)))))
      · exact (Category.assoc q1 bm _).trans ((congrArg (q1 ≫ ·) hbs).trans
          ((Category.assoc q1 _ e).symm.trans ((congrArg (· ≫ e) hq1s).trans (hhs.symm.trans
            ((congrArg (h ≫ ·) hq0s.symm).trans (Category.assoc h q0 _).symm)))))
  have hab : ((sectionPairFunctor (schemeStackMap g) (schemeStack_isDeligneMumford T)
        (schemeStack_isDeligneMumford Y)).map a1).hom.app
          (op (schemeEtaleObj Y (Limits.pullback.fst g e))) s1 =
      (sectionPairPresheaf (schemeStackMap g) T₀
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).map b.op s0 := by
    let R := (sectionPairPresheaf (schemeStackMap g) T₀
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).map b.op s0
    have hfst : (((sectionPairFunctor (schemeStackMap g) (schemeStack_isDeligneMumford T)
          (schemeStack_isDeligneMumford Y)).map a1).hom.app
            (op (schemeEtaleObj Y (Limits.pullback.fst g e))) s1).1 = R.1 := by
      rw [sectionPairFunctor_map_fst, hs1, ha1]
      change AlgSpace.ofScheme.map (Limits.pullback.snd g e) ≫ AlgSpace.ofScheme.map e =
        b.φ ≫ s0.1
      rw [hb, hs0]
      exact (AlgSpace.ofScheme.map_comp _ _).symm.trans
        ((congrArg AlgSpace.ofScheme.map hbs.symm).trans (AlgSpace.ofScheme.map_comp _ _))
    have huni := (schemeSectionPair_iff g T₀ (schemeEtaleObj Y (Limits.pullback.fst g e)) R.1).2
      ((schemeSectionPair_iff g T₀ (schemeEtaleObj Y (Limits.pullback.fst g e)) R.1).1 R)
    exact huni.unique hfst rfl
  have hMmap : ∀ {A B C : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
      (f : A ⟶ B) (f' : B ⟶ C) (m : M.val.obj (op C)),
      M.val.map f.op (M.val.map f'.op m) = M.val.map (f ≫ f').op m := by
    intro A B C f f' m
    change M.val.presheaf.map f.op (M.val.presheaf.map f'.op m) =
      M.val.presheaf.map (f ≫ f').op m
    rw [op_comp, Functor.map_comp]
    rfl
  letI : Algebra (O.obj (op T₀)) (O.obj (op V1)) := (O.map a1.op).hom.toAlgebra
  letI : Module (O.obj (op T₀)) (G.val.obj (op V1)) := Module.compHom _ (O.map a1.op).hom
  haveI : IsScalarTower (O.obj (op T₀)) (O.obj (op V1)) (G.val.obj (op V1)) := instTower
  let OY := (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj
  let Z0 := schemeEtaleObj Y (Limits.pullback.fst (w ≫ g) (𝟙 T) ≫ w)
  let Z1 := schemeEtaleObj Y (Limits.pullback.fst (w ≫ g) e ≫ w)
  letI : Algebra (OY.obj (op Z0)) (OY.obj (op Z1)) := (OY.map c.op).hom.toAlgebra
  letI : Module (OY.obj (op Z0)) (M.val.obj (op Z1)) := Module.compHom _ (OY.map c.op).hom
  haveI : IsScalarTower (OY.obj (op Z0)) (OY.obj (op Z1)) (M.val.obj (op Z1)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hZ0 : IsAffineEtaleObject Z0 :=
    (isAffineEtaleObject_iff _).mpr
      ⟨Limits.pullback (w ≫ g) (𝟙 T), inferInstance, ⟨Iso.refl _⟩⟩
  have hZ1 : IsAffineEtaleObject Z1 :=
    (isAffineEtaleObject_iff _).mpr ⟨Limits.pullback (w ≫ g) e, inferInstance, ⟨Iso.refl _⟩⟩
  have hn : IsBaseChange (OY.obj (op Z1))
      (show M.val.obj (op Z0) →ₗ[OY.obj (op Z0)] M.val.obj (op Z1) from
        (M.val.map c.op).hom) :=
    etaleAffineSectionsBaseChange (schemeStack_isDeligneMumford Y) hM hZ0 hZ1 c
  have hpb : IsPullback h (Limits.pullback.snd (w ≫ g) e) (Limits.pullback.snd (w ≫ g) (𝟙 T))
      e := by
    refine IsPullback.of_right (h₁₂ := Limits.pullback.fst (w ≫ g) (𝟙 T)) (v₁₃ := w ≫ g)
      (h₂₂ := 𝟙 T) ?_ hhs (IsPullback.of_hasPullback _ _)
    rw [hhf, Category.comp_id]
    exact IsPullback.of_hasPullback _ _
  let eR := schemeEtaleRingEquiv T (𝟙 T)
  let eR' := schemeEtaleRingEquiv T e
  let eS := schemeEtaleRingEquiv Y (Limits.pullback.fst (w ≫ g) (𝟙 T) ≫ w)
  let eS' := schemeEtaleRingEquiv Y (Limits.pullback.fst (w ≫ g) e ≫ w)
  let φ : O.obj (op T₀) →+* OY.obj (op Z0) := eS.toRingHom.comp
    ((Limits.pullback.snd (w ≫ g) (𝟙 T)).appTop.hom.comp eR.symm.toRingHom)
  let φ' : O.obj (op V1) →+* OY.obj (op Z1) := eS'.toRingHom.comp
    ((Limits.pullback.snd (w ≫ g) e).appTop.hom.comp eR'.symm.toRingHom)
  have hφ : ∀ t, φ (eR t) = eS ((Limits.pullback.snd (w ≫ g) (𝟙 T)).appTop t) := fun t => by
    change eS ((Limits.pullback.snd (w ≫ g) (𝟙 T)).appTop (eR.symm (eR t))) = _
    rw [RingEquiv.symm_apply_apply]
  have hφ' : ∀ t, φ' (eR' t) = eS' ((Limits.pullback.snd (w ≫ g) e).appTop t) := fun t => by
    change eS' ((Limits.pullback.snd (w ≫ g) e).appTop (eR'.symm (eR' t))) = _
    rw [RingEquiv.symm_apply_apply]
  refine isBaseChange_of_isPullback_semilinear hpb.flip eR eR' eS eS'
    (fun t => schemeEtaleRingEquiv_restrict (T := T) a1 e ha1 t)
    (fun t => schemeEtaleRingEquiv_restrict (T := Y) c h hc t) φ φ' hφ hφ'
    (show G.val.obj (op T₀) →ₗ[O.obj (op T₀)] G.val.obj (op V1) from (G.val.map a1.op).hom)
    (show M.val.obj (op Z0) →ₗ[OY.obj (op Z0)] M.val.obj (op Z1) from (M.val.map c.op).hom)
    hn E0 ?_ E1 ?_ ?_
  · intro r x
    obtain ⟨t, rfl⟩ := eR.surjective r
    rw [hφ]
    exact hE0smul t x
  · intro r x
    obtain ⟨t, rfl⟩ := eR'.surjective r
    rw [hφ']
    exact hE1smul t x
  · intro x
    let N := (Stacks.CechSite.SheafLevel.directImage
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) W).obj M
    let ev0 : M.val.obj (op (W ⨯ schemeEtaleObj Y (Limits.pullback.fst g (𝟙 T)))) :=
      directImageEval (schemeStackMap g) (schemeStack_isDeligneMumford T)
        (schemeStack_isDeligneMumford Y) T₀ (schemeEtaleObj Y (Limits.pullback.fst g (𝟙 T))) s0
        N x
    have h1 : (show M.val.obj (op (W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e))) from
          directImageEval (schemeStackMap g) (schemeStack_isDeligneMumford T)
            (schemeStack_isDeligneMumford Y) V1 (schemeEtaleObj Y (Limits.pullback.fst g e)) s1 N
            (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
              (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj N).val.map
                a1.op x)) =
        M.val.map (prod.map (𝟙 W) b).op ev0 :=
      directImageEval_restrict (schemeStackMap g) (schemeStack_isDeligneMumford T)
        (schemeStack_isDeligneMumford Y) s0 s1 a1 b hab N x
    refine (hE1ev _).trans ?_
    refine (congrArg (fun z : M.val.obj
      (op (W ⨯ schemeEtaleObj Y (Limits.pullback.fst g e))) => M.val.map j1.hom.op z) h1).trans ?_
    refine (hMmap j1.hom (prod.map (𝟙 W) b) ev0).trans ?_
    rw [hsq, ← hMmap c j0.hom ev0]
    exact congrArg (fun z : M.val.obj (op Z0) => M.val.map c.op z) (hE0ev x).symm

end HodgeAtoms.Stack
