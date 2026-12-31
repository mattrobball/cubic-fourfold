module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- Transport of `CochainPresentationCompatSquare` along a quasi-isomorphism of cochain
complexes whose termwise linearizations commute with the map and whose derived-category
markings are compatible. Forward direction: no flatness hypothesis needed. -/
theorem cochainPresentationCompatSquare_of_quasiIso_forward
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)}
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {hDerivedTriple : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (tripDom (S := S) (G := G) toBase))}
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (desc : EquivariantActionGroupoidDescent S G hX action K hProd hDerivedProd
      hTriple hDerivedTriple)
    {C C' : CochainComplex (DifferentialStackModules X) ℤ}
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd hTriple (C.X n))
    (diff_eq : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫
          (dmModulePullback action.smul hX hProd).map (C.d n (n + 1)))
    (lin' : ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd hTriple (C'.X n))
    (diff_eq' : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map
          (C'.d n (n + 1)) ≫ (lin' (n + 1)).lin.hom =
        (lin' n).lin.hom ≫
          (dmModulePullback action.smul hX hProd).map (C'.d n (n + 1)))
    (e : C ⟶ C') [QuasiIso e]
    (he_equiv : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map
          (e.f n) ≫ (lin' n).lin.hom =
        (lin n).lin.hom ≫
          (dmModulePullback action.smul hX hProd).map (e.f n))
    (iso : DerivedCategory.Q.obj C ≅ K)
    (iso' : DerivedCategory.Q.obj C' ≅ K)
    (hiso : iso.hom =
      (DerivedCategory.Q (C := DifferentialStackModules X)).map e ≫ iso'.hom) :
    CochainPresentationCompatSquare hX action hProd hTriple desc C lin diff_eq iso →
      CochainPresentationCompatSquare hX action hProd hTriple desc C' lin' diff_eq' iso' := by
  letI := hDerivedProd
  let P := (groupSchemeActionProduct G ⟨X, toBase⟩).X
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let p : StackInGroupoids.Hom P X := groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
  let pTopos := inducedEtaleRingedToposMorphism p hX hProd
  let aTopos := inducedEtaleRingedToposMorphism action.smul hX hProd
  let F0 := Sheaf.modulePullback RX RP pTopos
  let A0 := Sheaf.modulePullback RX RP aTopos
  letI : F0.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP pTopos).choose
  letI : A0.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP aTopos).choose
  let Fmap := F0.mapHomologicalComplex (ComplexShape.up ℤ)
  let Amap := A0.mapHomologicalComplex (ComplexShape.up ℤ)
  let LP := Sheaf.ringedToposTotalLeftPullback RX RP pTopos
  let LA := Sheaf.ringedToposTotalLeftPullback RX RP aTopos
  let compP := Sheaf.ringedToposPullbackCochainComparison RX RP pTopos
  let compA := Sheaf.ringedToposPullbackCochainComparison RX RP aTopos
  let Q := DerivedCategory.Q (C := DifferentialStackModules X)
  let QP := DerivedCategory.Q (C := DifferentialStackModules P)
  let dHom : LP.obj K ⟶ LA.obj K := by
    dsimp only [LP, LA, pTopos, aTopos, p, RX, RP, P]
    exact desc.descentIso.hom
  haveI : IsIso (Q.map e) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (DifferentialStackModules X) e).mpr inferInstance
  have hisoQ : iso.hom = Q.map e ≫ iso'.hom := hiso
  let rawLin (D : CochainComplex (DifferentialStackModules X) ℤ)
      (linD : ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd hTriple (D.X n))
      (n : ℤ) : F0.obj (D.X n) ⟶ A0.obj (D.X n) := by
    have h := (linD n).lin.hom
    unfold dmModulePullback at h
    exact h
  have diff_eq0 : ∀ n : ℤ,
      F0.map (C.d n (n + 1)) ≫ rawLin C lin (n + 1) =
        rawLin C lin n ≫ A0.map (C.d n (n + 1)) := by
    intro n
    have h := diff_eq n
    unfold dmModulePullback at h
    exact h
  have diff_eq0' : ∀ n : ℤ,
      F0.map (C'.d n (n + 1)) ≫ rawLin C' lin' (n + 1) =
        rawLin C' lin' n ≫ A0.map (C'.d n (n + 1)) := by
    intro n
    have h := diff_eq' n
    unfold dmModulePullback at h
    exact h
  have he_equiv0 : ∀ n : ℤ,
      F0.map (e.f n) ≫ rawLin C' lin' n =
        rawLin C lin n ≫ A0.map (e.f n) := by
    intro n
    have h := he_equiv n
    unfold dmModulePullback at h
    exact h
  let rawCompare (D : CochainComplex (DifferentialStackModules X) ℤ)
      (linD : ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd hTriple (D.X n))
      (diffD : ∀ n : ℤ,
        (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
            hX hProd).map (D.d n (n + 1)) ≫ (linD (n + 1)).lin.hom =
          (linD n).lin.hom ≫
            (dmModulePullback action.smul hX hProd).map (D.d n (n + 1))) :
      Fmap.obj D ⟶ Amap.obj D := by
    let F := dmModulePullback p hX hProd
    let A := dmModulePullback action.smul hX hProd
    letI : F.Additive := by
      unfold F dmModulePullback
      exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP pTopos).choose
    letI : A.Additive := by
      unfold A dmModulePullback
      exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP aTopos).choose
    let chainHom : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj D ⟶
        (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj D :=
      { f := fun n => (linD n).lin.hom
        comm' := fun i j hij => by
          have hj : j = i + 1 := by
            change i + 1 = j at hij
            exact hij.symm
          subst hj
          exact (diffD i).symm }
    have h := chainHom
    unfold F A dmModulePullback at h
    exact h
  let chainHomOf
      (D : CochainComplex (DifferentialStackModules X) ℤ)
      (linD : ∀ n : ℤ, F0.obj (D.X n) ⟶ A0.obj (D.X n))
      (diffD : ∀ n : ℤ,
        F0.map (D.d n (n + 1)) ≫ linD (n + 1) =
          linD n ≫ A0.map (D.d n (n + 1))) :
      Fmap.obj D ⟶ Amap.obj D :=
    { f := linD
      comm' := fun i j hij => by
        have hj : j = i + 1 := by
          change i + 1 = j at hij
          exact hij.symm
        subst hj
        exact (diffD i).symm }
  have hnatP :
      LP.map (Q.map e) ≫ compP.app C' =
        compP.app C ≫ QP.map (Fmap.map e) := by
    simpa only [LP, compP, Q, QP, Fmap, F0, Functor.comp_map, Functor.comp_obj] using
      (Sheaf.ringedToposPullbackCochainComparison RX RP pTopos).naturality e
  have hnatA :
      LA.map (Q.map e) ≫ compA.app C' =
        compA.app C ≫ QP.map (Amap.map e) := by
    simpa only [LA, compA, Q, QP, Amap, A0, Functor.comp_map, Functor.comp_obj] using
      (Sheaf.ringedToposPullbackCochainComparison RX RP aTopos).naturality e
  have hraw_eqC :
      rawCompare C lin diff_eq = chainHomOf C (rawLin C lin) diff_eq0 := by
    apply HomologicalComplex.hom_ext
    intro n
    dsimp only [rawCompare, chainHomOf, rawLin]
  have hraw_eqC' :
      rawCompare C' lin' diff_eq' = chainHomOf C' (rawLin C' lin') diff_eq0' := by
    apply HomologicalComplex.hom_ext
    intro n
    dsimp only [rawCompare, chainHomOf, rawLin]
  have hcomp :
      chainHomOf C (rawLin C lin) diff_eq0 ≫ Amap.map e =
        Fmap.map e ≫ chainHomOf C' (rawLin C' lin') diff_eq0' := by
    apply HomologicalComplex.hom_ext
    intro n
    dsimp only [chainHomOf, Fmap, Amap]
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    exact (he_equiv0 n).symm
  have hiso_inv : iso.inv = iso'.inv ≫ inv (Q.map e) := by
    have hiso_iso : iso = (asIso (Q.map e)) ≪≫ iso' := by
      apply Iso.ext
      simp only [Iso.trans_hom, asIso_hom]
      exact hisoQ
    rw [hiso_iso, Iso.trans_inv, asIso_inv]
  have hinv : LA.map (inv (Q.map e)) ≫ LA.map (Q.map e) = 𝟙 _ := by
    rw [← LA.map_comp, CategoryTheory.IsIso.inv_hom_id, LA.map_id]
  have step1 : LA.map iso.inv ≫ compA.app C ≫ QP.map (Amap.map e)
      = LA.map iso'.inv ≫ compA.app C' := by
    calc LA.map iso.inv ≫ compA.app C ≫ QP.map (Amap.map e)
        = LA.map iso'.inv ≫ LA.map (inv (Q.map e)) ≫
            (compA.app C ≫ QP.map (Amap.map e)) := by
          rw [hiso_inv, LA.map_comp]
          simp only [Category.assoc]
      _ = LA.map iso'.inv ≫ (LA.map (inv (Q.map e)) ≫ LA.map (Q.map e)) ≫
            compA.app C' := by
          rw [← hnatA]
          simp only [Category.assoc]
      _ = LA.map iso'.inv ≫ 𝟙 _ ≫ compA.app C' := by
          rw [hinv]
      _ = LA.map iso'.inv ≫ compA.app C' := by
          rw [Category.id_comp]
  have hLe : LP.map iso.hom ≫ dHom ≫ LA.map iso.inv ≫ compA.app C ≫
        QP.map (Amap.map e) =
      LP.map (Q.map e) ≫
        (LP.map iso'.hom ≫ dHom ≫ LA.map iso'.inv ≫ compA.app C') := by
    rw [hisoQ, Functor.map_comp, step1]
    simp only [Category.assoc]
  have hRe : compP.app C ≫ QP.map (rawCompare C lin diff_eq) ≫ QP.map (Amap.map e) =
      LP.map (Q.map e) ≫ (compP.app C' ≫ QP.map (rawCompare C' lin' diff_eq')) := by
    calc compP.app C ≫ QP.map (rawCompare C lin diff_eq) ≫ QP.map (Amap.map e)
        = compP.app C ≫ QP.map (chainHomOf C (rawLin C lin) diff_eq0) ≫
            QP.map (Amap.map e) := by
          rw [hraw_eqC]
      _ = compP.app C ≫ QP.map (chainHomOf C (rawLin C lin) diff_eq0 ≫ Amap.map e) := by
          rw [← Functor.map_comp]
      _ = compP.app C ≫ QP.map (Fmap.map e ≫
            chainHomOf C' (rawLin C' lin') diff_eq0') := by
          rw [hcomp]
      _ = compP.app C ≫ (QP.map (Fmap.map e) ≫
            QP.map (chainHomOf C' (rawLin C' lin') diff_eq0')) := by
          rw [Functor.map_comp]
      _ = (compP.app C ≫ QP.map (Fmap.map e)) ≫
            QP.map (chainHomOf C' (rawLin C' lin') diff_eq0') := by
          rw [← Category.assoc]
      _ = LP.map (Q.map e) ≫ compP.app C' ≫
            QP.map (chainHomOf C' (rawLin C' lin') diff_eq0') := by
          rw [← hnatP]
          simp only [Category.assoc]
      _ = LP.map (Q.map e) ≫ (compP.app C' ≫
            QP.map (rawCompare C' lin' diff_eq')) := by
          rw [← hraw_eqC']
  rw [CochainPresentationCompatSquare_iff, CochainPresentationCompatSquare_iff]
  dsimp only
  intro h
  have hC : LP.map iso.hom ≫ dHom ≫ LA.map iso.inv ≫ compA.app C =
      compP.app C ≫ QP.map (rawCompare C lin diff_eq) := h
  have hA := congrArg (fun f => f ≫ QP.map (Amap.map e)) hC
  simp only [Category.assoc] at hA
  rw [hLe, hRe] at hA
  exact (cancel_epi (LP.map (Q.map e))).mp hA

/-- Transport of `CochainPresentationCompatSquare` along a quasi-isomorphism of cochain
complexes, backward direction. Here the action pullback is required to preserve finite
limits and colimits (flatness of the action map), so that the action pullback of the
quasi-isomorphism is again a quasi-isomorphism and the marking can be cancelled on the
right. -/
theorem cochainPresentationCompatSquare_of_quasiIso_backward
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)}
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {hDerivedTriple : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (tripDom (S := S) (G := G) toBase))}
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (desc : EquivariantActionGroupoidDescent S G hX action K hProd hDerivedProd
      hTriple hDerivedTriple)
    {C C' : CochainComplex (DifferentialStackModules X) ℤ}
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd hTriple (C.X n))
    (diff_eq : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫
          (dmModulePullback action.smul hX hProd).map (C.d n (n + 1)))
    (lin' : ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd hTriple (C'.X n))
    (diff_eq' : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map
          (C'.d n (n + 1)) ≫ (lin' (n + 1)).lin.hom =
        (lin' n).lin.hom ≫
          (dmModulePullback action.smul hX hProd).map (C'.d n (n + 1)))
    (e : C ⟶ C') [QuasiIso e]
    (he_equiv : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map
          (e.f n) ≫ (lin' n).lin.hom =
        (lin n).lin.hom ≫
          (dmModulePullback action.smul hX hProd).map (e.f n))
    (iso : DerivedCategory.Q.obj C ≅ K)
    (iso' : DerivedCategory.Q.obj C' ≅ K)
    (hiso : iso.hom =
      (DerivedCategory.Q (C := DifferentialStackModules X)).map e ≫ iso'.hom)
    (hflatAct : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) action.smul) :
    CochainPresentationCompatSquare hX action hProd hTriple desc C' lin' diff_eq' iso' →
      CochainPresentationCompatSquare hX action hProd hTriple desc C lin diff_eq iso := by
  letI := hDerivedProd
  let P := (groupSchemeActionProduct G ⟨X, toBase⟩).X
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let p : StackInGroupoids.Hom P X := groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
  let pTopos := inducedEtaleRingedToposMorphism p hX hProd
  let aTopos := inducedEtaleRingedToposMorphism action.smul hX hProd
  let F0 := Sheaf.modulePullback RX RP pTopos
  let A0 := Sheaf.modulePullback RX RP aTopos
  letI : F0.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP pTopos).choose
  letI : A0.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP aTopos).choose
  let Fmap := F0.mapHomologicalComplex (ComplexShape.up ℤ)
  let Amap := A0.mapHomologicalComplex (ComplexShape.up ℤ)
  let LP := Sheaf.ringedToposTotalLeftPullback RX RP pTopos
  let LA := Sheaf.ringedToposTotalLeftPullback RX RP aTopos
  let compP := Sheaf.ringedToposPullbackCochainComparison RX RP pTopos
  let compA := Sheaf.ringedToposPullbackCochainComparison RX RP aTopos
  let Q := DerivedCategory.Q (C := DifferentialStackModules X)
  let QP := DerivedCategory.Q (C := DifferentialStackModules P)
  let dHom : LP.obj K ⟶ LA.obj K := by
    dsimp only [LP, LA, pTopos, aTopos, p, RX, RP, P]
    exact desc.descentIso.hom
  haveI : IsIso (Q.map e) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (DifferentialStackModules X) e).mpr inferInstance
  have hisoQ : iso.hom = Q.map e ≫ iso'.hom := hiso
  -- the action pullback preserves finite limits and colimits, hence homology
  have hA0 := HodgeAtoms.Stack.representableFlat_modulePullback_exact action.smul hX hProd hflatAct
  haveI : PreservesFiniteLimits A0 := hA0.1
  haveI : PreservesFiniteColimits A0 := hA0.2
  haveI : A0.PreservesHomology :=
    ⟨fun {X Y} f =>
        show PreservesLimit (parallelPair f 0) A0 from
          (inferInstance : PreservesLimitsOfShape WalkingParallelPair A0).preservesLimit,
      fun {X Y} f =>
        show PreservesColimit (parallelPair f 0) A0 from
          (inferInstance : PreservesColimitsOfShape WalkingParallelPair A0).preservesColimit⟩
  haveI : IsIso (QP.map (Amap.map e)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (DifferentialStackModules P) (Amap.map e)).mpr inferInstance
  let rawLin (D : CochainComplex (DifferentialStackModules X) ℤ)
      (linD : ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd hTriple (D.X n))
      (n : ℤ) : F0.obj (D.X n) ⟶ A0.obj (D.X n) := by
    have h := (linD n).lin.hom
    unfold dmModulePullback at h
    exact h
  have diff_eq0 : ∀ n : ℤ,
      F0.map (C.d n (n + 1)) ≫ rawLin C lin (n + 1) =
        rawLin C lin n ≫ A0.map (C.d n (n + 1)) := by
    intro n
    have h := diff_eq n
    unfold dmModulePullback at h
    exact h
  have diff_eq0' : ∀ n : ℤ,
      F0.map (C'.d n (n + 1)) ≫ rawLin C' lin' (n + 1) =
        rawLin C' lin' n ≫ A0.map (C'.d n (n + 1)) := by
    intro n
    have h := diff_eq' n
    unfold dmModulePullback at h
    exact h
  have he_equiv0 : ∀ n : ℤ,
      F0.map (e.f n) ≫ rawLin C' lin' n =
        rawLin C lin n ≫ A0.map (e.f n) := by
    intro n
    have h := he_equiv n
    unfold dmModulePullback at h
    exact h
  let rawCompare (D : CochainComplex (DifferentialStackModules X) ℤ)
      (linD : ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd hTriple (D.X n))
      (diffD : ∀ n : ℤ,
        (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
            hX hProd).map (D.d n (n + 1)) ≫ (linD (n + 1)).lin.hom =
          (linD n).lin.hom ≫
            (dmModulePullback action.smul hX hProd).map (D.d n (n + 1))) :
      Fmap.obj D ⟶ Amap.obj D := by
    let F := dmModulePullback p hX hProd
    let A := dmModulePullback action.smul hX hProd
    letI : F.Additive := by
      unfold F dmModulePullback
      exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP pTopos).choose
    letI : A.Additive := by
      unfold A dmModulePullback
      exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP aTopos).choose
    let chainHom : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj D ⟶
        (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj D :=
      { f := fun n => (linD n).lin.hom
        comm' := fun i j hij => by
          have hj : j = i + 1 := by
            change i + 1 = j at hij
            exact hij.symm
          subst hj
          exact (diffD i).symm }
    have h := chainHom
    unfold F A dmModulePullback at h
    exact h
  let chainHomOf
      (D : CochainComplex (DifferentialStackModules X) ℤ)
      (linD : ∀ n : ℤ, F0.obj (D.X n) ⟶ A0.obj (D.X n))
      (diffD : ∀ n : ℤ,
        F0.map (D.d n (n + 1)) ≫ linD (n + 1) =
          linD n ≫ A0.map (D.d n (n + 1))) :
      Fmap.obj D ⟶ Amap.obj D :=
    { f := linD
      comm' := fun i j hij => by
        have hj : j = i + 1 := by
          change i + 1 = j at hij
          exact hij.symm
        subst hj
        exact (diffD i).symm }
  have hnatP :
      LP.map (Q.map e) ≫ compP.app C' =
        compP.app C ≫ QP.map (Fmap.map e) := by
    simpa only [LP, compP, Q, QP, Fmap, F0, Functor.comp_map, Functor.comp_obj] using
      (Sheaf.ringedToposPullbackCochainComparison RX RP pTopos).naturality e
  have hnatA :
      LA.map (Q.map e) ≫ compA.app C' =
        compA.app C ≫ QP.map (Amap.map e) := by
    simpa only [LA, compA, Q, QP, Amap, A0, Functor.comp_map, Functor.comp_obj] using
      (Sheaf.ringedToposPullbackCochainComparison RX RP aTopos).naturality e
  have hraw_eqC :
      rawCompare C lin diff_eq = chainHomOf C (rawLin C lin) diff_eq0 := by
    apply HomologicalComplex.hom_ext
    intro n
    dsimp only [rawCompare, chainHomOf, rawLin]
  have hraw_eqC' :
      rawCompare C' lin' diff_eq' = chainHomOf C' (rawLin C' lin') diff_eq0' := by
    apply HomologicalComplex.hom_ext
    intro n
    dsimp only [rawCompare, chainHomOf, rawLin]
  have hcomp :
      chainHomOf C (rawLin C lin) diff_eq0 ≫ Amap.map e =
        Fmap.map e ≫ chainHomOf C' (rawLin C' lin') diff_eq0' := by
    apply HomologicalComplex.hom_ext
    intro n
    dsimp only [chainHomOf, Fmap, Amap]
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    exact (he_equiv0 n).symm
  have hiso_inv : iso.inv = iso'.inv ≫ inv (Q.map e) := by
    have hiso_iso : iso = (asIso (Q.map e)) ≪≫ iso' := by
      apply Iso.ext
      simp only [Iso.trans_hom, asIso_hom]
      exact hisoQ
    rw [hiso_iso, Iso.trans_inv, asIso_inv]
  have hinv : LA.map (inv (Q.map e)) ≫ LA.map (Q.map e) = 𝟙 _ := by
    rw [← LA.map_comp, CategoryTheory.IsIso.inv_hom_id, LA.map_id]
  have step1 : LA.map iso.inv ≫ compA.app C ≫ QP.map (Amap.map e)
      = LA.map iso'.inv ≫ compA.app C' := by
    calc LA.map iso.inv ≫ compA.app C ≫ QP.map (Amap.map e)
        = LA.map iso'.inv ≫ LA.map (inv (Q.map e)) ≫
            (compA.app C ≫ QP.map (Amap.map e)) := by
          rw [hiso_inv, LA.map_comp]
          simp only [Category.assoc]
      _ = LA.map iso'.inv ≫ (LA.map (inv (Q.map e)) ≫ LA.map (Q.map e)) ≫
            compA.app C' := by
          rw [← hnatA]
          simp only [Category.assoc]
      _ = LA.map iso'.inv ≫ 𝟙 _ ≫ compA.app C' := by
          rw [hinv]
      _ = LA.map iso'.inv ≫ compA.app C' := by
          rw [Category.id_comp]
  have hLe : LP.map iso.hom ≫ dHom ≫ LA.map iso.inv ≫ compA.app C ≫
        QP.map (Amap.map e) =
      LP.map (Q.map e) ≫
        (LP.map iso'.hom ≫ dHom ≫ LA.map iso'.inv ≫ compA.app C') := by
    rw [hisoQ, Functor.map_comp, step1]
    simp only [Category.assoc]
  have hRe : compP.app C ≫ QP.map (rawCompare C lin diff_eq) ≫ QP.map (Amap.map e) =
      LP.map (Q.map e) ≫ (compP.app C' ≫ QP.map (rawCompare C' lin' diff_eq')) := by
    calc compP.app C ≫ QP.map (rawCompare C lin diff_eq) ≫ QP.map (Amap.map e)
        = compP.app C ≫ QP.map (chainHomOf C (rawLin C lin) diff_eq0) ≫
            QP.map (Amap.map e) := by
          rw [hraw_eqC]
      _ = compP.app C ≫ QP.map (chainHomOf C (rawLin C lin) diff_eq0 ≫ Amap.map e) := by
          rw [← Functor.map_comp]
      _ = compP.app C ≫ QP.map (Fmap.map e ≫
            chainHomOf C' (rawLin C' lin') diff_eq0') := by
          rw [hcomp]
      _ = compP.app C ≫ (QP.map (Fmap.map e) ≫
            QP.map (chainHomOf C' (rawLin C' lin') diff_eq0')) := by
          rw [Functor.map_comp]
      _ = (compP.app C ≫ QP.map (Fmap.map e)) ≫
            QP.map (chainHomOf C' (rawLin C' lin') diff_eq0') := by
          rw [← Category.assoc]
      _ = LP.map (Q.map e) ≫ compP.app C' ≫
            QP.map (chainHomOf C' (rawLin C' lin') diff_eq0') := by
          rw [← hnatP]
          simp only [Category.assoc]
      _ = LP.map (Q.map e) ≫ (compP.app C' ≫
            QP.map (rawCompare C' lin' diff_eq')) := by
          rw [← hraw_eqC']
  rw [CochainPresentationCompatSquare_iff, CochainPresentationCompatSquare_iff]
  dsimp only
  intro h
  have h' : LP.map iso'.hom ≫ dHom ≫ LA.map iso'.inv ≫ compA.app C' =
      compP.app C' ≫ QP.map (rawCompare C' lin' diff_eq') := h
  have h2 := hLe.trans ((congrArg (fun f => LP.map (Q.map e) ≫ f) h').trans hRe.symm)
  simp only [← Category.assoc] at h2
  have h2' := (cancel_mono (QP.map (Amap.map e))).mp h2
  have hC : LP.map iso.hom ≫ dHom ≫ LA.map iso.inv ≫ compA.app C =
      compP.app C ≫ QP.map (rawCompare C lin diff_eq) := by
    simpa only [Category.assoc] using h2'
  exact hC

end HodgeAtoms
