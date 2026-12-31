module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare.api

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

/-- Transport of `CochainPresentationCompatSquare` along an isomorphism of cochain complexes
whose markings agree in the derived category and whose termwise linearizations are carried
over by the isomorphism. -/
theorem cochainPresentationCompatSquareTransport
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
    (e : C ≅ C')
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
    (hlin : ∀ n : ℤ,
      (lin' n).lin.hom =
        (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map
            (e.inv.f n) ≫
          (lin n).lin.hom ≫
          (dmModulePullback action.smul hX hProd).map (e.hom.f n))
    (iso : DerivedCategory.Q.obj C ≅ K)
    (iso' : DerivedCategory.Q.obj C' ≅ K)
    (hiso : iso.hom =
      (DerivedCategory.Q (C := DifferentialStackModules X)).map e.hom ≫ iso'.hom) :
    CochainPresentationCompatSquare hX action hProd hTriple desc C lin diff_eq iso ↔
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
  have hlin0 : ∀ n : ℤ,
      rawLin C' lin' n =
        F0.map (e.inv.f n) ≫ rawLin C lin n ≫ A0.map (e.hom.f n) := by
    intro n
    have h := hlin n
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
      LP.map (Q.map e.hom) ≫ compP.app C' =
        compP.app C ≫ QP.map (Fmap.map e.hom) := by
    simpa only [LP, compP, Q, QP, Fmap, F0, Functor.comp_map, Functor.comp_obj] using
      (Sheaf.ringedToposPullbackCochainComparison RX RP pTopos).naturality e.hom
  have hnatA :
      LA.map (Q.map e.inv) ≫ compA.app C =
        compA.app C' ≫ QP.map (Amap.map e.inv) := by
    simpa only [LA, compA, Q, QP, Amap, A0, Functor.comp_map, Functor.comp_obj] using
      (Sheaf.ringedToposPullbackCochainComparison RX RP aTopos).naturality e.inv
  have hcomp_aux :
      chainHomOf C' (rawLin C' lin') diff_eq0' ≫ Amap.map e.inv =
        Fmap.map e.inv ≫ chainHomOf C (rawLin C lin) diff_eq0 := by
    apply HomologicalComplex.hom_ext
    intro n
    dsimp only [chainHomOf, Fmap, Amap]
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    have hcancel : A0.map (e.hom.f n) ≫ A0.map (e.inv.f n) = 𝟙 (A0.obj (C.X n)) := by
      rw [← A0.map_comp]
      have hcomp : e.hom.f n ≫ e.inv.f n = 𝟙 (C.X n) := by
        have h := congrArg (fun φ : C ⟶ C => φ.f n) e.hom_inv_id
        simpa [HomologicalComplex.comp_f] using h
      rw [hcomp, A0.map_id]
    rw [hlin0 n]
    simp only [Category.assoc]
    rw [hcancel, Category.comp_id]
  have hcompQ :
      QP.map (Fmap.map e.inv) ≫ QP.map (chainHomOf C (rawLin C lin) diff_eq0) =
        QP.map (chainHomOf C' (rawLin C' lin') diff_eq0') ≫ QP.map (Amap.map e.inv) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcomp_aux]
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
  have hiso_inv :
      iso.inv = iso'.inv ≫ Q.map e.inv := by
    have hiso_iso : iso = Q.mapIso e ≪≫ iso' := by
      apply Iso.ext
      simp only [Iso.trans_hom, Functor.mapIso_hom]
      exact hiso
    rw [hiso_iso, Iso.trans_inv]
    rfl
  have hP :
      compP.app C =
        LP.map (Q.map e.hom) ≫ compP.app C' ≫ QP.map (Fmap.map e.inv) := by
    have hFcomp : Fmap.map e.hom ≫ Fmap.map e.inv = 𝟙 (Fmap.obj C) := by
      rw [← Fmap.map_comp, e.hom_inv_id, Fmap.map_id]
    have hQcomp :
        QP.map (Fmap.map e.hom) ≫ QP.map (Fmap.map e.inv) = 𝟙 _ := by
      rw [← QP.map_comp, hFcomp, QP.map_id]
    have h := congrArg (fun f => f ≫ QP.map (Fmap.map e.inv)) hnatP
    simp only [Category.assoc] at h
    rw [hQcomp] at h
    exact (Category.comp_id (compP.app C)).symm.trans h.symm
  let aIso : LP.obj (Q.obj C) ≅ LP.obj (Q.obj C') := LP.mapIso (Q.mapIso e)
  let bIso : QP.obj (Amap.obj C') ≅ QP.obj (Amap.obj C) :=
    QP.mapIso (Amap.mapIso e.symm)
  have haHom : aIso.hom = LP.map (Q.map e.hom) := rfl
  have hbHom : bIso.hom = QP.map (Amap.map e.inv) := rfl
  have hL :
      LP.map iso.hom ≫ dHom ≫ LA.map iso.inv ≫ compA.app C =
        aIso.hom ≫
          (LP.map iso'.hom ≫ dHom ≫ LA.map iso'.inv ≫ compA.app C') ≫ bIso.hom := by
    rw [haHom, hbHom, hiso, hiso_inv]
    simp only [Functor.map_comp, Category.assoc]
    rw [hnatA]
  have hR :
      compP.app C ≫ QP.map (chainHomOf C (rawLin C lin) diff_eq0) =
        aIso.hom ≫
          (compP.app C' ≫ QP.map (chainHomOf C' (rawLin C' lin') diff_eq0')) ≫
            bIso.hom := by
    rw [haHom, hbHom, hP]
    simp only [Category.assoc]
    rw [hcompQ]
  have hR_raw :
      compP.app C ≫ QP.map (rawCompare C lin diff_eq) =
        aIso.hom ≫
          (compP.app C' ≫ QP.map (rawCompare C' lin' diff_eq')) ≫ bIso.hom := by
    rw [hraw_eqC, hraw_eqC']
    exact hR
  rw [CochainPresentationCompatSquare_iff, CochainPresentationCompatSquare_iff]
  dsimp only
  have hLt := hL
  simp only [LP, LA, compA, Q, QP, Amap, A0,
    pTopos, aTopos, p, RX, RP, P, dHom] at hLt
  have hRt := hR_raw
  simp only [rawCompare, LP, LA, compP, compA, Q, QP, Fmap, Amap, F0, A0,
    pTopos, aTopos, p, RX, RP, P, dHom] at hRt
  constructor
  · intro h
    have h' := h
    rw [hLt, hRt] at h'
    have h2 := (Iso.cancel_iso_hom_left aIso _ _).mp h'
    have h3 := (Iso.cancel_iso_hom_right _ _ bIso).mp h2
    exact h3
  · intro h
    rw [hLt, hRt]
    rw [h]

end HodgeAtoms
