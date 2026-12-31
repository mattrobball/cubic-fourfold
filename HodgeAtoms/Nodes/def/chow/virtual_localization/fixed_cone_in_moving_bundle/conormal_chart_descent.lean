module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.fpqc_exact_reflection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Faithfully flat descent of a chart-level conormal surjection and exact presentation

Given a flat Cartesian pullback square `sq : IsPullback i' π_U π_T i_A` of closed immersions
with `π_U : U' ⟶ U_A` an fpqc covering morphism, a morphism
`q' : π_U^* E_A ⟶ i'.conormal` satisfying the fpqc descent condition descends uniquely to
`q_A : E_A ⟶ i_A.conormal` with `π_U^* q_A ≫ conormalCartesianMap sq = q'`.
Moreover, `Epi q'` implies `Epi q_A`, and exactness of `π_U^* E₁_A ⟶ π_U^* E_A ⟶ i'.conormal`
implies `d_A ≫ q_A = 0` and exactness of `E₁_A ⟶ E_A ⟶ i_A.conormal`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The chart component of `conormal_chart_descend_existsUnique`, read on underlying
modules, is `g` itself: the two `eqToIso` identifications are identities. -/
theorem conormal_homMk_eq {U_A U' : Scheme.{u}} {π_U : U' ⟶ U_A}
    (A B : QuasicoherentSheaf U_A)
    (g : (Scheme.Modules.pullback π_U).obj A.obj ⟶ (Scheme.Modules.pullback π_U).obj B.obj) :
    (ObjectProperty.homMk
      ((eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj π_U.op.toLoc A)).hom ≫
        g ≫ (eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj π_U.op.toLoc B)).inv) :
      (Descent.qcohPseudofunctor.map π_U.op.toLoc).toFunctor.obj A ⟶
        (Descent.qcohPseudofunctor.map π_U.op.toLoc).toFunctor.obj B).hom = g := by
  simp only [ObjectProperty.homMk_hom, eqToIso.hom, eqToIso.inv, eqToHom_refl,
    Category.id_comp]
  exact Category.comp_id g

/-- The descent condition for a morphism of canonical descent data, read on underlying
modules: the module-level equation `hD` of `conormal_chart_descend_existsUnique` gives
the commutation with the gluing morphisms over `pullback π_U π_U`. -/
theorem conormal_comm_of_modules {U_A U' : Scheme.{u}} {π_U : U' ⟶ U_A}
    (A B : QuasicoherentSheaf U_A)
    (g : (Scheme.Modules.pullback π_U).obj A.obj ⟶ (Scheme.Modules.pullback π_U).obj B.obj)
    (hD : (Scheme.Modules.pullback (pullback.snd π_U π_U)).map g ≫
        (Scheme.Modules.pullbackComp (pullback.snd π_U π_U) π_U).hom.app B.obj ≫
          (Scheme.Modules.pullbackCongr pullback.condition.symm).hom.app B.obj ≫
            (Scheme.Modules.pullbackComp (pullback.fst π_U π_U) π_U).inv.app B.obj =
      ((Scheme.Modules.pullbackComp (pullback.snd π_U π_U) π_U).hom.app A.obj ≫
          (Scheme.Modules.pullbackCongr pullback.condition.symm).hom.app A.obj ≫
            (Scheme.Modules.pullbackComp (pullback.fst π_U π_U) π_U).inv.app A.obj) ≫
        (Scheme.Modules.pullback (pullback.fst π_U π_U)).map g)
    (φ : ∀ _ : PUnit.{1},
      (Descent.qcohPseudofunctor.map π_U.op.toLoc).toFunctor.obj A ⟶
        (Descent.qcohPseudofunctor.map π_U.op.toLoc).toFunctor.obj B)
    (hφ : ∀ i, (φ i).hom = g) (i j : PUnit.{1}) :
    (Descent.qcohPseudofunctor.map (pullback.snd π_U π_U).op.toLoc).toFunctor.map (φ i) ≫
      ((Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)).obj B).hom
        (i₁ := i) (i₂ := j)
        (pullback.snd π_U π_U ≫ π_U) (pullback.snd π_U π_U) (pullback.fst π_U π_U)
        rfl pullback.condition =
    ((Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)).obj A).hom
        (i₁ := i) (i₂ := j)
        (pullback.snd π_U π_U ≫ π_U) (pullback.snd π_U π_U) (pullback.fst π_U π_U)
        rfl pullback.condition ≫
      (Descent.qcohPseudofunctor.map (pullback.fst π_U π_U).op.toLoc).toFunctor.map
        (φ j) := by
  rw [Pseudofunctor.DescentData.toDescentData_obj_hom,
    Pseudofunctor.DescentData.toDescentData_obj_hom,
    Pseudofunctor.compIso_inv, Pseudofunctor.compIso_inv,
    Pseudofunctor.compIso_hom, Pseudofunctor.compIso_hom]
  -- Read the goal on underlying modules through the inclusion of quasi-coherent
  -- modules. The category `qcohPseudofunctor.obj T` is `QuasicoherentSheaf T`
  -- only up to unfolding, so `ObjectProperty.FullSubcategory.comp_hom` does not
  -- apply to the goal; `hι` states `ι_map` for this category (as in TauCeti's
  -- `qcohPseudofunctor_descentData_hom_comm`).
  let ι : Descent.qcohPseudofunctor.obj ⟨op (pullback π_U π_U)⟩ ⥤
      (pullback π_U π_U).Modules :=
    (Descent.isQuasicoherent.prop _).ι
  have hι {E F} (a : E ⟶ F) : ι.map a = a.hom := rfl
  haveI : ι.Faithful :=
    inferInstanceAs ((Descent.isQuasicoherent.prop ⟨op (pullback π_U π_U)⟩).ι).Faithful
  apply ι.map_injective
  simp only [Functor.map_comp]
  simp only [hι, hφ,
    Descent.qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom,
    Descent.qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom π_U
      (pullback.fst π_U π_U) (pullback.snd π_U π_U ≫ π_U) pullback.condition,
    Descent.qcohPseudofunctor_map_toFunctor_map_hom]
  -- Merge the two identifications of `(snd ≫ π_U)^*` and `(fst ≫ π_U)^*`.
  have key (M : U_A.Modules) :
      (Scheme.Modules.pullbackComp (pullback.snd π_U π_U) π_U).hom.app M ≫
        (Scheme.Modules.pullbackCongr pullback.condition.symm).hom.app M ≫
          (Scheme.Modules.pullbackComp (pullback.fst π_U π_U) π_U).inv.app M =
      ((Scheme.Modules.pullbackComp (pullback.snd π_U π_U) π_U).hom.app M ≫
        (Scheme.Modules.pullbackCongr (rfl : pullback.snd π_U π_U ≫ π_U = _)).hom.app M) ≫
        (Scheme.Modules.pullbackCongr pullback.condition).inv.app M ≫
          (Scheme.Modules.pullbackComp (pullback.fst π_U π_U) π_U).inv.app M := by
    simp [Scheme.Modules.pullbackCongr]
  exact (congrArg (_ ≫ ·) (key _)).trans (hD.trans (congrArg (· ≫ _) (key _).symm))

/-- The morphism of canonical descent data built from `g` and the commutation `comm`
in `conormal_descend_factor_existsUnique`, with chart component `g`. -/
theorem conormal_gDesc_exists {U_A U' : Scheme.{u}} {π_U : U' ⟶ U_A}
    (A B : QuasicoherentSheaf U_A)
    (g : (Scheme.Modules.pullback π_U).obj A.obj ⟶ (Scheme.Modules.pullback π_U).obj B.obj)
    (h : ∀ _ _ : PUnit.{1}, IsPullback (pullback.snd π_U π_U) (pullback.fst π_U π_U) π_U π_U)
    (comm : ∀ i j : PUnit.{1},
      (Descent.qcohPseudofunctor.map (pullback.snd π_U π_U).op.toLoc).toFunctor.map
          (ObjectProperty.homMk
            ((eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj π_U.op.toLoc A)).hom ≫
              g ≫ (eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj
                π_U.op.toLoc B)).inv) :
            (Descent.qcohPseudofunctor.map π_U.op.toLoc).toFunctor.obj A ⟶
              (Descent.qcohPseudofunctor.map π_U.op.toLoc).toFunctor.obj B) ≫
        ((Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)).obj B).hom
          (i₁ := i) (i₂ := j)
          (pullback.snd π_U π_U ≫ π_U) (pullback.snd π_U π_U) (pullback.fst π_U π_U)
          rfl pullback.condition =
      ((Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)).obj A).hom
          (i₁ := i) (i₂ := j)
          (pullback.snd π_U π_U ≫ π_U) (pullback.snd π_U π_U) (pullback.fst π_U π_U)
          rfl pullback.condition ≫
        (Descent.qcohPseudofunctor.map (pullback.fst π_U π_U).op.toLoc).toFunctor.map
          (ObjectProperty.homMk
            ((eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj π_U.op.toLoc A)).hom ≫
              g ≫ (eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj
                π_U.op.toLoc B)).inv) :
            (Descent.qcohPseudofunctor.map π_U.op.toLoc).toFunctor.obj A ⟶
              (Descent.qcohPseudofunctor.map π_U.op.toLoc).toFunctor.obj B)) :
    ∃ ψ : (Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)).obj A ⟶
        (Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)).obj B,
      (ψ.hom PUnit.unit).hom = g := by
  refine ⟨Pseudofunctor.DescentData.homMkOfIsPullback
    (fun _ =>
      ObjectProperty.homMk
        ((eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj π_U.op.toLoc A)).hom ≫
          g ≫ (eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj
            π_U.op.toLoc B)).inv)) h comm, ?_⟩
  rw [Pseudofunctor.DescentData.homMkOfIsPullback_hom]
  exact conormal_homMk_eq A B g

/-- The pullback of the descended morphism `conormal_gDesc_exists` to the chart is the
chart component `g`. -/
theorem conormal_pullback_preimage {U_A U' : Scheme.{u}} {π_U : U' ⟶ U_A}
    (A B : QuasicoherentSheaf U_A)
    (g : (Scheme.Modules.pullback π_U).obj A.obj ⟶ (Scheme.Modules.pullback π_U).obj B.obj)
    [CategoryTheory.Functor.IsEquivalence
      (Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U))]
    (ψ : (Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)).obj A ⟶
      (Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)).obj B)
    (hψ : (ψ.hom PUnit.unit).hom = g) :
    (Scheme.Modules.pullback π_U).map
      (((Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)).preimage ψ).hom) =
      g := by
  let F := Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)
  haveI : F.IsEquivalence := inferInstanceAs
    (CategoryTheory.Functor.IsEquivalence
      (Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)))
  have h := congrArg (fun (η : F.obj A ⟶ F.obj B) => (η.hom PUnit.unit).hom)
    (F.map_preimage ψ)
  rw [Pseudofunctor.toDescentData_map_hom,
    Descent.qcohPseudofunctor_map_toFunctor_map_hom] at h
  exact h.trans hψ

/-- The descended morphism of `conormal_chart_descend_existsUnique` at the level of the
factorization alone: there is a unique `q_A` with `(pullback π_U).map q_A ≫ cart = q'`. -/
theorem conormal_descend_factor_existsUnique {U_A U' T_A T' : Scheme.{u}}
    {i_A : U_A ⟶ T_A} {i' : U' ⟶ T'}
    [IsClosedImmersion i_A] [IsClosedImmersion i']
    {π_U : U' ⟶ U_A} {π_T : T' ⟶ T_A} [Flat π_U] [Flat π_T]
    (hCover : Sieve.ofArrows (fun _ : PUnit.{1} => U') (fun _ => π_U) ∈ Scheme.fpqcTopology U_A)
    (sq : IsPullback i' π_U π_T i_A)
    (E_A : FiniteLocallyFreeSheaf U_A)
    (q' : (Scheme.Modules.pullback π_U).obj E_A.obj ⟶ i'.conormal.obj)
    (hDesc :
      letI : IsIso (conormalCartesianMap sq) := relativeAmbientDifferenceFlatConormalIso sq
      let g : (Scheme.Modules.pullback π_U).obj E_A.obj ⟶
          (Scheme.Modules.pullback π_U).obj i_A.conormal.obj :=
        q' ≫ inv (conormalCartesianMap sq)
      (Scheme.Modules.pullback (pullback.snd π_U π_U)).map g ≫
          (Scheme.Modules.pullbackComp (pullback.snd π_U π_U) π_U).hom.app i_A.conormal.obj ≫
            (Scheme.Modules.pullbackCongr pullback.condition.symm).hom.app i_A.conormal.obj ≫
              (Scheme.Modules.pullbackComp (pullback.fst π_U π_U) π_U).inv.app i_A.conormal.obj =
        ((Scheme.Modules.pullbackComp (pullback.snd π_U π_U) π_U).hom.app E_A.obj ≫
            (Scheme.Modules.pullbackCongr pullback.condition.symm).hom.app E_A.obj ≫
              (Scheme.Modules.pullbackComp (pullback.fst π_U π_U) π_U).inv.app E_A.obj) ≫
          (Scheme.Modules.pullback (pullback.fst π_U π_U)).map g) :
    ∃! q_A : E_A.obj ⟶ i_A.conormal.obj,
      (Scheme.Modules.pullback π_U).map q_A ≫ conormalCartesianMap sq = q' := by
  haveI : IsIso (conormalCartesianMap sq) := relativeAmbientDifferenceFlatConormalIso sq
  haveI : E_A.obj.IsLocallyFree := E_A.property.1
  haveI : E_A.obj.IsQuasicoherent := inferInstance
  haveI : i_A.conormal.obj.IsQuasicoherent := i_A.conormal.property
  let g : (Scheme.Modules.pullback π_U).obj E_A.obj ⟶
      (Scheme.Modules.pullback π_U).obj i_A.conormal.obj :=
    q' ≫ inv (conormalCartesianMap sq)
  haveI := Descent.qcohPseudofunctor.isEquivalence_toDescentData
    (f := fun _ : PUnit.{1} => π_U) hCover
  let F := Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)
  let Eq : ObjectProperty.FullSubcategory (SheafOfModules.isQuasicoherent U_A.ringCatSheaf) :=
    ⟨E_A.obj, inferInstance⟩
  let Cq : ObjectProperty.FullSubcategory (SheafOfModules.isQuasicoherent U_A.ringCatSheaf) :=
    ⟨i_A.conormal.obj, inferInstance⟩
  have hg : g = q' ≫ inv (conormalCartesianMap sq) := rfl
  have hD : (Scheme.Modules.pullback (pullback.snd π_U π_U)).map
        (q' ≫ inv (conormalCartesianMap sq)) ≫
        (Scheme.Modules.pullbackComp (pullback.snd π_U π_U) π_U).hom.app i_A.conormal.obj ≫
          (Scheme.Modules.pullbackCongr pullback.condition.symm).hom.app i_A.conormal.obj ≫
            (Scheme.Modules.pullbackComp (pullback.fst π_U π_U) π_U).inv.app i_A.conormal.obj =
      ((Scheme.Modules.pullbackComp (pullback.snd π_U π_U) π_U).hom.app E_A.obj ≫
          (Scheme.Modules.pullbackCongr pullback.condition.symm).hom.app E_A.obj ≫
            (Scheme.Modules.pullbackComp (pullback.fst π_U π_U) π_U).inv.app E_A.obj) ≫
        (Scheme.Modules.pullback (pullback.fst π_U π_U)).map
          (q' ≫ inv (conormalCartesianMap sq)) := hDesc
  have hswap : IsPullback (pullback.snd π_U π_U) (pullback.fst π_U π_U) π_U π_U :=
    IsPullback.mk' pullback.condition.symm
      (fun _ _ _ h₁ h₂ => pullback.hom_ext h₂ h₁)
      (fun _ a b h => ⟨pullback.lift b a h.symm, pullback.lift_snd b a h.symm,
        pullback.lift_fst b a h.symm⟩)
  have hφq := conormal_homMk_eq Eq Cq g
  obtain ⟨ψ, hψ⟩ := conormal_gDesc_exists Eq Cq g (fun _ _ => hswap)
    (fun i j => conormal_comm_of_modules Eq Cq g hD
      (fun _ =>
        ObjectProperty.homMk
          ((eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj π_U.op.toLoc Eq)).hom ≫
            g ≫ (eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj
              π_U.op.toLoc Cq)).inv))
      (fun _ => hφq) i j)
  let q_A_sub : Eq ⟶ Cq := F.preimage ψ
  let q_A : E_A.obj ⟶ i_A.conormal.obj := q_A_sub.hom
  have hPull : (Scheme.Modules.pullback π_U).map q_A = g :=
    conormal_pullback_preimage Eq Cq g ψ hψ
  have hgFac : g ≫ conormalCartesianMap sq = q' := by
    rw [hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hFac : (Scheme.Modules.pullback π_U).map q_A ≫ conormalCartesianMap sq = q' := by
    rw [hPull]; exact hgFac
  refine ⟨q_A, hFac, fun q₂ hFac₂ => ?_⟩
  have hPull₂ : (Scheme.Modules.pullback π_U).map q₂ = g := by
    have h := congrArg (fun φ => φ ≫ inv (conormalCartesianMap sq)) hFac₂
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
    exact h.trans hg.symm
  have hEqSub : (ObjectProperty.homMk q₂ : Eq ⟶ Cq) = q_A_sub := by
    apply F.map_injective
    ext _
    apply ObjectProperty.hom_ext
    exact hPull₂.trans hPull.symm
  show q₂ = q_A_sub.hom
  exact congrArg (fun f : Eq ⟶ Cq => f.hom) hEqSub

/-- A morphism `q_A` over `U_A` whose pullback to the chart factors through `q'` as in
`conormal_chart_descend_existsUnique` is an epimorphism and makes `d_A ⟶ E_A ⟶ conormal`
exact, by fpqc descent of epis and exactness. -/
theorem conormal_descend_of_pullback {U_A U' T_A T' : Scheme.{u}}
    {i_A : U_A ⟶ T_A} {i' : U' ⟶ T'} [IsClosedImmersion i_A] [IsClosedImmersion i']
    {π_U : U' ⟶ U_A} {π_T : T' ⟶ T_A} [Flat π_U] [Flat π_T]
    (hCover : Sieve.ofArrows (fun _ : PUnit.{1} => U') (fun _ => π_U) ∈ Scheme.fpqcTopology U_A)
    (sq : IsPullback i' π_U π_T i_A)
    (E₁_A E_A : FiniteLocallyFreeSheaf U_A) (d_A : E₁_A ⟶ E_A)
    (q' : (Scheme.Modules.pullback π_U).obj E_A.obj ⟶ i'.conormal.obj)
    (hq' : (Scheme.Modules.pullback π_U).map d_A.hom ≫ q' = 0)
    (hEx' : (ShortComplex.mk ((Scheme.Modules.pullback π_U).map d_A.hom) q' hq').Exact)
    (q_A : E_A.obj ⟶ i_A.conormal.obj)
    (hFac : (Scheme.Modules.pullback π_U).map q_A ≫ conormalCartesianMap sq = q')
    (hEpi' : Epi q') :
    Epi q_A ∧ ∃ hq_A : d_A.hom ≫ q_A = 0, (ShortComplex.mk d_A.hom q_A hq_A).Exact := by
  haveI : IsIso (conormalCartesianMap sq) := relativeAmbientDifferenceFlatConormalIso sq
  haveI : E₁_A.obj.IsQuasicoherent := inferInstance
  haveI : E_A.obj.IsQuasicoherent := inferInstance
  haveI : i_A.conormal.obj.IsQuasicoherent := i_A.conormal.property
  haveI : Epi q' := hEpi'
  have hPullg : (Scheme.Modules.pullback π_U).map q_A =
      q' ≫ inv (conormalCartesianMap sq) := by
    rw [← hFac, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  haveI : IsIso (inv (conormalCartesianMap sq)) :=
    ⟨⟨conormalCartesianMap sq, IsIso.inv_hom_id _, IsIso.hom_inv_id _⟩⟩
  have hEpiG : Epi ((Scheme.Modules.pullback π_U).map q_A) := by
    rw [hPullg]
    exact epi_comp _ _
  have hEpiA : Epi q_A := epi_of_pullback_fpqc π_U hCover q_A hEpiG
  have hZero : d_A.hom ≫ q_A = 0 := by
    -- `pullback π_U` is faithful on quasi-coherent modules (via descent), and
    -- `(pullback π_U).map (d_A.hom ≫ q_A) = (pullback π_U).map d_A.hom ≫ q' ≫ inv _ = 0`.
    have hPbZero : (Scheme.Modules.pullback π_U).map (d_A.hom ≫ q_A) = 0 := by
      simp only [Functor.map_comp, hPullg, ← Category.assoc, hq', Limits.zero_comp]
    let F := Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => π_U)
    haveI := Descent.qcohPseudofunctor.isEquivalence_toDescentData
      (f := fun _ : PUnit.{1} => π_U) hCover
    let E₁q : ObjectProperty.FullSubcategory (SheafOfModules.isQuasicoherent U_A.ringCatSheaf) :=
      ⟨E₁_A.obj, inferInstance⟩
    let Cq : ObjectProperty.FullSubcategory (SheafOfModules.isQuasicoherent U_A.ringCatSheaf) :=
      ⟨i_A.conormal.obj, inferInstance⟩
    have hEqSub : (ObjectProperty.homMk (d_A.hom ≫ q_A) : E₁q ⟶ Cq) = 0 := by
      apply F.map_injective
      ext _
      apply ObjectProperty.hom_ext
      dsimp only [F]
      simp only [Pseudofunctor.toDescentData_map_hom,
        Descent.qcohPseudofunctor_map_toFunctor_map_hom, ObjectProperty.homMk_hom,
        ObjectProperty.zero_hom, Functor.map_zero]
      exact hPbZero
    exact congrArg (fun f : E₁q ⟶ Cq => f.hom) hEqSub
  have hExA : (ShortComplex.mk d_A.hom q_A hZero).Exact := by
    apply shortComplex_exact_of_pullback_fpqc π_U hCover
    let eSC : (ShortComplex.mk d_A.hom q_A hZero).map (Scheme.Modules.pullback π_U) ≅
        ShortComplex.mk ((Scheme.Modules.pullback π_U).map d_A.hom) q' hq' :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso (conormalCartesianMap sq))
        (by simp) (by simp only [Category.id_comp, asIso_hom]; exact hFac.symm)
    exact (ShortComplex.exact_iff_of_iso eSC).mpr hEx'
  exact ⟨hEpiA, hZero, hExA⟩

/-- Unique fpqc descent of a chart-level conormal surjection `q'` and its exactness with `d_A`. -/
theorem conormal_chart_descend_existsUnique
    {U_A U' T_A T' : Scheme.{u}}
    {i_A : U_A ⟶ T_A} {i' : U' ⟶ T'}
    [IsClosedImmersion i_A] [IsClosedImmersion i']
    {π_U : U' ⟶ U_A} {π_T : T' ⟶ T_A} [Flat π_U] [Flat π_T]
    (hCover : Sieve.ofArrows (fun _ : PUnit.{1} => U') (fun _ => π_U) ∈ Scheme.fpqcTopology U_A)
    (sq : IsPullback i' π_U π_T i_A)
    (E₁_A E_A : FiniteLocallyFreeSheaf U_A)
    (d_A : E₁_A ⟶ E_A)
    (q' : (Scheme.Modules.pullback π_U).obj E_A.obj ⟶ i'.conormal.obj)
    (hDesc :
      letI : IsIso (conormalCartesianMap sq) := relativeAmbientDifferenceFlatConormalIso sq
      let g : (Scheme.Modules.pullback π_U).obj E_A.obj ⟶
          (Scheme.Modules.pullback π_U).obj i_A.conormal.obj :=
        q' ≫ inv (conormalCartesianMap sq)
      (Scheme.Modules.pullback (pullback.snd π_U π_U)).map g ≫
          (Scheme.Modules.pullbackComp (pullback.snd π_U π_U) π_U).hom.app i_A.conormal.obj ≫
            (Scheme.Modules.pullbackCongr pullback.condition.symm).hom.app i_A.conormal.obj ≫
              (Scheme.Modules.pullbackComp (pullback.fst π_U π_U) π_U).inv.app i_A.conormal.obj =
        ((Scheme.Modules.pullbackComp (pullback.snd π_U π_U) π_U).hom.app E_A.obj ≫
            (Scheme.Modules.pullbackCongr pullback.condition.symm).hom.app E_A.obj ≫
              (Scheme.Modules.pullbackComp (pullback.fst π_U π_U) π_U).inv.app E_A.obj) ≫
          (Scheme.Modules.pullback (pullback.fst π_U π_U)).map g)
    (hEpi' : Epi q')
    (hq' : (Scheme.Modules.pullback π_U).map d_A.hom ≫ q' = 0)
    (hEx' : (ShortComplex.mk ((Scheme.Modules.pullback π_U).map d_A.hom) q' hq').Exact) :
    ∃! q_A : E_A.obj ⟶ i_A.conormal.obj,
      (Scheme.Modules.pullback π_U).map q_A ≫ conormalCartesianMap sq = q' ∧
      Epi q_A ∧
      ∃ hq_A : d_A.hom ≫ q_A = 0, (ShortComplex.mk d_A.hom q_A hq_A).Exact := by
  obtain ⟨q_A, hFac, huniq⟩ :=
    conormal_descend_factor_existsUnique hCover sq E_A q' hDesc
  obtain ⟨hEpiA, hZero, hExA⟩ := conormal_descend_of_pullback hCover sq E₁_A E_A d_A q' hq'
    hEx' q_A hFac hEpi'
  exact ⟨q_A, ⟨hFac, hEpiA, hZero, hExA⟩, fun q₂ ⟨hFac₂, _, _⟩ => huniq q₂ hFac₂⟩

end HodgeAtoms
