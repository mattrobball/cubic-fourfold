module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion_dual_transfer
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion_dual_transfer
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_laws
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import TauCeti.CategoryTheory.Linear.FullSubcategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_scheme

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)


/-- Specializing the conormal action to a point gives the square map,
with its source identified by the identity square. Extracted from the
pasting calculation of bigJFixed_conormal_epi_of_normal_iso. -/
theorem bigJFixed_specialized_square {Z W : Over S}
    [ModObj (T₀).X Z] [ModObj (T₀).X W] (i : Z ⟶ W) [IsClosedImmersion i.left]
    [IsModHom (T₀).X i] [IsLocallyNoetherian Z.left]
    (hz : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      ((((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) = 𝟙 Z.left))
    (t : 𝟙_ (Over S) ⟶ (T₀).X)
    (ca : i.left ≫ ((SemiCartesianMonoidalCategory.toUnit W ≫ t) • (𝟙 W)).left =
      𝟙 _ ≫ i.left)
    (cb : i.left ≫ 𝟙 W.left = 𝟙 _ ≫ i.left) :
    bigJFixedSpecializedConormalMap i hz t ≫
        (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
        conormalSquareMap cb =
      conormalSquareMap ca := by
  classical
  letI : Flat (T₀).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  have hEqT : bigJFixedSpecializedConormalMap i hz t ≫
        (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
        conormalSquareMap cb =
      conormalSquareMap ca := by
    obtain ⟨sq_q, sq_a, -, -⟩ := equivariantActionSquares (G := (T₀).X) i
    haveI : IsClosedImmersion ((T₀).X ◁ i).left :=
      MorphismProperty.of_isPullback sq_q.flip inferInstance
    let σZ : Z ⟶ (T₀).X ⊗ Z := (λ_ Z).inv ≫ (t ▷ Z)
    let σW : W ⟶ (T₀).X ⊗ W := (λ_ W).inv ≫ (t ▷ W)
    have hσnat : i ≫ σW = σZ ≫ ((T₀).X ◁ i) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [σZ, σW]
    have hσWlift : σW = CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit W ≫ t) (𝟙 W) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [σW]
    have hσWa : σW.left ≫ (ModObj.smul (M := (T₀).X) (X := W)).left =
        ((SemiCartesianMonoidalCategory.toUnit W ≫ t) • (𝟙 W)).left := by
      have h : σW ≫ ModObj.smul (M := (T₀).X) (X := W) =
          ((SemiCartesianMonoidalCategory.toUnit W ≫ t) • (𝟙 W)) :=
        congrArg (· ≫ ModObj.smul (M := (T₀).X) (X := W)) hσWlift
      exact congrArg Over.Hom.left h
    have hσWq : σW.left ≫ (snd (T₀).X W).left = 𝟙 W.left :=
      congrArg Over.Hom.left (by simp [σW] : σW ≫ snd (T₀).X W = 𝟙 W)
    have hσZq : σZ.left ≫ (snd (T₀).X Z).left = 𝟙 Z.left :=
      congrArg Over.Hom.left (by simp [σZ] : σZ ≫ snd (T₀).X Z = 𝟙 Z)
    have hcu : i.left ≫ σW.left = σZ.left ≫ ((T₀).X ◁ i).left :=
      congrArg Over.Hom.left hσnat
    have hc''a : i.left ≫ (σW.left ≫ (ModObj.smul (M := (T₀).X) (X := W)).left) =
        (σZ.left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) ≫ i.left := by
      rw [← Category.assoc, hcu, Category.assoc, sq_a.w, Category.assoc]
    have hc''q : i.left ≫ (σW.left ≫ (snd (T₀).X W).left) =
        (σZ.left ≫ (snd (T₀).X Z).left) ≫ i.left := by
      rw [← Category.assoc, hcu, Category.assoc, sq_q.w, Category.assoc]
    have Pa := conormalSquareMap_pasting sq_a.w hcu hc''a
    have Pq := conormalSquareMap_pasting sq_q.w hcu hc''q
    have hca' : conormalSquareMap ca =
        (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
          conormalSquareMap hc''a :=
      conormalSquareMap_congr ca hc''a hσWa.symm (hz t).symm
    have hcb' : conormalSquareMap cb =
        (Scheme.Modules.pullbackCongr hσZq.symm).hom.app i.left.conormal.obj ≫
          conormalSquareMap hc''q :=
      conormalSquareMap_congr cb hc''q hσWq.symm hσZq.symm
    have hcb'' : conormalSquareMap hc''q =
        (Scheme.Modules.pullbackCongr hσZq).hom.app i.left.conormal.obj ≫
          conormalSquareMap cb := by
      rw [hcb', ← Category.assoc]
      have hcancel : (Scheme.Modules.pullbackCongr hσZq).hom.app i.left.conormal.obj ≫
          (Scheme.Modules.pullbackCongr hσZq.symm).hom.app i.left.conormal.obj =
        𝟙 ((Scheme.Modules.pullback (σZ.left ≫ (snd (T₀).X Z).left)).obj
          i.left.conormal.obj) := by
        show (Scheme.Modules.pullbackCongr hσZq).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackCongr hσZq).inv.app i.left.conormal.obj =
          𝟙 ((Scheme.Modules.pullback (σZ.left ≫ (snd (T₀).X Z).left)).obj
            i.left.conormal.obj)
        rw [← NatTrans.comp_app, Iso.hom_inv_id]
        rfl
      rw [hcancel, Category.id_comp]
    have hmap : (Scheme.Modules.pullback σZ.left).map
          (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
        (Scheme.Modules.pullback σZ.left).map (conormalSquareMap sq_q.w) =
      (Scheme.Modules.pullback σZ.left).map (conormalSquareMap sq_a.w) := by
      rw [← Functor.map_comp, ← conormalCartesianMap_eq_conormalSquareMap sq_q,
        ← conormalCartesianMap_eq_conormalSquareMap sq_a,
        equivariantConormalPullbackIso_hom_comp i sq_a sq_q]
    have hCAdef : bigJFixedSpecializedConormalMap i hz t =
        (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
          (Scheme.Modules.pullbackComp σZ.left
            (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
          (Scheme.Modules.pullback σZ.left).map
            (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
          (Scheme.Modules.pullbackComp σZ.left (snd (T₀).X Z).left).hom.app
            i.left.conormal.obj ≫
          (Scheme.Modules.pullbackCongr hσZq).hom.app i.left.conormal.obj ≫
          (Scheme.Modules.pullbackId Z.left).hom.app i.left.conormal.obj := rfl
    have hid : (Scheme.Modules.pullbackId Z.left).hom.app i.left.conormal.obj ≫
        (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj =
      𝟙 ((Scheme.Modules.pullback (𝟙 Z.left)).obj i.left.conormal.obj) := by
      rw [← NatTrans.comp_app, Iso.hom_inv_id]
      rfl
    have hinvA : (Scheme.Modules.pullbackComp σZ.left
          (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
        (Scheme.Modules.pullbackComp σZ.left
          (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app i.left.conormal.obj =
      𝟙 ((Scheme.Modules.pullback
        (σZ.left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left)).obj i.left.conormal.obj) := by
      rw [← NatTrans.comp_app, Iso.inv_hom_id]
      rfl
    calc bigJFixedSpecializedConormalMap i hz t ≫
          (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
          conormalSquareMap cb
        = (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
            (Scheme.Modules.pullback σZ.left).map
              (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
            (Scheme.Modules.pullbackComp σZ.left (snd (T₀).X Z).left).hom.app
              i.left.conormal.obj ≫
            (Scheme.Modules.pullbackCongr hσZq).hom.app i.left.conormal.obj ≫
            conormalSquareMap cb := by
          rw [hCAdef]
          simp only [Category.assoc]
          rw [← Category.assoc ((Scheme.Modules.pullbackId Z.left).hom.app i.left.conormal.obj)
            ((Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj)
            (conormalSquareMap cb), hid, Category.id_comp]
      _ = (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
            (Scheme.Modules.pullback σZ.left).map
              (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
            (Scheme.Modules.pullbackComp σZ.left (snd (T₀).X Z).left).hom.app
              i.left.conormal.obj ≫
            conormalSquareMap hc''q := by
          rw [hcb'']
      _ = (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
            (Scheme.Modules.pullback σZ.left).map
              (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
            (Scheme.Modules.pullback σZ.left).map (conormalSquareMap sq_q.w) ≫
            conormalSquareMap hcu := by
          rw [← Pq]
      _ = (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
            (Scheme.Modules.pullback σZ.left).map (conormalSquareMap sq_a.w) ≫
            conormalSquareMap hcu := by
          rw [← Category.assoc
            ((Scheme.Modules.pullback σZ.left).map
              (equivariantConormalPullbackIso (G := (T₀).X) i).hom)
            ((Scheme.Modules.pullback σZ.left).map (conormalSquareMap sq_q.w))
            (conormalSquareMap hcu), hmap]
      _ = (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app i.left.conormal.obj ≫
            conormalSquareMap hc''a := by
          rw [Pa]
      _ = conormalSquareMap ca := by
          rw [← Category.assoc
            ((Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj)
            ((Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app i.left.conormal.obj)
            (conormalSquareMap hc''a), hinvA, Category.id_comp, ← hca']
  exact hEqT

/-- Specialization of the normal linearization is dual to inverse conormal
specialization, including the two comparisons with the underlying modules.
The calculations follow bigJFixed_conormal_epi_of_normal_iso. -/
theorem bigJFixed_specialized_duality {Z W : Over S}
    [ModObj (T₀).X Z] [ModObj (T₀).X W] (i : Z ⟶ W) [IsClosedImmersion i.left]
    [IsModHom (T₀).X i] [IsLocallyNoetherian Z.left]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left i.left.conormal.obj)
    (hz : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      ((((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) = 𝟙 Z.left)) :
    (∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      bigJFixedSpecializedNormalMapFLF i hC hz s =
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (inv (bigJFixedSpecializedConormalMapFLF i hC hz s)).op) ∧
    (∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (Scheme.Modules.isFiniteLocallyFree Z.left).ι.map (bigJFixedSpecializedConormalMapFLF i hC hz s) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩) ≫ bigJFixedSpecializedConormalMap i hz s) ∧
    (∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (Scheme.Modules.isFiniteLocallyFree Z.left).ι.map (bigJFixedSpecializedNormalMapFLF i hC hz s) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Z.left) (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) ≫ bigJFixedSpecializedNormalMap i hC hz s) := by
  classical
  letI : Flat (T₀).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  have hdual : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      bigJFixedSpecializedNormalMapFLF i hC hz s =
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (inv (bigJFixedSpecializedConormalMapFLF i hC hz s)).op := by
    intro s
    have hσq : ((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left = 𝟙 Z.left :=
      congrArg Over.Hom.left (show ((λ_ Z).inv ≫ (s ▷ Z)) ≫ snd (T₀).X Z = 𝟙 Z by simp)
    have hσa' : ((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left = 𝟙 Z.left := hz s
    -- Step 1: the action-side transports and the pulled-back dual of `(ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv`.
    have step1 : (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
        (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map
          (FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩).hom ≫
        (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map
          (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op) =
      (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm ⟨i.left.conormal.obj, hC⟩).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv).op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left
          ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv := by
      have hcomp := FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩
      have hcongr := HodgeAtoms.Stack.finiteLocallyFree_pullbackDualIso_congr hσa'.symm ⟨i.left.conormal.obj, hC⟩
      have hnat := FiniteLocallyFreeSheaf.pullbackDualIso_naturality ((λ_ Z).inv ≫ (s ▷ Z)).left (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv
      have h1 : (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫ (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩).hom =
          (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) ⟨i.left.conormal.obj, hC⟩).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv := by
        rw [← cancel_mono (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact hcomp.symm
      have h2 : (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
          (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op) =
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv).op ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv := by
        rw [← cancel_epi (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).hom,
          ← cancel_mono (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).hom]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
          Iso.inv_hom_id, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
        exact hnat
      calc (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
            (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
            (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩).hom ≫
            (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op)
          = (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
              ((FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) ⟨i.left.conormal.obj, hC⟩).hom ≫
                FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
                (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv) ≫
              (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op) := by
            rw [← Category.assoc ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩))
              ((FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩).hom)
              ((FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op)), h1]
        _ = (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫ (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) ⟨i.left.conormal.obj, hC⟩).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
              (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op) := by
            simp only [Category.assoc]
        _ = (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm ⟨i.left.conormal.obj, hC⟩).inv).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
              (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op) := by
            rw [← Category.assoc ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom)
              ((FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) ⟨i.left.conormal.obj, hC⟩).hom)
              (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
                (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
                (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op)), hcongr]
            simp only [Category.assoc]
        _ = (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm ⟨i.left.conormal.obj, hC⟩).inv).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv).op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv := by
            rw [h2]
    -- Step 2: the projection-side transports.
    have step2 : (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left
          ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
        (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map
          (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).inv ≫
        (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
        (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
        (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) =
      FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app ⟨i.left.conormal.obj, hC⟩).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq ⟨i.left.conormal.obj, hC⟩).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackId Z.left).inv.app ⟨i.left.conormal.obj, hC⟩).op := by
      have hcomp := FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩
      have hcongr := HodgeAtoms.Stack.finiteLocallyFree_pullbackDualIso_congr hσq ⟨i.left.conormal.obj, hC⟩
      have hid := FiniteLocallyFreeSheaf.pullbackDualIso_hom_id ⟨i.left.conormal.obj, hC⟩
      have hIso : FiniteLocallyFreeSheaf.pullbackDualIso
            (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩ ≪≫
          FiniteLocallyFreeSheaf.dualFunctor.mapIso
            ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left
              (snd (T₀).X Z).left).app ⟨i.left.conormal.obj, hC⟩).op =
        (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left
            (snd (T₀).X Z).left).symm.app
            (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≪≫
          (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩) ≪≫
          FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left
            ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩) := by
        apply Iso.ext
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Iso.app_hom,
          Iso.symm_hom]
        exact hcomp
      have h1 : (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left
            ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
          (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map
            (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).hom.app
            (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) =
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app
            ⟨i.left.conormal.obj, hC⟩).op ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso
            (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).inv := by
        exact congrArg Iso.inv hIso.symm
      have h2step : (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).inv ≫
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
          (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) =
        FiniteLocallyFreeSheaf.dualFunctor.map ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq ⟨i.left.conormal.obj, hC⟩).inv).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackId Z.left).inv.app ⟨i.left.conormal.obj, hC⟩).op := by
        rw [← cancel_epi (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).hom,
          ← Category.assoc (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).hom
            (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).inv
            ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
              (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)),
          Iso.hom_inv_id, Category.id_comp]
        rw [← Category.assoc (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).hom
          (FiniteLocallyFreeSheaf.dualFunctor.map ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq ⟨i.left.conormal.obj, hC⟩).inv).op)
          (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackId Z.left).inv.app ⟨i.left.conormal.obj, hC⟩).op),
          ← hcongr, Category.assoc, hid]
      calc (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
            (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
            (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
            (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)
          = ((FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
              (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).inv ≫
              (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) ≫
            ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
              (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) := by
            simp only [Category.assoc]
        _ = (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app ⟨i.left.conormal.obj, hC⟩).op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).inv) ≫
            ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
              (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) := by
            rw [h1]
        _ = FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app ⟨i.left.conormal.obj, hC⟩).op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).inv ≫
              (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
              (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) := by
            simp only [Category.assoc]
        _ = FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app ⟨i.left.conormal.obj, hC⟩).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq ⟨i.left.conormal.obj, hC⟩).inv).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackId Z.left).inv.app ⟨i.left.conormal.obj, hC⟩).op := by
            rw [h2step]
    have hNAdef : bigJFixedSpecializedNormalMapFLF i hC hz s =
        (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
          (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
          (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map
            (equivariantNormalPullbackIso (G := (T₀).X) i hC).hom ≫
          (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
          (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) := rfl
    have hNormalIso : (equivariantNormalPullbackIso (G := (T₀).X) i hC).hom =
        (FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).inv := by
      have h := equivariantNormalPullbackIso_eq (G := (T₀).X) i hC
      rw [h]
      rfl
    have hinvCA : inv (bigJFixedSpecializedConormalMapFLF i hC hz s) =
        (FiniteLocallyFreeSheaf.pullbackId Z.left).inv.app ⟨i.left.conormal.obj, hC⟩ ≫
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq ⟨i.left.conormal.obj, hC⟩).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app ⟨i.left.conormal.obj, hC⟩ ≫
          (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩ ≫
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm ⟨i.left.conormal.obj, hC⟩).inv := by
      unfold bigJFixedSpecializedConormalMapFLF
      simp only [IsIso.inv_comp, ← Functor.map_inv, IsIso.Iso.inv_hom, NatIso.inv_inv_app, NatIso.inv_hom_app, Category.assoc]
    rw [hNAdef, hNormalIso]
    simp only [Functor.map_comp]
    rw [hinvCA]
    simp only [op_comp, Functor.map_comp]
    simp only [← Category.assoc] at step1 ⊢
    rw [step1]
    simp only [Category.assoc] at step2 ⊢
    rw [step2]
  -- The finite locally free specialized conormal difference is an isomorphism.
  have hL1 : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (Scheme.Modules.isFiniteLocallyFree Z.left).ι.map (bigJFixedSpecializedConormalMapFLF i hC hz s) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩) ≫ bigJFixedSpecializedConormalMap i hz s := by
    intro s
    simp [bigJFixedSpecializedConormalMapFLF, bigJFixedSpecializedConormalMap,
      HodgeAtoms.Stack.finiteLocallyFreePullbackCongr]
    simp only [← Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Iso.symm_hom,
      eqToIso.inv, Category.id_comp, Category.comp_id]
  letI : ModObj (T₀).X (Over.mk Z.hom) := inferInstanceAs (ModObj (T₀).X Z)
  letI : ModObj (T₀).X (Over.mk W.hom) := inferInstanceAs (ModObj (T₀).X W)
  have hL : (equivariantNormalLinearization (G := (T₀).X)
        (i : Over.mk Z.hom ⟶ Over.mk W.hom) hC).pullbackIso.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).symm ≫
        (equivariantNormalPullbackIso (G := (T₀).X) i hC).hom.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) := by
    have hLiso := equivariantNormalLinearization_pullbackIso (G := (T₀).X)
      (i : Over.mk Z.hom ⟶ Over.mk W.hom) hC
    rw [hLiso]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, eqToIso.inv, ObjectProperty.ι_map]
  have hL2 : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (Scheme.Modules.isFiniteLocallyFree Z.left).ι.map (bigJFixedSpecializedNormalMapFLF i hC hz s) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Z.left) (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) ≫ bigJFixedSpecializedNormalMap i hC hz s := by
    intro s
    simp [bigJFixedSpecializedNormalMapFLF, bigJFixedSpecializedNormalMap, hL,
      HodgeAtoms.Stack.finiteLocallyFreePullbackCongr]
    simp only [← Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Iso.symm_hom,
      eqToIso.inv, Category.id_comp, Category.comp_id]
  exact ⟨hdual, hL1, hL2⟩

end HodgeAtoms
