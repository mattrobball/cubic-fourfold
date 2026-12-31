module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import Mathlib.Topology.Connected.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.Concepts.vector_bundle_points_fibres_preconnected.vector_bundle_points_fibre_zero_lift
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.eqToBicatEquivU
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import Mathlib.Topology.Irreducible

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Each point in a vector-bundle fibre lies with the zero point in a connected scheme-point image. -/
@[blueprint "vector_bundle_points_fibre_line_join"]
theorem vectorBundle_pointsMap_fibre_line_join
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) {r : ℕ}
    (M : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r M)
    (x : dmFiniteTypeProperStacks.points X)
    (y : dmFiniteTypeProperStacks.points V.total)
    (hy : (Classical.choose (points_map_continuous V.proj)) y = x) :
    ∃ (T : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack T) V.total)
      (a b : T),
      PreconnectedSpace T ∧
      Continuous (StackPoints.ofScheme p) ∧
      StackPoints.ofScheme p a = y ∧
      StackPoints.ofScheme p b =
        (Classical.choose (points_map_continuous V.zero)) x ∧
      ∀ t : T,
        (Classical.choose (points_map_continuous V.proj))
          (StackPoints.ofScheme p t) =
        (Classical.choose (points_map_continuous V.proj))
          ((Classical.choose (points_map_continuous V.zero)) x) := by
  classical
  have spec_proj : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.total)
      (s : T),
      (Classical.choose (points_map_continuous V.proj))
          (dmFiniteTypeProperStacks.pointOfScheme V.total T t s) =
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp t V.proj) s :=
    (Classical.choose_spec (points_map_continuous V.proj)).2
  have spec_zero : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      (Classical.choose (points_map_continuous V.zero))
          (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V.total T
          (Pseudofunctor.StrongTrans.vcomp t V.zero) s :=
    (Classical.choose_spec (points_map_continuous V.zero)).2
  obtain ⟨A⟩ := V.total_is_dm.isAlgebraicStack.nonempty_smoothAtlas
  obtain ⟨u, hu⟩ := smoothAtlas_pointOfScheme_surjective V.total A y
  let S : Scheme.{u} := Spec (A.U.residueField u)
  let s0 : S := default
  let m : StackInGroupoids.Hom (schemeStack S) V.total :=
    (CategoryTheory.Pseudofunctor.ofPresheafMap
      (yoneda.map (A.U.fromSpecResidueField u))).vcomp A.map
  let q : StackInGroupoids.Hom (schemeStack S) X := m.vcomp V.proj
  have hm_pt : StackPoints.ofScheme m s0 = y := by
    have h1 : StackPoints.ofScheme m s0 = StackPoints.ofScheme A.map u := by
      dsimp only [m, s0]
      rw [StackPoints.ofScheme_precomp, Scheme.fromSpecResidueField_apply]
    rw [h1, ← dmFiniteTypeProperStacks_pointOfScheme]
    exact hu
  have hq_pt : dmFiniteTypeProperStacks.pointOfScheme X S q s0 = x := by
    have h := spec_proj S m s0
    have h2 : dmFiniteTypeProperStacks.pointOfScheme V.total S m s0 = y := by
      rw [dmFiniteTypeProperStacks_pointOfScheme]
      exact hm_pt
    rw [h2] at h
    exact h.symm.trans hy
  have hq_pt' : StackPoints.ofScheme q s0 = x := by
    rw [← dmFiniteTypeProperStacks_pointOfScheme]
    exact hq_pt
  have hz_pt : StackPoints.ofScheme (q.vcomp V.zero) s0 =
      (Classical.choose (points_map_continuous V.zero)) x := by
    have h := spec_zero S q s0
    rw [hq_pt] at h
    rw [dmFiniteTypeProperStacks_pointOfScheme] at h
    exact h.symm
  obtain ⟨R, hSpace, hBase⟩ := bundle_spaceRep V.toBundleTotalGeography S q
  let xS : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
    ⟨S, (q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩⟩
  let YObj := (MorphismProperty.Over.forget _ _ S).obj
    ((totalSpaceScheme S).obj (M.pullback xS))
  have hSpaceEq : (schemeStack YObj.left).toSchPseudofunctor =
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space := by
    rw [hSpace]
    rfl
  let eSpace : Bicategory.Equivalence (schemeStack YObj.left).toSchPseudofunctor
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
    eqToBicatEquivU hSpaceEq
  let p : StackInGroupoids.Hom (schemeStack YObj.left) V.total :=
    eSpace.hom.vcomp (R.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj q))
  have hschemeNat : ∀ {Z₀ : StackInGroupoids.{u}} {S₁ S₂ : Scheme.{u}}
      (φ : StackInGroupoids.Hom (schemeStack S₂) Z₀) (v : S₁ ⟶ S₂),
      (Z₀.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        ((φ.app ⟨op S₂⟩).toFunctor.obj ⟨⟨𝟙 S₂⟩⟩) ≅
      (φ.app ⟨op S₁⟩).toFunctor.obj ⟨⟨v⟩⟩ := fun {Z₀ S₁ S₂} φ v =>
    (Cat.Hom.toNatIso (φ.naturality v.op.toLoc)).symm.app ⟨⟨𝟙 S₂⟩⟩ ≪≫
      (φ.app ⟨op S₁⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun mm : S₁ ⟶ S₂ => (⟨⟨mm⟩⟩ : ULift.{u + 1} (Discrete (S₁ ⟶ S₂))))
          (Category.comp_id v)))
  have hpts_clause : ∀ t : YObj.left,
      StackPoints.ofScheme (p.vcomp V.proj) t =
        StackPoints.ofScheme q (YObj.hom t) := by
    intro t
    let L := Spec (YObj.left.residueField t)
    let fy : L ⟶ YObj.left := YObj.left.fromSpecResidueField t
    let u0 : R.space.obj (op L) := (eqToHom hSpace.symm).app (op L) fy
    let z := (R.equiv (op L)).obj ⟨⟨u0⟩⟩
    have heS : (eSpace.hom.app ⟨op L⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ YObj.left)) from ⟨⟨fy⟩⟩) = ⟨⟨u0⟩⟩ :=
      eqToBicatEquivU_apply hSpace.symm L fy
    have hz_snd : z.snd.down.as = fy ≫ YObj.hom := by
      have h := congrArg (fun τ => τ.app (op L) fy) hBase
      exact h
    have hfst_obj : ((p.vcomp V.proj).app ⟨op L⟩).toFunctor.obj ⟨⟨fy⟩⟩ =
        (V.proj.app ⟨op L⟩).toFunctor.obj z.fst := by
      change (V.proj.app ⟨op L⟩).toFunctor.obj
        ((R.equiv (op L)).obj ((eSpace.hom.app ⟨op L⟩).toFunctor.obj ⟨⟨fy⟩⟩)).fst = _
      rw [heS]
    let hy_res : L ⟶ Spec (S.residueField (YObj.hom t)) :=
      Spec.map (YObj.hom.residueFieldMap t)
    have hres_comm : hy_res ≫ S.fromSpecResidueField (YObj.hom t) = fy ≫ YObj.hom := by
      simp [hy_res, fy]
    refine Quot.sound ⟨L, ⟨YObj.left.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 L, hy_res, ⟨?_⟩⟩
    let h1 := (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op L⟩)).app
      ((X.toSchPseudofunctor.map fy.op.toLoc).toFunctor.obj
        (((p.vcomp V.proj).app ⟨op YObj.left⟩).toFunctor.obj ⟨⟨𝟙 YObj.left⟩⟩))
    let h2 := hschemeNat (p.vcomp V.proj) fy
    let hmid : ((p.vcomp V.proj).app ⟨op L⟩).toFunctor.obj ⟨⟨fy⟩⟩ ≅
        (q.app ⟨op L⟩).toFunctor.obj ⟨⟨hy_res ≫ S.fromSpecResidueField (YObj.hom t)⟩⟩ :=
      eqToIso hfst_obj ≪≫ z.iso ≪≫
        (q.app ⟨op L⟩).toFunctor.mapIso
          (eqToIso (by apply ULift.ext; apply Discrete.ext; exact hz_snd.trans hres_comm.symm))
    let h5 := (hschemeNat q (hy_res ≫ S.fromSpecResidueField (YObj.hom t))).symm
    let h6 := (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp
      (S.fromSpecResidueField (YObj.hom t)).op.toLoc hy_res.op.toLoc)).app
      ((q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)
    exact h1 ≪≫ h2 ≪≫ hmid ≪≫ h5 ≪≫ h6
  have hlift : ∀ (L : Scheme.{u}) (_hL : IsSpecOfField L)
      (z : V.total.toSchPseudofunctor.obj ⟨op L⟩)
      (i : L ⟶ S)
      (e : (V.proj.app ⟨op L⟩).toFunctor.obj z ≅
        (q.app ⟨op L⟩).toFunctor.obj ⟨⟨i⟩⟩),
      ∃ s : L ⟶ YObj.left, s ≫ YObj.hom = i ∧
        Nonempty ((p.app ⟨op L⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ z) := by
    intro L _hL z i e
    have _hRe : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
    let eR := (R.equiv (op L)).asEquivalence
    let c : CategoricalPullback (V.proj.app ⟨op L⟩).toFunctor
        (q.app ⟨op L⟩).toFunctor :=
      ⟨z, ⟨⟨i⟩⟩, e⟩
    let u0 : R.space.obj (op L) := (eR.inverse.obj c).down.as
    let s : L ⟶ YObj.left := (eqToHom hSpace).app (op L) u0
    have hu_eq : (eqToHom hSpace.symm).app (op L) s = u0 := by
      change (eqToHom hSpace ≫ eqToHom hSpace.symm).app (op L) u0 = u0
      rw [eqToHom_trans, eqToHom_refl]; rfl
    have heS : (eSpace.hom.app ⟨op L⟩).toFunctor.obj ⟨⟨s⟩⟩ = ⟨⟨u0⟩⟩ :=
      (eqToBicatEquivU_apply hSpace.symm L s).trans
        (congrArg (fun v : R.space.obj (op L) =>
          (⟨⟨v⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj (op L))))) hu_eq)
    let rc := eR.counitIso.app c
    have hs_hom : s ≫ YObj.hom = i := by
      have h1 : (yoneda.map YObj.hom).app (op L) s = R.toBase.app (op L) u0 :=
        (congrArg (fun τ => τ.app (op L) s) hBase).symm.trans (congrArg (R.toBase.app (op L)) hu_eq)
      have h2 : R.toBase.app (op L) u0 = i := hom_eq (yoneda.obj S) rc.hom.snd
      exact h1.trans h2
    refine ⟨s, hs_hom, ⟨?_⟩⟩
    have hobj : (p.app ⟨op L⟩).toFunctor.obj ⟨⟨s⟩⟩ = ((R.equiv (op L)).obj ⟨⟨u0⟩⟩).fst := by
      change ((R.equiv (op L)).obj ((eSpace.hom.app ⟨op L⟩).toFunctor.obj ⟨⟨s⟩⟩)).fst = _
      rw [heS]
    exact eqToIso hobj ≪≫ Iso.mk rc.hom.fst rc.inv.fst
      (congrArg CategoricalPullback.Hom.fst rc.hom_inv_id)
      (congrArg CategoricalPullback.Hom.fst rc.inv_hom_id)
  have hpt_of_iso : ∀ (n : StackInGroupoids.Hom (schemeStack S) V.total)
      (sn : S ⟶ YObj.left),
      Nonempty ((p.app ⟨op S⟩).toFunctor.obj ⟨⟨sn⟩⟩ ≅
        (n.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) →
      StackPoints.ofScheme p (sn s0) = StackPoints.ofScheme n s0 := by
    intro n sn ⟨e⟩
    have hobj : (((CategoryTheory.Pseudofunctor.ofPresheafMap
            (yoneda.map sn)).vcomp p).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ =
        (p.app ⟨op S⟩).toFunctor.obj ⟨⟨sn⟩⟩ :=
      congrArg ((p.app ⟨op S⟩).toFunctor.obj)
        (ULift.ext (Discrete.ext (Category.comp_id sn)))
    calc StackPoints.ofScheme p (sn s0)
        = StackPoints.ofScheme
            ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map sn)).vcomp p) s0 :=
          (StackPoints.ofScheme_precomp p sn s0).symm
      _ = StackPoints.ofObj
            ((((CategoryTheory.Pseudofunctor.ofPresheafMap
              (yoneda.map sn)).vcomp p).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) s0 :=
          StackPoints.ofScheme_eq_ofObj _ _
      _ = StackPoints.ofObj ((n.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) s0 :=
          coarseGenericPoint_eq_of_iso _ _ ((eqToIso hobj) ≪≫ e) _
      _ = StackPoints.ofScheme n s0 := (StackPoints.ofScheme_eq_ofObj n s0).symm
  have hSfield : IsSpecOfField S :=
    ⟨A.U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
  obtain ⟨sa, _hsa, ⟨esa⟩⟩ := hlift S hSfield
    ((m.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) (𝟙 S) (Iso.refl _)
  have hzero_e : (V.proj.app ⟨op S⟩).toFunctor.obj
        (((q.vcomp V.zero).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) ≅
      (q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ := by
    have e_assoc : (((q.vcomp V.zero).vcomp V.proj).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ =
        ((q.vcomp (V.zero.vcomp V.proj)).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ := rfl
    have e_zero : ((q.vcomp (V.zero.vcomp V.proj)).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ =
        ((q.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)).app
          ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ :=
      congrArg (fun φ => (φ.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)
        (congrArg (Pseudofunctor.StrongTrans.vcomp q) V.proj_zero)
    have e_id : ((q.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)).app
          ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ =
        (q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ := rfl
    exact eqToIso (e_assoc.trans (e_zero.trans e_id))
  obtain ⟨sz, _hsz, ⟨esz⟩⟩ := hlift S hSfield
    (((q.vcomp V.zero).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) (𝟙 S) hzero_e
  have ha_pt : StackPoints.ofScheme p (sa s0) = y :=
    (hpt_of_iso m sa ⟨esa⟩).trans hm_pt
  have hb_pt : StackPoints.ofScheme p (sz s0) =
      (Classical.choose (points_map_continuous V.zero)) x :=
    (hpt_of_iso (q.vcomp V.zero) sz ⟨esz⟩).trans hz_pt
  refine ⟨YObj.left, p, sa s0, sz s0, ?_, ?_, ha_pt, hb_pt, ?_⟩
  · have hIrr : IrreducibleSpace YObj.left :=
      totalSpaceScheme_irreducibleSpace_spec_field (Field.toIsField _) (M.pullback xS)
    exact @PreirreducibleSpace.preconnectedSpace _ _
      (@IrreducibleSpace.toPreirreducibleSpace _ _ hIrr)
  · rw [continuous_def]
    intro s hs
    have hs' : @IsOpen _ (StackPoints.instTopologicalSpace V.total) s := hs
    exact (StackPoints.isOpen_iff_ofScheme.mp hs') _ p
  · intro t
    have hproj_pt : (Classical.choose (points_map_continuous V.proj))
        (StackPoints.ofScheme p t) = x := by
      have h := spec_proj YObj.left p t
      simp only [dmFiniteTypeProperStacks_pointOfScheme] at h
      rw [hpts_clause t] at h
      have hsub : YObj.hom t = s0 := Subsingleton.elim _ _
      rw [hsub, hq_pt'] at h
      exact h
    rw [hproj_pt, vectorBundle_pointsMap_zero_section_lifts hX M V x]

end HodgeAtoms.Stack
