module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.stack_valuative_criteria.proper_space_section_extension
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Separatedness of a stack over a base scheme implies the valuative uniqueness condition. -/
@[blueprint "def.stack_layer.users.dm_realization.stack_valuative_criteria.separated_to_valuative_uniqueness"]
theorem separated_to_valuative_uniqueness {B : Scheme.{u}}
    (𝒳 : StackOver B) :
    dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 →
      ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
        (sR : Spec (CommRingCat.of R) ⟶ B)
        (x y : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R))⟩),
        𝒳.str x = sR → 𝒳.str y = sR →
        ∀ ι : (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj x ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj y,
          ∃! φ : x ≅ y, (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.mapIso φ = ι := by
  intro hsep R _ _ _ K _ _ _ sR x y hx hy ι
  let T : Scheme.{u} := Spec (CommRingCat.of R)
  let jK : Spec (CommRingCat.of K) ⟶ T := Spec.map (CommRingCat.ofHom (algebraMap R K))
  -- The two `Spec R`-points as morphisms `h_T ⟶ 𝒳` by 2-Yoneda.
  let a : StackInGroupoids.Hom (schemeStack T) 𝒳.X :=
    (StackInGroupoids.yonedaEquiv T 𝒳.X).inverse.obj x
  let b : StackInGroupoids.Hom (schemeStack T) 𝒳.X :=
    (StackInGroupoids.yonedaEquiv T 𝒳.X).inverse.obj y
  have hid_x : (a.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 T)) =
      (𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x := by
    rw [StacksBridge.mapObj_eq]
    exact yonedaEquiv_inverse_obj T T 𝒳.X x (𝟙 T)
  have hid_y : (b.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 T)) =
      (𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj y := by
    rw [StacksBridge.mapObj_eq]
    exact yonedaEquiv_inverse_obj T T 𝒳.X y (𝟙 T)
  let ex : (a.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 T)) ≅ x :=
    eqToIso hid_x ≪≫ (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op T)))).app x
  let ey : (b.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 T)) ≅ y :=
    eqToIso hid_y ≪≫ (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op T)))).app y
  -- A representation of the diagonal at `(a, b)`, proper by separatedness.
  obtain ⟨hAlg, hproperAll⟩ := (dmFiniteTypeProperStacks_isSeparated_iff 𝒳).mp hsep
  obtain ⟨Rrep, -⟩ := (hAlg.diagonal T a).2.2 T b
  have hstr_a : 𝒳.str ((a.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 T))) = sR := by
    rw [hid_x, StacksBridge.str_pullback, hx, Category.id_comp]
  have hstr_b : 𝒳.str ((b.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 T))) = sR := by
    rw [hid_y, StacksBridge.str_pullback, hy, Category.id_comp]
  have hstr : 𝒳.str ((a.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
      𝒳.str ((b.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
    rw [show (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) =
        StacksBridge.mapObj (𝟙 T) from (StacksBridge.mapObj_eq (𝟙 T)).symm]
    exact hstr_a.trans hstr_b.symm
  have hproper : IsProperHom Rrep.isomToBase := hproperAll T a b hstr Rrep
  have hIsoAlg : Spaces.IsAlgebraicSpace Rrep.isomSpace :=
    relativeDiagonalTest_isomSpace_algebraic Rrep
  obtain ⟨V, aV, haV⟩ := hIsoAlg.exists_etaleAtlas
  let π : EtalePresentation Rrep.isomSpace := ⟨V, aV, haV⟩
  obtain ⟨isoPW, hPW1, hPW2⟩ := StacksBridge.isomSpace_iso_isomPointwise Rrep
  -- Cast of an isomorphism along an equality of base morphisms.
  have cast_iso_congr : ∀ {A B' : (Spec (CommRingCat.of K) ⟶ T) →
        𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩}
      {α β : Spec (CommRingCat.of K) ⟶ T} (h : α = β) (i : A α ≅ B' α),
      cast (congrArg (fun q => A q ≅ B' q) h) i =
        (eqToIso (congrArg A h)).symm ≪≫ i ≪≫ eqToIso (congrArg B' h) := by
    intro A B' α β h i
    cases h
    simp
  -- The generic isomorphism as a pointwise section over `Spec K`.
  let iK : (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj (StacksBridge.mapObj jK) ≅
      (b.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj (StacksBridge.mapObj jK) :=
    (eqToIso (congrArg (fun q => (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
      (StacksBridge.mapObj q)) (Category.comp_id jK))).symm ≪≫
      StacksBridge.appCompIso a jK (𝟙 T) ≪≫
      (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso ex ≪≫ ι ≪≫
      (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso ey.symm ≪≫
      (StacksBridge.appCompIso b jK (𝟙 T)).symm ≪≫
      eqToIso (congrArg (fun q => (b.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (StacksBridge.mapObj q)) (Category.comp_id jK))
  let ξK : Rrep.isomSpace.obj (op (Spec (CommRingCat.of K))) :=
    isoPW.inv.app _ (⟨jK, iK⟩ :
      (StacksBridge.isomPointwise a b).obj (op (Spec (CommRingCat.of K))))
  have hξK : Rrep.isomToBase.app (op (Spec (CommRingCat.of K))) ξK = jK := hPW2 _ jK iK
  -- Extend uniquely along the proper Isom space.
  obtain ⟨ξR, ⟨hξR1, hξR2⟩, hξRuniq⟩ := properSpace_section_extension R K Rrep.isomSpace
    hIsoAlg Rrep.isomToBase π hproper ξK hξK
  -- The resulting isomorphism over `Spec R`, pointwise.
  obtain ⟨pR, iR, hpReq, hpR⟩ : ∃ (p : T ⟶ T)
      (i : (a.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj p) ≅
        (b.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj p)),
      isoPW.hom.app (op T) ξR =
        (⟨p, i⟩ : (StacksBridge.isomPointwise a b).obj (op T)) ∧ p = 𝟙 T := by
    obtain ⟨i0, hi0⟩ := hPW1 (op T) ξR
    exact ⟨_, i0, hi0, hξR1⟩
  subst hpR
  let φ : x ≅ y := ex.symm ≪≫ iR ≪≫ ey
  -- Transporting a pointwise isomorphism to `Spec K` corresponds to restriction.
  have hiff : ∀ iR' : (a.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 T)) ≅
        (b.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 T)),
      cast (congrArg (fun q => (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (StacksBridge.mapObj q) ≅
        (b.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj (StacksBridge.mapObj q))
        (Category.comp_id jK)) (StacksBridge.transpIso jK iR') = iK ↔
      (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso iR' =
        (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso ex ≪≫ ι ≪≫
          (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso ey.symm := by
    intro iR'
    have htransp : StacksBridge.transpIso jK iR' =
        StacksBridge.appCompIso a jK (𝟙 T) ≪≫
          (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso iR' ≪≫
          (StacksBridge.appCompIso b jK (𝟙 T)).symm :=
      StacksBridge.transpIso_eq (α := a) (β := b) jK iR'
    rw [show cast (congrArg (fun q => (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (StacksBridge.mapObj q) ≅
          (b.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj (StacksBridge.mapObj q))
          (Category.comp_id jK)) (StacksBridge.transpIso jK iR') =
        (eqToIso (congrArg (fun q => (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (StacksBridge.mapObj q)) (Category.comp_id jK))).symm ≪≫
          StacksBridge.transpIso jK iR' ≪≫
          eqToIso (congrArg (fun q => (b.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (StacksBridge.mapObj q)) (Category.comp_id jK)) from
        cast_iso_congr (A := fun q => (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (StacksBridge.mapObj q))
          (B' := fun q => (b.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (StacksBridge.mapObj q))
          (Category.comp_id jK) (StacksBridge.transpIso jK iR'), htransp]
    show (eqToIso (congrArg (fun q => (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (StacksBridge.mapObj q)) (Category.comp_id jK))).symm ≪≫
        (StacksBridge.appCompIso a jK (𝟙 T) ≪≫
          (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso iR' ≪≫
          (StacksBridge.appCompIso b jK (𝟙 T)).symm) ≪≫
        eqToIso (congrArg (fun q => (b.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (StacksBridge.mapObj q)) (Category.comp_id jK)) =
      (eqToIso (congrArg (fun q => (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (StacksBridge.mapObj q)) (Category.comp_id jK))).symm ≪≫
        StacksBridge.appCompIso a jK (𝟙 T) ≪≫
        (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso ex ≪≫ ι ≪≫
        (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso ey.symm ≪≫
        (StacksBridge.appCompIso b jK (𝟙 T)).symm ≪≫
        eqToIso (congrArg (fun q => (b.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (StacksBridge.mapObj q)) (Category.comp_id jK)) ↔ _
    constructor
    · intro h
      apply Iso.ext
      have hh := congrArg Iso.hom h
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] at hh
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      have hh1 := (Iso.cancel_iso_hom_left
        (eqToIso (congrArg (fun q => (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (StacksBridge.mapObj q)) (Category.comp_id jK))).symm _ _).mp hh
      have hh2 := (Iso.cancel_iso_hom_left (StacksBridge.appCompIso a jK (𝟙 T)) _ _).mp hh1
      simp only [← Category.assoc] at hh2
      have hh3 := (Iso.cancel_iso_hom_right _ _
        (eqToIso (congrArg (fun q => (b.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (StacksBridge.mapObj q)) (Category.comp_id jK)))).mp hh2
      have hh4 := (Iso.cancel_iso_hom_right _ _
        (StacksBridge.appCompIso b jK (𝟙 T)).symm).mp hh3
      simp only [Category.assoc] at hh4
      exact hh4
    · intro h
      apply Iso.ext
      have hh := congrArg Iso.hom h
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at hh
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      rw [hh]
      simp only [Category.assoc]
  have hcast : cast (congrArg (fun q => (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (StacksBridge.mapObj q) ≅
        (b.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj (StacksBridge.mapObj q))
        (Category.comp_id jK)) (StacksBridge.transpIso jK iR) = iK := by
    have hptK : isoPW.hom.app (op (Spec (CommRingCat.of K)))
        (Rrep.isomSpace.map jK.op ξR) = isoPW.hom.app (op (Spec (CommRingCat.of K))) ξK :=
      congrArg _ hξR2
    rw [isoPW.hom.naturality_apply, hpReq, StacksBridge.isomPointwise_map_apply] at hptK
    rw [show ξK = isoPW.inv.app _ (⟨jK, iK⟩ :
        (StacksBridge.isomPointwise a b).obj (op (Spec (CommRingCat.of K)))) from rfl] at hptK
    simp only [CategoryTheory.Iso.inv_hom_id_app_apply] at hptK
    exact (cast_eq_iff_heq).2 (Sigma.ext_iff.mp hptK).2
  have hφrestrict : (𝒳.X.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.mapIso φ = ι := by
    have h1 : (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso iR =
        (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso ex ≪≫ ι ≪≫
          (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso ey.symm :=
      (hiff iR).mp hcast
    show (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso φ = ι
    apply Iso.ext
    have hh := congrArg Iso.hom h1
    simp only [φ, Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Functor.mapIso_inv] at hh ⊢
    rw [hh]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
    rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  refine ⟨φ, hφrestrict, ?_⟩
  intro φ' hφ'
  -- A competing isomorphism gives a competing section, hence the same section.
  let iR' : (a.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 T)) ≅
      (b.app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 T)) :=
    ex ≪≫ φ' ≪≫ ey.symm
  have hiR' : (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso iR' =
      (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso ex ≪≫ ι ≪≫
        (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso ey.symm := by
    show (𝒳.X.toSchPseudofunctor.map jK.op.toLoc).toFunctor.mapIso iR' = _
    simp only [iR', Functor.mapIso_trans, Functor.mapIso_symm]
    rw [hφ']
  let ξR' : Rrep.isomSpace.obj (op T) :=
    isoPW.inv.app _ (⟨𝟙 T, iR'⟩ : (StacksBridge.isomPointwise a b).obj (op T))
  have hξR'1 : Rrep.isomToBase.app (op T) ξR' = 𝟙 T := hPW2 _ (𝟙 T) iR'
  have hξR'2 : Rrep.isomSpace.map
      (Spec.map (CommRingCat.ofHom (algebraMap R K))).op ξR' = ξK := by
    show Rrep.isomSpace.map jK.op ξR' = ξK
    have hnat : Rrep.isomSpace.map jK.op ξR' =
        isoPW.inv.app _ ((StacksBridge.isomPointwise a b).map jK.op
          (⟨𝟙 T, iR'⟩ : (StacksBridge.isomPointwise a b).obj (op T))) :=
      (isoPW.inv.naturality_apply jK.op _).symm
    rw [hnat, StacksBridge.isomPointwise_map_apply]
    show isoPW.inv.app _ (⟨jK ≫ 𝟙 T, StacksBridge.transpIso jK iR'⟩ :
        (StacksBridge.isomPointwise a b).obj (op (Spec (CommRingCat.of K)))) =
      isoPW.inv.app _ (⟨jK, iK⟩ :
        (StacksBridge.isomPointwise a b).obj (op (Spec (CommRingCat.of K))))
    congr 1
    apply Sigma.ext (Category.comp_id jK)
    exact (cast_eq_iff_heq).mp ((hiff iR').mpr hiR')
  have hξR'eq : ξR' = ξR := hξRuniq ξR' ⟨hξR'1, hξR'2⟩
  have hpt : isoPW.hom.app (op T) ξR' = isoPW.hom.app (op T) ξR := congrArg _ hξR'eq
  rw [show ξR' = isoPW.inv.app _ (⟨𝟙 T, iR'⟩ :
      (StacksBridge.isomPointwise a b).obj (op T)) from rfl, hpReq] at hpt
  simp only [CategoryTheory.Iso.inv_hom_id_app_apply] at hpt
  have hiReq : iR' = iR := eq_of_heq (Sigma.ext_iff.mp hpt).2
  calc φ' = ex.symm ≪≫ iR' ≪≫ ey := by
        apply Iso.ext
        simp only [iR', Iso.trans_hom, Iso.symm_hom]
        simp [Category.assoc]
    _ = φ := by rw [hiReq]

end HodgeAtoms.Stack
