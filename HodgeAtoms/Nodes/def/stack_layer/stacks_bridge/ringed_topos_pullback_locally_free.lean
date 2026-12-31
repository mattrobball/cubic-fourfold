module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalTypesToposPullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_local_chart_cover
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_local_generators_over_free_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_module_pullback_over_iso
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.FiniteLocallyFree
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.direct_image_ring_sheaves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction

public section

open CategoryTheory

namespace HodgeAtoms.Stack.StacksBridge

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
  [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal Opposite

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

set_option backward.isDefEq.respectTransparency false in

/-- The StacksFrontier morphism of ringed topoi underlying a project ringed-topos
morphism, with the same geometric inverse and direct images. -/
@[blueprint "def.stack_layer.stacks_bridge.ringed_topos_pullback_locally_free.ringed_topos_hom"]
theorem ringedToposHomOfRingedToposMorphism
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S) :
    ∃ f : Stacks.AlgebraicGeometry.RingedToposHom ⟨D, K, S⟩ ⟨C, J, R⟩,
      f.toToposHom.inverseImage = φ.geometric.L ∧
      f.toToposHom.pushforward = φ.geometric.R := by
  -- The geometric morphism, read in StacksFrontier.
  let toTopos : Stacks.MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)) :=
    { pushforward := φ.geometric.R
      inverseImage := φ.geometric.L
      adj := φ.geometric.adj
      preservesFiniteLimits := φ.geometric.preservesFiniteLimits }
  have eR : (CategoryTheory.Sheaf.ringedDirectImage φ.geometric).obj S ≅
      (Stacks.Sheaves.ToposPushforward.pushforwardCommRingFunctor toTopos).obj S := by
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
      φ.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts φ.geometric.R := inferInstance
    letI : φ.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts φ.geometric.R
    have prodComparison_eq : ∀ (A B : Sheaf K (Type w)) (U : Cᵒᵖ)
        (a : (φ.geometric.R.obj A).obj.obj U) (b : (φ.geometric.R.obj B).obj.obj U),
        letI : @BraidedCategory (Sheaf K (Type w)) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        letI : @BraidedCategory (Sheaf J (Type w)) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        letI : φ.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts φ.geometric.R
        let e : A ⊗ B ⟶ A ⨯ B := prod.lift (fst A B) (snd A B)
        (φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map e
          ((μ φ.geometric.R A B).hom.app U
            (show (φ.geometric.R.obj A ⊗ φ.geometric.R.obj B).obj.obj U from (a, b))) =
          Stacks.CategoryTheory.Functor.prodObjMk (P := φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
            (A := A) (B := B) a b := by
      intro A B U a b
      letI : @BraidedCategory (Sheaf K (Type w)) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      letI : @BraidedCategory (Sheaf J (Type w)) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      letI : φ.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts φ.geometric.R
      let e : A ⊗ B ⟶ A ⨯ B := prod.lift (fst A B) (snd A B)
      haveI : PreservesFiniteProducts (φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U) :=
        comp_preservesFiniteProducts φ.geometric.R (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
      change (φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map (prod.lift (fst A B) (snd A B))
          ((μ φ.geometric.R A B).hom.app U
            (show (φ.geometric.R.obj A ⊗ φ.geometric.R.obj B).obj.obj U from (a, b))) =
        Stacks.CategoryTheory.Functor.prodObjMk (P := φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
          (A := A) (B := B) a b
      refine Stacks.CategoryTheory.Functor.prodObjMk_ext.{w} (P := φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
        (x := (φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map (prod.lift (fst A B) (snd A B))
          ((μ φ.geometric.R A B).hom.app U
            (show (φ.geometric.R.obj A ⊗ φ.geometric.R.obj B).obj.obj U from (a, b))))
        (y := Stacks.CategoryTheory.Functor.prodObjMk (P := φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
          (A := A) (B := B) a b) ?_ ?_
      · rw [Stacks.CategoryTheory.Functor.map_fst_prodObjMk (P := φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)]
        change ((φ.geometric.R.map e ≫ φ.geometric.R.map prod.fst).hom.app U)
          ((μ φ.geometric.R A B).hom.app U
            (show (φ.geometric.R.obj A ⊗ φ.geometric.R.obj B).obj.obj U from (a, b))) = a
        rw [← φ.geometric.R.map_comp, Limits.prod.lift_fst]
        have hfst : μ φ.geometric.R A B ≫ φ.geometric.R.map (fst A B) =
            fst (φ.geometric.R.obj A) (φ.geometric.R.obj B) := by
          simp [Functor.Monoidal.μ_fst]
        exact ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) U)
          (show (φ.geometric.R.obj A ⊗ φ.geometric.R.obj B).obj.obj U from (a, b))
      · rw [Stacks.CategoryTheory.Functor.map_snd_prodObjMk (P := φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)]
        change ((φ.geometric.R.map e ≫ φ.geometric.R.map prod.snd).hom.app U)
          ((μ φ.geometric.R A B).hom.app U
            (show (φ.geometric.R.obj A ⊗ φ.geometric.R.obj B).obj.obj U from (a, b))) = b
        rw [← φ.geometric.R.map_comp, Limits.prod.lift_snd]
        have hsnd : μ φ.geometric.R A B ≫ φ.geometric.R.map (snd A B) =
            snd (φ.geometric.R.obj A) (φ.geometric.R.obj B) := by
          simp [Functor.Monoidal.μ_snd]
        exact ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) U)
          (show (φ.geometric.R.obj A ⊗ φ.geometric.R.obj B).obj.obj U from (a, b))
    have sectionsProdLift_eq : ∀ (A B : Sheaf K (Type w)) (U : Dᵒᵖ)
        (a : A.obj.obj U) (b : B.obj.obj U),
        letI : @BraidedCategory (Sheaf K (Type w)) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        (Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map (prod.lift (fst A B) (snd A B))
          (show (A ⊗ B).obj.obj U from (a, b)) =
          Stacks.CategoryTheory.Functor.prodObjMk (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor K U) (A := A) (B := B) a b := by
      intro A B U a b
      letI : @BraidedCategory (Sheaf K (Type w)) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      apply Stacks.CategoryTheory.Functor.prodObjMk_ext.{w} (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor K U)
      · exact (ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Limits.prod.lift_fst (fst A B) (snd A B))) U)
          (show (A ⊗ B).obj.obj U from (a, b))).trans
          (Stacks.CategoryTheory.Functor.map_fst_prodObjMk (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor K U) a b).symm
      · exact (ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Limits.prod.lift_snd (fst A B) (snd A B))) U)
          (show (A ⊗ B).obj.obj U from (a, b))).trans
          (Stacks.CategoryTheory.Functor.map_snd_prodObjMk (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor K U) a b).symm
    let R₁ := ((CategoryTheory.Sheaf.sheafCommRingEquivCommRingObj K).functor.obj S).X
    letI : CommRingObj R₁ :=
      ((CategoryTheory.Sheaf.sheafCommRingEquivCommRingObj K).functor.obj S).commRingObj
    have hadd_mor : prod.lift (fst R₁ R₁) (snd R₁ R₁) ≫
        Stacks.CategoryTheory.Sheaf.ringAddHom (Stacks.SheafOfModules.Tensor.ringSheaf S) =
        AddMonObj.add (X := R₁) := by
      ext U ⟨a, b⟩
      have h := Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringAddHom
        (Stacks.SheafOfModules.Tensor.ringSheaf S) U a b
      have hp := sectionsProdLift_eq R₁ R₁ U a b
      change (Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map
        (Stacks.CategoryTheory.Sheaf.ringAddHom (Stacks.SheafOfModules.Tensor.ringSheaf S))
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map (prod.lift (fst R₁ R₁) (snd R₁ R₁))
          (show (R₁ ⊗ R₁).obj.obj U from (a, b))) =
        (show S.obj.obj U from a) + (show S.obj.obj U from b)
      rw [hp, h]
    have hmul_mor : prod.lift (fst R₁ R₁) (snd R₁ R₁) ≫
        Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.SheafOfModules.Tensor.ringSheaf S) =
        MonObj.mul (X := R₁) := by
      ext U ⟨a, b⟩
      have h := Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringMulHom
        (Stacks.SheafOfModules.Tensor.ringSheaf S) U a b
      have hp := sectionsProdLift_eq R₁ R₁ U a b
      change (Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map
        (Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.SheafOfModules.Tensor.ringSheaf S))
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map (prod.lift (fst R₁ R₁) (snd R₁ R₁))
          (show (R₁ ⊗ R₁).obj.obj U from (a, b))) =
        (show S.obj.obj U from a) * (show S.obj.obj U from b)
      rw [hp, h]
    let T := (CategoryTheory.finiteProductCommRingObjectTransport.1
      (Sheaf K (Type w)) (Sheaf J (Type w)) φ.geometric.R).1
    let A_Hodge := ((CategoryTheory.Sheaf.sheafCommRingEquivCommRingObj K).functor ⋙ T ⋙
      (CategoryTheory.Sheaf.sheafCommRingEquivCommRingObj J).inverse).obj S
    let A_Stacks := Stacks.Sheaves.ToposPullback.pullbackRingSheaf J φ.geometric.R
      (Stacks.SheafOfModules.Tensor.ringSheaf S)
    let ringEquivU (U : Cᵒᵖ) :
        (TauCeti.SheafOfModules.ringCatSheaf A_Hodge).obj.obj U ≃+* A_Stacks.obj.obj U :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun a b => by
          have hcomp := prodComparison_eq R₁ R₁ U a b
          have h1 := congrArg (fun f => (φ.geometric.R.map f).hom.app U
            ((μ φ.geometric.R R₁ R₁).hom.app U
              (show (φ.geometric.R.obj R₁ ⊗ φ.geometric.R.obj R₁).obj.obj U from (a, b)))) hmul_mor
          rw [φ.geometric.R.map_comp] at h1
          exact h1.symm.trans (congrArg ((φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
            (Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.SheafOfModules.Tensor.ringSheaf S))) hcomp)
        map_add' := fun a b => by
          have hcomp := prodComparison_eq R₁ R₁ U a b
          have h1 := congrArg (fun f => (φ.geometric.R.map f).hom.app U
            ((μ φ.geometric.R R₁ R₁).hom.app U
              (show (φ.geometric.R.obj R₁ ⊗ φ.geometric.R.obj R₁).obj.obj U from (a, b)))) hadd_mor
          rw [φ.geometric.R.map_comp] at h1
          exact h1.symm.trans (congrArg ((φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
            (Stacks.CategoryTheory.Sheaf.ringAddHom (Stacks.SheafOfModules.Tensor.ringSheaf S))) hcomp) }
    let hom : TauCeti.SheafOfModules.ringCatSheaf A_Hodge ⟶ A_Stacks :=
      { hom :=
          { app U := RingCat.ofHom (R := (TauCeti.SheafOfModules.ringCatSheaf A_Hodge).obj.obj U)
              (S := A_Stacks.obj.obj U) (ringEquivU U).toRingHom
            naturality {U V} g := by ext x; rfl } }
    let inv : A_Stacks ⟶ TauCeti.SheafOfModules.ringCatSheaf A_Hodge :=
      { hom :=
          { app U := RingCat.ofHom (R := A_Stacks.obj.obj U)
              (S := (TauCeti.SheafOfModules.ringCatSheaf A_Hodge).obj.obj U)
              (ringEquivU U).symm.toRingHom
            naturality {U V} g := by ext x; rfl } }
    let eRing : TauCeti.SheafOfModules.ringCatSheaf A_Hodge ≅ A_Stacks :=
      { hom := hom, inv := inv,
        hom_inv_id := by ext U x; rfl,
        inv_hom_id := by ext U x; rfl }
    exact (Stacks.Sheaves.ToposPullback.fullyFaithfulForgetCommRingSheaf J).preimageIso eRing
  let a_dir : R ⟶ (CategoryTheory.Sheaf.ringedDirectImage φ.geometric).obj S :=
    (CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      φ.geometric).homEquiv R S φ.structureMap
  let f : Stacks.AlgebraicGeometry.RingedToposHom ⟨D, K, S⟩ ⟨C, J, R⟩ :=
    { toToposHom := toTopos
      fSharp := a_dir ≫ eR.hom }
  exact ⟨f, rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Comparison of the project ringed-topos module pullback with the StacksFrontier
`RingedToposHom` pullback (Stacks 03DO (1)): the project morphism `φ` corresponds to a
StacksFrontier morphism of ringed topoi with the same inverse and direct images, finite
locally free generator data gives local freeness on site, and local freeness on site of the
StacksFrontier pullback transports back to locally free generator data for the project
pullback over a refinement of the original cover: for every index of the pulled-back
data there is a section over its chart of the inverse image along the geometric
component of `φ` of the sheafified representable of the corresponding original chart,
with the same generator index types along the refinement. -/
@[blueprint "def.stack_layer.stacks_bridge.ringed_topos_pullback_locally_free"]
theorem ringedToposModulePullback_locallyFreeData_of_isLocallyFreeOnSite
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    (A : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))
    (q : A.LocalGeneratorsData.{w}) (hq : q.IsLocallyFreeData)
    (hqfin : ∀ i, Finite (q.generators i).I) :
    ∃ f : Stacks.AlgebraicGeometry.RingedToposHom ⟨D, K, S⟩ ⟨C, J, R⟩,
      f.toToposHom.inverseImage = φ.geometric.L ∧
      f.toToposHom.pushforward = φ.geometric.R ∧
      (Stacks.SheafOfModules.IsLocallyFreeOnSite A) ∧
      ∀ h : (Stacks.SheafOfModules.IsLocallyFreeOnSite (f.toModulesHom.pullbackModules.obj A)),
        ∃ q' : ((CategoryTheory.Sheaf.modulePullback R S φ).obj A).LocalGeneratorsData.{w},
          q'.IsLocallyFreeData ∧ ∃ eI : q'.I → q.I,
            ∃ p : ∀ i, (φ.geometric.L.obj
              ((presheafToSheaf J (Type w)).obj (yoneda.obj (q.X (eI i))))).obj.obj
                (op (q'.X i)),
            ∀ i, Nonempty ((q'.generators i).I ≃ (q.generators (eI i)).I) := by
  haveI : q.IsLocallyFreeData := hq
  haveI : q.IsFiniteType := ⟨fun i => ⟨hqfin i⟩⟩
  obtain ⟨f, hfL, hfR⟩ := ringedToposHomOfRingedToposMorphism R S φ
  have hA : (Stacks.SheafOfModules.IsLocallyFreeOnSite A) := by
    haveI : q.IsLocallyFreeData := hq
    refine (Stacks.SheafOfModules.isLocallyFreeOnSite_iff_exists_cover_isFree
      (⟨C, J, R⟩ : Stacks.AlgebraicGeometry.RingedSite.{w, w, w}) A).mpr
      ⟨q.I, q.X, q.coversTop, fun i => ?_⟩
    let eFree : SheafOfModules.free
        (R := (TauCeti.SheafOfModules.ringCatSheaf R).over (q.X i)) (q.generators i).I ≅
        A.over (q.X i) := asIso (q.generators i).π
    refine ⟨(q.generators i).I, fun k => SheafOfModules.ιFree k ≫ eFree.hom, ⟨?_⟩⟩
    refine Cofan.IsColimit.mk _
      (fun s => eFree.inv ≫ Cofan.IsColimit.desc
        (SheafOfModules.isColimitFreeCofan (q.generators i).I) (fun k => s.inj k)) ?_ ?_
    · intro s k
      exact (Category.assoc _ _ _).trans
        ((congrArg (SheafOfModules.ιFree k ≫ ·) (Iso.hom_inv_id_assoc eFree _)).trans
          (Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan (q.generators i).I)
            (fun k => s.inj k) k))
    · intro s m hm
      rw [Iso.eq_inv_comp]
      refine Cofan.IsColimit.hom_ext
        (SheafOfModules.isColimitFreeCofan (q.generators i).I) _ _ fun a => ?_
      rw [Cofan.IsColimit.fac]
      simpa [Category.assoc] using hm a
  -- Step 1: module inverse image along the geometric morphism.
  obtain ⟨I, Y, index, p, hY⟩ :=
    HodgeAtoms.Stack.moduleInverseImageLocalChartCover φ.geometric q.X q.coversTop
  have hIso := HodgeAtoms.Stack.moduleInverseImage_localGenerators_over_freeIso
    φ.geometric R A q Y index p
  let q₁ : ((CategoryTheory.Sheaf.moduleInverseImage φ.geometric R).obj
      A).LocalGeneratorsData.{w} :=
    { I := I
      X := Y
      coversTop := hY
      generators i := (SheafOfModules.free.generatingSections
        (R := (TauCeti.SheafOfModules.ringCatSheaf
          ((CategoryTheory.Sheaf.ringedInverseImage φ.geometric).obj R)).over (Y i))
        ((q.generators (index i)).I)).equivOfIso (Classical.choice (hIso i)) }
  have hq₁ : q₁.IsLocallyFreeData := ⟨fun _i => inferInstance⟩
  haveI : q₁.IsLocallyFreeData := hq₁
  -- Step 2: scalar extension along the structure map.
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
      (TauCeti.SheafOfModules.ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  let M₁ := (CategoryTheory.Sheaf.moduleInverseImage φ.geometric R).obj A
  let R' : Sheaf K RingCat.{w} := TauCeti.SheafOfModules.ringCatSheaf
    ((CategoryTheory.Sheaf.ringedInverseImage φ.geometric).obj R)
  let S' : Sheaf K RingCat.{w} := TauCeti.SheafOfModules.ringCatSheaf S
  let beta (i : q₁.I) :
      R'.over (Y i) ⟶
        (((𝟭 (Over (Y i))).sheafPushforwardContinuous RingCat.{w}
          (K.over (Y i)) (K.over (Y i))).obj (S'.over (Y i))) :=
    ((K.overPullback RingCat.{w} (Y i)).map α) ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over (Y i))).inv.app
        (S'.over (Y i))
  let (i : q₁.I) :
      (SheafOfModules.pushforward (F := 𝟭 (Over (Y i)))
        (J := K.over (Y i)) (K := K.over (Y i)) (beta i)).IsRightAdjoint := by
    let : (PresheafOfModules.pushforward (F := 𝟭 (Over (Y i))) (beta i).hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 (Over (Y i))) (beta i).hom)
    exact (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 (Over (Y i))) (J := K.over (Y i)) (K := K.over (Y i))
      (beta i)).isRightAdjoint
  have hbeta_eq (i : q₁.I) :
      beta i = (K.overPullback RingCat.{w} (Y i)).map α ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over (Y i))).inv.app
          (S'.over (Y i)) := rfl
  let e (i : q₁.I) := Classical.choice
    (HodgeAtoms.Stack.sheafModulePullbackOverIso R' S' α M₁ (Y i) (beta i) (hbeta_eq i))
  let gen (i : q₁.I) :
      (((SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).obj M₁).over
        (Y i)).GeneratingSections :=
    (SheafOfModules.free.generatingSections
      (R := S'.over (Y i)) ((q₁.generators i).I)).equivOfIso
      ((((SheafOfModules.pullbackObjFreeIso (beta i) _).symm ≪≫
        (SheafOfModules.pullback (F := 𝟭 (Over (Y i))) (J := K.over (Y i))
          (K := K.over (Y i)) (beta i)).mapIso (asIso (q₁.generators i).π))) ≪≫ (e i))
  let q' : (((SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).obj
      M₁).LocalGeneratorsData.{w}) :=
    { I := q₁.I
      X := Y
      coversTop := hY
      generators := gen }
  have hq' : q'.IsLocallyFreeData := ⟨fun i => inferInstance⟩
  exact ⟨f, hfL, hfR, hA, fun _ => ⟨q', hq', index, p, fun i => ⟨Equiv.refl _⟩⟩⟩

/-- Finite locally free form of the comparison (Stacks 03DO (2)): locally free generator
data of constant rank `r` gives finite local freeness on site, and finite local freeness on
site of the StacksFrontier pullback transports back to locally free generator data for the
project pullback of constant rank `r`. -/
@[blueprint "def.stack_layer.stacks_bridge.ringed_topos_pullback_finite_locally_free"]
theorem ringedToposModulePullback_finiteLocallyFreeData_of_isFiniteLocallyFreeOnSite
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    (A : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))
    (q : A.LocalGeneratorsData.{w}) (hq : q.IsLocallyFreeData) (r : ℕ)
    (hRank : ∀ i, Nonempty ((q.generators i).I ≃ Fin r)) :
    ∃ f : Stacks.AlgebraicGeometry.RingedToposHom ⟨D, K, S⟩ ⟨C, J, R⟩,
      f.toToposHom.inverseImage = φ.geometric.L ∧
      f.toToposHom.pushforward = φ.geometric.R ∧
      (Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite A) ∧
      ∀ h : (Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite (f.toModulesHom.pullbackModules.obj A)),
        ∃ q' : ((CategoryTheory.Sheaf.modulePullback R S φ).obj A).LocalGeneratorsData.{w},
          q'.IsLocallyFreeData ∧ ∀ i, Nonempty ((q'.generators i).I ≃ Fin r) := by
  haveI : q.IsLocallyFreeData := hq
  haveI : q.IsFiniteType :=
    ⟨fun i => ⟨Finite.of_equiv _ (Classical.choice (hRank i)).symm⟩⟩
  have hAfin : (Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite A) :=
    Stacks.SheafOfModules.isFiniteLocallyFreeOnSite_of_isFiniteLocallyFree A
      ⟨⟨q, hq, inferInstance⟩⟩
  obtain ⟨f, hfL, hfR⟩ := ringedToposHomOfRingedToposMorphism R S φ
  -- Step 1: module inverse image along the geometric morphism.
  obtain ⟨I, Y, index, p, hY⟩ :=
    HodgeAtoms.Stack.moduleInverseImageLocalChartCover φ.geometric q.X q.coversTop
  have hIso := HodgeAtoms.Stack.moduleInverseImage_localGenerators_over_freeIso
    φ.geometric R A q Y index p
  let q₁ : ((CategoryTheory.Sheaf.moduleInverseImage φ.geometric R).obj
      A).LocalGeneratorsData.{w} :=
    { I := I
      X := Y
      coversTop := hY
      generators i := (SheafOfModules.free.generatingSections
        (R := (TauCeti.SheafOfModules.ringCatSheaf
          ((CategoryTheory.Sheaf.ringedInverseImage φ.geometric).obj R)).over (Y i))
        ((q.generators (index i)).I)).equivOfIso (Classical.choice (hIso i)) }
  have hq₁ : q₁.IsLocallyFreeData := ⟨fun _i => inferInstance⟩
  haveI : q₁.IsLocallyFreeData := hq₁
  -- Step 2: scalar extension along the structure map.
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
      (TauCeti.SheafOfModules.ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  let M₁ := (CategoryTheory.Sheaf.moduleInverseImage φ.geometric R).obj A
  let R' : Sheaf K RingCat.{w} := TauCeti.SheafOfModules.ringCatSheaf
    ((CategoryTheory.Sheaf.ringedInverseImage φ.geometric).obj R)
  let S' : Sheaf K RingCat.{w} := TauCeti.SheafOfModules.ringCatSheaf S
  let beta (i : q₁.I) :
      R'.over (Y i) ⟶
        (((𝟭 (Over (Y i))).sheafPushforwardContinuous RingCat.{w}
          (K.over (Y i)) (K.over (Y i))).obj (S'.over (Y i))) :=
    ((K.overPullback RingCat.{w} (Y i)).map α) ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over (Y i))).inv.app
        (S'.over (Y i))
  let (i : q₁.I) :
      (SheafOfModules.pushforward (F := 𝟭 (Over (Y i)))
        (J := K.over (Y i)) (K := K.over (Y i)) (beta i)).IsRightAdjoint := by
    let : (PresheafOfModules.pushforward (F := 𝟭 (Over (Y i))) (beta i).hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 (Over (Y i))) (beta i).hom)
    exact (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 (Over (Y i))) (J := K.over (Y i)) (K := K.over (Y i))
      (beta i)).isRightAdjoint
  have hbeta_eq (i : q₁.I) :
      beta i = (K.overPullback RingCat.{w} (Y i)).map α ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over (Y i))).inv.app
          (S'.over (Y i)) := rfl
  let e (i : q₁.I) := Classical.choice
    (HodgeAtoms.Stack.sheafModulePullbackOverIso R' S' α M₁ (Y i) (beta i) (hbeta_eq i))
  let gen (i : q₁.I) :
      (((SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).obj M₁).over
        (Y i)).GeneratingSections :=
    (SheafOfModules.free.generatingSections
      (R := S'.over (Y i)) ((q₁.generators i).I)).equivOfIso
      ((((SheafOfModules.pullbackObjFreeIso (beta i) _).symm ≪≫
        (SheafOfModules.pullback (F := 𝟭 (Over (Y i))) (J := K.over (Y i))
          (K := K.over (Y i)) (beta i)).mapIso (asIso (q₁.generators i).π))) ≪≫ (e i))
  let q' : (((SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).obj
      M₁).LocalGeneratorsData.{w}) :=
    { I := q₁.I
      X := Y
      coversTop := hY
      generators := gen }
  have hq' : q'.IsLocallyFreeData := ⟨fun i => inferInstance⟩
  refine ⟨f, hfL, hfR, hAfin, fun _ => ⟨q', hq', fun i => ?_⟩⟩
  exact hRank (index i)

end HodgeAtoms.Stack.StacksBridge
