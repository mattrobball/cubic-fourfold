module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.assoc_sheaf_pullback_freeobj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.nat_trans_iso_of_free
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

/-- On a small ringed site with a terminal object `T`, in universe `v`, let `φ : R(T) → R` be the
map from the constant presheaf of rings on `R(T)` to `R` (the counit of the constant presheaf
adjunction at `R`), whose `T`-component is the identity of `R(T)`. For an `R(T)`-module `M`, let
`P` be the constant presheaf of modules on `M` and `Q` its pullback along `φ`. Let `σ : M → Q(T)`
be the `T`-component of the unit at `P` of the pullback–pushforward adjunction along `φ`
(`m ↦ m ⊗ 1`), followed by the canonical identification of the restriction of scalars of `Q(T)`
along `φ_T = id` with `Q(T)`. Then `σ` is an isomorphism of `R(T)`-modules, and the unit of the
associated sheaf of modules adjunction at `M` is `σ` followed by the associated-sheaf map of `Q`
evaluated at `T`. -/
@[blueprint "HodgeAtoms.Stack.assocSheaf_unit_app_eq_toSheafify"]
theorem assocSheaf_unit_app_eq_toSheafify {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (M : ModuleCat.{v} (R.obj.obj (op T))) :
    let φ := (constantPresheafAdj RingCat.{v} hT).counit.app R.obj
    let P := (PresheafOfModules.constFunctor
      (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))))).obj M
    let Q := (PresheafOfModules.pullback (F := 𝟭 C) φ).obj P
    let σ : M ⟶ Q.obj (op T) :=
      ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ).unit.app P).app (op T) ≫
        (ModuleCat.restrictScalarsId' (φ.app (op T)).hom
          (by
            rw [constantPresheafAdj_counit_app_app, show hT.from T = 𝟙 T from hT.hom_ext _ _,
              op_id, R.obj.map_id]
            rfl)).hom.app (Q.obj (op T))
    IsIso σ ∧
      (associatedSheafAdjunction R hT).unit.app M =
        σ ≫ (PresheafOfModules.toSheafify (𝟙 R.obj)
          (CategoryTheory.toSheafify J Q.presheaf)).app (op T) := by
  intro φ P Q σ
  refine ⟨?_, ?_⟩
  · let RT := R.obj.obj (op T)
    let cS : Cocone ((Functor.const Cᵒᵖ).obj RT) := Cocone.mk RT (𝟙 _)
    have hφT : (φ.app (op T)).hom = RingHom.id _ := by
      rw [constantPresheafAdj_counit_app_app, show hT.from T = 𝟙 T from hT.hom_ext _ _,
        op_id, R.obj.map_id]
      rfl
    let adj₂ := PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ
    let G : ModuleCat.{v} RT ⥤ ModuleCat.{v} RT :=
      PresheafOfModules.constFunctor cS ⋙ PresheafOfModules.pullback (F := 𝟭 C) φ ⋙
        PresheafOfModules.evaluation R.obj (op T)
    let σf : ∀ N : ModuleCat.{v} RT, N ⟶ G.obj N := fun N =>
      (adj₂.unit.app ((PresheafOfModules.constFunctor cS).obj N)).app (op T) ≫
        (ModuleCat.restrictScalarsId' (φ.app (op T)).hom hφT).hom.app _
    let α : 𝟭 _ ⟶ G :=
      { app := σf
        naturality := fun N N' f => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact congrArg (fun k => (k.app (op T)) x)
            (adj₂.unit.naturality ((PresheafOfModules.constFunctor cS).map f)) }
    have hconst : PreservesColimitsOfSize.{v, v} (PresheafOfModules.constFunctor cS) :=
      ⟨fun {_} _ => ⟨fun {_} => ⟨fun {_} hc => ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _
        (fun X => isColimitOfPreserves (ModuleCat.restrictScalars (cS.ι.app X).hom) hc)⟩⟩⟩⟩
    have hpull : PreservesColimitsOfSize.{v, v} (PresheafOfModules.pullback (F := 𝟭 C) φ) :=
      adj₂.leftAdjoint_preservesColimits
    have hG : PreservesFiniteColimits G := by
      have : PreservesColimitsOfSize.{v, v} G := inferInstance
      exact PreservesColimitsOfSize.preservesFiniteColimits G
    have hfree : ∀ I : Type v, IsIso (α.app (ModuleCat.of RT (I →₀ RT))) := by
      intro I
      let N := ModuleCat.of RT (I →₀ RT)
      let F : Cᵒᵖ ⥤ Type v := (Functor.const Cᵒᵖ).obj I
      let PN := (PresheafOfModules.constFunctor cS).obj N
      let u : F ⟶ PN.presheaf ⋙ forget _ :=
        { app := fun X => ↾(fun i => (Finsupp.single i 1 : I →₀ RT))
          naturality := fun X Y f => rfl }
      let j : PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj RT) F ⟶ PN :=
        PresheafOfModules.freeObjDesc u
      have hjapp : ∀ X (x : I →₀ RT), j.app X x = x := by
        intro X x
        induction x using Finsupp.induction_linear with
        | zero => exact map_zero (j.app X).hom
        | add x y hx hy => exact (map_add (j.app X).hom x y).trans (congrArg₂ (· + ·) hx hy)
        | single i r =>
          change (Finsupp.lift _ RT I _) (Finsupp.single i r) = _
          rw [Finsupp.lift_apply, Finsupp.sum_single_index]
          · exact Finsupp.smul_single_one i r
          · exact zero_smul _ _
      have hj : IsIso j := by
        have hX : ∀ X, IsIso (j.app X) := by
          intro X
          rw [ConcreteCategory.isIso_iff_bijective]
          have : ⇑(ConcreteCategory.hom (j.app X)) = id := funext (hjapp X)
          rw [this]
          exact Function.bijective_id
        exact (PresheafOfModules.isoMk (fun X => asIso (j.app X))
          (fun _ _ f => j.naturality f)).isIso_hom
      obtain ⟨e, he⟩ := assocSheaf_pullback_freeObj_iso (C := C) φ F
      let kinv : (PresheafOfModules.pullback (F := 𝟭 C) φ).obj PN ⟶
          PresheafOfModules.freeObj (R := R.obj) F :=
        (PresheafOfModules.pullback (F := 𝟭 C) φ).map (inv j) ≫ e.hom
      have hk : IsIso (kinv.app (op T)) :=
        (inferInstance : IsIso ((PresheafOfModules.evaluation R.obj (op T)).map kinv))
      have hinv : ∀ i : I, (inv j).app (op T) (Finsupp.single i 1) = ModuleCat.freeMk i := by
        intro i
        have h1 := congrArg (fun k => k.app (op T) (ModuleCat.freeMk (R := RT) i))
          (IsIso.hom_inv_id j)
        change (inv j).app (op T) (j.app (op T) (ModuleCat.freeMk (R := RT) i)) =
          ModuleCat.freeMk (R := RT) i at h1
        exact (congrArg (fun z => (inv j).app (op T) z)
          (hjapp (op T) (ModuleCat.freeMk (R := RT) i))).symm.trans h1
      have hg : α.app N ≫ kinv.app (op T) = 𝟙 N := by
        refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_)
        change e.hom.app (op T) (((PresheafOfModules.pullback (F := 𝟭 C) φ).map (inv j)).app (op T)
          ((adj₂.unit.app PN).app (op T) (Finsupp.single i 1))) = Finsupp.single i 1
        have hnat := congrArg (fun k => k.app (op T) (Finsupp.single i (1 : RT)))
          (adj₂.unit.naturality (inv j))
        refine (congrArg (fun z => e.hom.app (op T) z) hnat.symm).trans ?_
        change e.hom.app (op T) ((adj₂.unit.app _).app (op T)
          ((inv j).app (op T) (Finsupp.single i 1))) = _
        rw [hinv i]
        exact he T i
      have : IsIso (α.app N ≫ kinv.app (op T)) := by
        rw [hg]
        exact IsIso.id N
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (α.app N) (kinv.app (op T)) hk this
    have hα : IsIso α := natTrans_isIso_of_isIso_app_free α hfree
    exact NatIso.isIso_app_of_isIso α M
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

end HodgeAtoms.Stack
