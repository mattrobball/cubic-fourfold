module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.nfold_pure_tensor_frame_over
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.nfold_pure_tensor_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.nfold_pure_tensor_smul
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_assembly

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u

/-- Step 2 of the generic nonzero rational section: on any small ringed site, a slice
frame, a refinement `j : V ⟶ W`, a unit `a` over `V` satisfying the powered scalar
equation, and a covering hypothesis for an arbitrary object predicate `P` give the
restricted tensor power isomorphic to the unit, in the direction of
`pushforwardIsoOfChartGeneratorFamily`. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.tensor_power_chart_iso"]
theorem tensorPowerChartIso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (E : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) (W V : C) (j : V ⟶ W)
    (frame : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf (R.over W)) ≅
      E.over W)
    (c : ∀ {T : C} (_p _q : T ⟶ W), (↑(R.obj.obj (op T)))ˣ)
    (he : ∀ {T : C} (p q : T ⟶ W),
      (show E.val.obj (op T) from
        frame.hom.val.app (op (Over.mk p))
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
            (op (Over.mk p))))) =
        (c p q : ↑(R.obj.obj (op T))) •
          (show E.val.obj (op T) from
            frame.hom.val.app (op (Over.mk q))
              (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                (op (Over.mk q))))))
    (k : ℕ) (a : (↑(R.obj.obj (op V)))ˣ)
    (hscalar : ∀ {T : C} (p q : T ⟶ V),
      (R.obj.map q.op).hom (a : ↑(R.obj.obj (op V))) =
        (R.obj.map p.op).hom (a : ↑(R.obj.obj (op V))) *
          ((c (p ≫ j) (q ≫ j) : ↑(R.obj.obj (op T))) ^ (k + 1)))
    {P : ObjectProperty C}
    (hcover : ∀ (X : C), P X →
      Sieve.generate (fun {Y : C} (_f : Y ⟶ X) => Nonempty (Y ⟶ V)) ∈ J X) :
    Nonempty (@Iso _ _
      (PresheafOfModules.pushforward₀Obj (ObjectProperty.ι P)
        (TauCeti.SheafOfModules.ringCatSheaf R).obj
        ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).1).val)
      (PresheafOfModules.pushforward₀Obj (ObjectProperty.ι P)
        (TauCeti.SheafOfModules.ringCatSheaf R).obj
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val)) := by
  obtain ⟨isoPow, hisoPow⟩ :=
    nFoldSheafTensorPower_frame_over_of_unitIso R E W frame k
  -- The frame section at `p`, and the pure tensor of its values along `p ≫ j`.
  let efun : ∀ {T : C} (t : T ⟶ W), E.val.obj (op T) :=
    fun {T} t => (show E.val.obj (op T) from
      frame.hom.val.app (op (Over.mk t))
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
          (op (Over.mk t)))))
  let puref : ∀ {T : C} (t : T ⟶ W),
      ↑(((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).1).val.obj (op T)) :=
    fun {T} t => (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).2 (op T)
      (fun _ => efun t)
  have he_f : ∀ {T : C} (p q : T ⟶ W),
      efun p = (c p q : ↑(R.obj.obj (op T))) • efun q := he
  -- Restriction sends the frame section at `p` to the frame section at the composite.
  have he_map : ∀ {S T : C} (f : S ⟶ T) (p : T ⟶ W),
      E.val.map f.op (efun p) = efun (f ≫ p) := by
    intro S T f p
    let i_over : Over.mk (f ≫ p) ⟶ Over.mk p := Over.homMk f rfl
    have hnat := ConcreteCategory.congr_hom (frame.hom.val.naturality i_over.op)
      (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
        (op (Over.mk p))))
    change frame.hom.val.app (op (Over.mk (f ≫ p)))
        ((R.obj.map f.op).hom
          (1 : ↑(R.obj.obj (op T)))) =
      E.val.map f.op (show E.val.obj (op T) from
        frame.hom.val.app (op (Over.mk p))
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
            (op (Over.mk p))))) at hnat
    rw [map_one] at hnat
    exact hnat.symm
  -- Ring restriction along a composite is the composite of the restrictions, for `a`.
  have hres_a : ∀ {S T : C} (f : S ⟶ T) (g : T ⟶ V),
      (R.obj.map f.op).hom ((R.obj.map g.op).hom (a : ↑(R.obj.obj (op V)))) =
        (R.obj.map (f ≫ g).op).hom (a : ↑(R.obj.obj (op V))) := by
    intro S T f g
    rw [op_comp, Functor.map_comp]
    rfl
  -- Restriction of the pure tensor along `φ` is the pure tensor at `φ ≫ p ≫ j`.
  have hpure_map : ∀ {S T : C} (φ : S ⟶ T) (p : T ⟶ V),
      (ConcreteCategory.hom
          (((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).1).val.map φ.op))
        (puref (p ≫ j)) = puref ((φ ≫ p) ≫ j) := by
    intro S T φ p
    have hmap := nFoldSheafTensorPower_pureTensor_map R E (k + 1) φ.op
      (fun _ => efun (p ≫ j))
    have hentry : ∀ _i : Fin (k + 1),
        (E.val.map φ.op).hom (efun (p ≫ j)) = efun ((φ ≫ p) ≫ j) := by
      intro _i
      have h1 := he_map φ (p ≫ j)
      have h2 := congrArg (fun t : S ⟶ W => efun t) (Category.assoc φ p j).symm
      exact h1.trans h2
    exact hmap.trans (congrArg
      ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).2 (op S))
      (funext hentry))
  -- The pure tensor at `p ≫ j` generates uniquely over `T`, by the slice frame.
  have hpure_unique : ∀ {T : C} (p : T ⟶ V)
      (m : ↑(((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).1).val.obj
        (op T))),
      ∃! r : ↑(R.obj.obj (op T)), r • puref (p ≫ j) = m := by
    intro T p m
    have h1 : isoPow.hom.val.app (op (Over.mk (p ≫ j)))
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
          (op (Over.mk (p ≫ j))))) = puref (p ≫ j) := hisoPow _
    have hhom_inv : ∀ x : (((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).1).over W).val.obj
        (op (Over.mk (p ≫ j))),
        (isoPow.hom.val.app (op (Over.mk (p ≫ j)))).hom
          (isoPow.inv.val.app (op (Over.mk (p ≫ j))) x) = x := by
      intro x
      have h : isoPow.inv ≫ isoPow.hom = 𝟙 _ := Iso.inv_hom_id isoPow
      have h2 := congrArg (fun f : _ ⟶ _ =>
        (f.val.app (op (Over.mk (p ≫ j)))).hom x) h
      exact h2
    have hinv_hom : ∀ y : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
        (op (Over.mk (p ≫ j)))),
        (isoPow.inv.val.app (op (Over.mk (p ≫ j)))).hom
          (isoPow.hom.val.app (op (Over.mk (p ≫ j))) y) = y := by
      intro y
      have h : isoPow.hom ≫ isoPow.inv = 𝟙 _ := Iso.hom_inv_id isoPow
      have h2 := congrArg (fun f : _ ⟶ _ =>
        (f.val.app (op (Over.mk (p ≫ j)))).hom y) h
      exact h2
    refine ⟨(show ↑(R.obj.obj (op T)) from
      isoPow.inv.val.app (op (Over.mk (p ≫ j))) m), ?_, ?_⟩
    · have hsm := (isoPow.hom.val.app (op (Over.mk (p ≫ j)))).hom.map_smul
        (show ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
          (op (Over.mk (p ≫ j))))
          from isoPow.inv.val.app (op (Over.mk (p ≫ j))) m)
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
          (op (Over.mk (p ≫ j)))))
      rw [h1] at hsm
      have hmul : (show ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk (p ≫ j))))
              from isoPow.inv.val.app (op (Over.mk (p ≫ j))) m) •
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk (p ≫ j))))) =
          (show ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk (p ≫ j))))
              from isoPow.inv.val.app (op (Over.mk (p ≫ j))) m) := by
        rw [smul_eq_mul, mul_one]
      have hcan : (isoPow.hom.val.app (op (Over.mk (p ≫ j)))).hom
          ((show ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk (p ≫ j))))
              from isoPow.inv.val.app (op (Over.mk (p ≫ j))) m) •
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk (p ≫ j)))))) = m :=
        (congrArg (isoPow.hom.val.app (op (Over.mk (p ≫ j)))).hom hmul).trans
          (hhom_inv m)
      exact hsm.symm.trans hcan
    · intro r hr
      have h2 := congrArg (fun z :
          (((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).1).over W).val.obj
            (op (Over.mk (p ≫ j))) =>
          isoPow.inv.val.app (op (Over.mk (p ≫ j))) z) hr
      rw [← h1] at h2
      have hsm := (isoPow.inv.val.app (op (Over.mk (p ≫ j)))).hom.map_smul
        (show ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
          (op (Over.mk (p ≫ j)))) from r)
        (isoPow.hom.val.app (op (Over.mk (p ≫ j)))
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
            (op (Over.mk (p ≫ j))))))
      rw [hinv_hom] at hsm
      exact (mul_one r).symm.trans (hsm.symm.trans h2)
  -- The pure tensor at `p ≫ j` is the powered scalar times the pure tensor at `q ≫ j`.
  have hpure_rel : ∀ {T : C} (p q : T ⟶ V),
      puref (p ≫ j) =
        ((c (p ≫ j) (q ≫ j) : ↑(R.obj.obj (op T))) ^ (k + 1)) • puref (q ≫ j) := by
    intro T p q
    have htuple : (fun _ : Fin (k + 1) => efun (p ≫ j)) =
        (fun _ => (c (p ≫ j) (q ≫ j) : ↑(R.obj.obj (op T))) • efun (q ≫ j)) :=
      funext fun _ => he_f (p ≫ j) (q ≫ j)
    calc puref (p ≫ j) =
          (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).2 (op T)
            (fun _ => (c (p ≫ j) (q ≫ j) : ↑(R.obj.obj (op T))) • efun (q ≫ j)) :=
        congrArg ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).2 (op T))
          htuple
      _ = ((c (p ≫ j) (q ≫ j) : ↑(R.obj.obj (op T))) ^ (k + 1)) • puref (q ≫ j) :=
        nFoldSheafTensorPower_pureTensor_smul R E (k + 1)
          (c (p ≫ j) (q ≫ j) : ↑(R.obj.obj (op T))) (fun _ => efun (q ≫ j))
  -- Naturality of `s(p) = p* a • puref (p ≫ j)`.
  have hnat_s : ∀ {S T : C} (φ : S ⟶ T) (f : T ⟶ V),
      (ConcreteCategory.hom
          (((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).1).val.map φ.op))
        (((R.obj.map f.op).hom (a : ↑(R.obj.obj (op V)))) • puref (f ≫ j)) =
      ((R.obj.map (φ ≫ f).op).hom (a : ↑(R.obj.obj (op V)))) • puref ((φ ≫ f) ≫ j) := by
    intro S T φ f
    rw [sheafOfModules_map_smul]
    have hscalar_res : (ConcreteCategory.hom
        ((TauCeti.SheafOfModules.ringCatSheaf R).obj.map φ.op))
        ((R.obj.map f.op).hom (a : ↑(R.obj.obj (op V)))) =
        (R.obj.map (φ ≫ f).op).hom (a : ↑(R.obj.obj (op V))) := hres_a φ f
    rw [hscalar_res, hpure_map φ f]
    exact Eq.refl _
  -- Independence of `s(p)` from `p`, by the powered scalar equation.
  have hindep_s : ∀ {T : C} (p q : T ⟶ V),
      ((R.obj.map p.op).hom (a : ↑(R.obj.obj (op V)))) • puref (p ≫ j) =
      ((R.obj.map q.op).hom (a : ↑(R.obj.obj (op V)))) • puref (q ≫ j) := by
    intro T p q
    calc ((R.obj.map p.op).hom (a : ↑(R.obj.obj (op V)))) • puref (p ≫ j) =
          (((R.obj.map p.op).hom (a : ↑(R.obj.obj (op V)))) *
            ((c (p ≫ j) (q ≫ j) : ↑(R.obj.obj (op T))) ^ (k + 1))) • puref (q ≫ j) := by
          rw [hpure_rel p q, mul_smul]
      _ = ((R.obj.map q.op).hom (a : ↑(R.obj.obj (op V)))) • puref (q ≫ j) := by
          rw [← hscalar p q]
  -- Unique generation by `s(p)`, by scaling the pure-tensor uniqueness by the unit `p* a`.
  have huniq_s : ∀ {T : C} (p : T ⟶ V)
      (m : ↑(((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).1).val.obj
        (op T))),
      ∃! r : ↑(R.obj.obj (op T)),
        r • (((R.obj.map p.op).hom (a : ↑(R.obj.obj (op V)))) • puref (p ≫ j)) = m := by
    intro T p m
    obtain ⟨r0, hr0, huniq0⟩ := hpure_unique p m
    set ua : (↑(R.obj.obj (op T)))ˣ := Units.map (R.obj.map p.op).hom a with hua
    have hus : (ua : ↑(R.obj.obj (op T))) =
        (R.obj.map p.op).hom (a : ↑(R.obj.obj (op V))) := by
      simp [hua]
    let uinv : ↑(R.obj.obj (op T)) :=
      ((ua⁻¹ : (↑(R.obj.obj (op T)))ˣ) : ↑(R.obj.obj (op T)))
    have h1u : uinv * (ua : ↑(R.obj.obj (op T))) = 1 :=
      Units.inv_mul ua
    have hmulu : (ua : ↑(R.obj.obj (op T))) * uinv = 1 :=
      Units.mul_inv ua
    refine ⟨r0 * uinv, ?_, ?_⟩
    · change (r0 * uinv) •
        (((R.obj.map p.op).hom (a : ↑(R.obj.obj (op V)))) • puref (p ≫ j)) = m
      rw [← hus, ← mul_smul, mul_assoc, h1u, mul_one]
      exact hr0
    · intro r hr
      rw [← hus, ← mul_smul] at hr
      have hr0eq : r * (ua : ↑(R.obj.obj (op T))) = r0 := huniq0 _ hr
      calc r = (r * (ua : ↑(R.obj.obj (op T)))) * uinv := by
            rw [mul_assoc, hmulu, mul_one]
        _ = r0 * uinv := by rw [hr0eq]
  exact pushforwardIsoOfChartGeneratorFamily
    ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (k + 1)).1) V
    (fun {T : C} (p : T ⟶ V) =>
      ((R.obj.map p.op).hom (a : ↑(R.obj.obj (op V)))) • puref (p ≫ j))
    hnat_s hindep_s huniq_s hcover

end HodgeAtoms.Stack
