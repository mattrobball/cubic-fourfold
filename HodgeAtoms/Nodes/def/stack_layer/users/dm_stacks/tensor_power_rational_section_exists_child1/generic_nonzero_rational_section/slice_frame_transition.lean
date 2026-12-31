module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.nfold_pure_tensor_frame_over

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u

/-- Transition units of a slice frame: for two arrows `p q : T ⟶ W`, the value at `1`
of the frame over `p` is a unit scalar multiple of the value at `1` over `q`, the units
are natural in `T`, satisfy the cocycle identity, and reversing the pair inverts the unit. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.slice_frame_transition"]
theorem sliceFrame_transitionUnit
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{u})
    (E : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) (W : C)
    (frame : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf (R.over W)) ≅
      E.over W) :
    ∃ c : ∀ {T : C} (p q : T ⟶ W), (↑(R.obj.obj (op T)))ˣ,
      (∀ {T : C} (p q : T ⟶ W),
        (show E.val.obj (op T) from
          frame.hom.val.app (op (Over.mk p))
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk p))))) =
          (c p q : ↑(R.obj.obj (op T))) •
            (show E.val.obj (op T) from
              frame.hom.val.app (op (Over.mk q))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk q)))))) ∧
      (∀ {S T : C} (f : S ⟶ T) (p q : T ⟶ W),
        Units.map (R.obj.map f.op).hom (c p q) = c (f ≫ p) (f ≫ q)) ∧
      (∀ {T : C} (p q r : T ⟶ W), c p q * c q r = c p r) ∧
      (∀ {T : C} (p : T ⟶ W), c p p = 1) ∧
      (∀ {T : C} (p q : T ⟶ W), c q p = (c p q)⁻¹) := by
  -- The inverse frame over `p` sends a scalar multiple of the frame section at `p`
  -- back to that scalar.
  have hinv_smul : ∀ {T : C} (p : T ⟶ W) (a : ↑(R.obj.obj (op T))),
      (show ↑(R.obj.obj (op T)) from
        frame.inv.val.app (op (Over.mk p))
          (show (E.over W).val.obj (op (Over.mk p)) from
            a • (show E.val.obj (op T) from
              frame.hom.val.app (op (Over.mk p))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk p))))))) = a := by
    intro T p a
    have hsm := (frame.inv.val.app (op (Over.mk p))).hom.map_smul
      (a : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
        (op (Over.mk p))))
      (frame.hom.val.app (op (Over.mk p))
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
          (op (Over.mk p)))))
    have hinv1 : (frame.inv.val.app (op (Over.mk p))).hom
        (frame.hom.val.app (op (Over.mk p))
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
            (op (Over.mk p))))) =
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
          (op (Over.mk p)))) :=
      congr($(frame.hom_inv_id).val.app (op (Over.mk p))
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
          (op (Over.mk p)))))
    rw [hinv1] at hsm
    exact hsm.trans (mul_one a)
  -- The frame section at `p` is the scalar `inv_q(e(p))` times the frame section at `q`.
  have heq : ∀ {T : C} (p q : T ⟶ W),
      (show E.val.obj (op T) from
        frame.hom.val.app (op (Over.mk p))
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
            (op (Over.mk p))))) =
        (show ↑(R.obj.obj (op T)) from
          frame.inv.val.app (op (Over.mk q))
            (show (E.over W).val.obj (op (Over.mk q)) from
              frame.hom.val.app (op (Over.mk p))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk p)))))) •
          (show E.val.obj (op T) from
            frame.hom.val.app (op (Over.mk q))
              (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                (op (Over.mk q))))) := by
    intro T p q
    have h2 : frame.hom.val.app (op (Over.mk q))
        (frame.inv.val.app (op (Over.mk q))
          (show (E.over W).val.obj (op (Over.mk q)) from
            frame.hom.val.app (op (Over.mk p))
              (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                (op (Over.mk p)))))) =
        (show (E.over W).val.obj (op (Over.mk q)) from
          frame.hom.val.app (op (Over.mk p))
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk p))))) :=
      congr($(frame.inv_hom_id).val.app (op (Over.mk q))
        (show (E.over W).val.obj (op (Over.mk q)) from
          frame.hom.val.app (op (Over.mk p))
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk p))))))
    have h3 := (frame.hom.val.app (op (Over.mk q))).hom.map_smul
      (frame.inv.val.app (op (Over.mk q))
        (show (E.over W).val.obj (op (Over.mk q)) from
          frame.hom.val.app (op (Over.mk p))
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk p))))))
      (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
        (op (Over.mk q))))
    change frame.hom.val.app (op (Over.mk q))
        ((show ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
            (op (Over.mk q))) from
          frame.inv.val.app (op (Over.mk q))
            (show (E.over W).val.obj (op (Over.mk q)) from
              frame.hom.val.app (op (Over.mk p))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk p)))))) *
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
            (op (Over.mk q))))) =
      (show ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
          (op (Over.mk q))) from
        frame.inv.val.app (op (Over.mk q))
          (show (E.over W).val.obj (op (Over.mk q)) from
            frame.hom.val.app (op (Over.mk p))
              (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                (op (Over.mk p)))))) •
        frame.hom.val.app (op (Over.mk q))
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
            (op (Over.mk q)))) at h3
    rw [mul_one] at h3
    exact h2.symm.trans h3
  -- The scalar coefficient of a frame section is unique.
  have huniq : ∀ {T : C} (p : T ⟶ W) (a b : ↑(R.obj.obj (op T))),
      a • (show E.val.obj (op T) from
          frame.hom.val.app (op (Over.mk p))
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk p))))) =
        b • (show E.val.obj (op T) from
          frame.hom.val.app (op (Over.mk p))
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk p))))) → a = b := by
    intro T p a b h
    have h2 := congrArg (fun x : E.val.obj (op T) =>
      (show ↑(R.obj.obj (op T)) from
        frame.inv.val.app (op (Over.mk p))
          (show (E.over W).val.obj (op (Over.mk p)) from x))) h
    change (show ↑(R.obj.obj (op T)) from
        frame.inv.val.app (op (Over.mk p))
          (show (E.over W).val.obj (op (Over.mk p)) from
            a • (show E.val.obj (op T) from
              frame.hom.val.app (op (Over.mk p))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk p))))))) =
      (show ↑(R.obj.obj (op T)) from
        frame.inv.val.app (op (Over.mk p))
          (show (E.over W).val.obj (op (Over.mk p)) from
            b • (show E.val.obj (op T) from
              frame.hom.val.app (op (Over.mk p))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk p))))))) at h2
    rw [hinv_smul p a, hinv_smul p b] at h2
    exact h2
  -- Restriction along `f` sends the frame section at `p` to the frame section at `f ≫ p`.
  have he_map : ∀ {S T : C} (f : S ⟶ T) (p : T ⟶ W),
      E.val.map f.op (show E.val.obj (op T) from
        frame.hom.val.app (op (Over.mk p))
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
            (op (Over.mk p))))) =
        (show E.val.obj (op S) from
          frame.hom.val.app (op (Over.mk (f ≫ p)))
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk (f ≫ p)))))) := by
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
  -- The transported scalar equation over `S`.
  have hnat_smul : ∀ {S T : C} (f : S ⟶ T) (p q : T ⟶ W),
      ((R.obj.map f.op).hom (show ↑(R.obj.obj (op T)) from
          frame.inv.val.app (op (Over.mk q))
            (show (E.over W).val.obj (op (Over.mk q)) from
              frame.hom.val.app (op (Over.mk p))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk p))))))) •
        (show E.val.obj (op S) from
          frame.hom.val.app (op (Over.mk (f ≫ q)))
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
              (op (Over.mk (f ≫ q)))))) =
      (show E.val.obj (op S) from
        frame.hom.val.app (op (Over.mk (f ≫ p)))
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
            (op (Over.mk (f ≫ p)))))) := by
    intro S T f p q
    rw [← he_map f q, ← he_map f p]
    exact (PresheafOfModules.map_smul (R := (TauCeti.SheafOfModules.ringCatSheaf R).obj)
      (M := E.val) f.op _ _).symm.trans
      (congrArg (fun x : E.val.obj (op T) => E.val.map f.op x) (heq p q)).symm
  -- The two coefficients are inverse: their product is `1` by uniqueness.
  have hmul1 : ∀ {T : C} (p q : T ⟶ W),
      (show ↑(R.obj.obj (op T)) from
          frame.inv.val.app (op (Over.mk q))
            (show (E.over W).val.obj (op (Over.mk q)) from
              frame.hom.val.app (op (Over.mk p))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk p)))))) *
        (show ↑(R.obj.obj (op T)) from
          frame.inv.val.app (op (Over.mk p))
            (show (E.over W).val.obj (op (Over.mk p)) from
              frame.hom.val.app (op (Over.mk q))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk q)))))) = 1 := by
    intro T p q
    apply huniq p
    rw [mul_smul, ← heq q p, ← heq p q]
    exact (one_smul _ _).symm
  have hmul2 : ∀ {T : C} (p q : T ⟶ W),
      (show ↑(R.obj.obj (op T)) from
          frame.inv.val.app (op (Over.mk p))
            (show (E.over W).val.obj (op (Over.mk p)) from
              frame.hom.val.app (op (Over.mk q))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk q)))))) *
        (show ↑(R.obj.obj (op T)) from
          frame.inv.val.app (op (Over.mk q))
            (show (E.over W).val.obj (op (Over.mk q)) from
              frame.hom.val.app (op (Over.mk p))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk p)))))) = 1 := by
    intro T p q
    rw [mul_comm]
    exact hmul1 p q
  refine ⟨fun {T} p q => ⟨_, _, hmul1 p q, hmul2 p q⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro T p q
    exact heq p q
  · intro S T f p q
    apply Units.ext
    change (R.obj.map f.op).hom (show ↑(R.obj.obj (op T)) from
        frame.inv.val.app (op (Over.mk q))
          (show (E.over W).val.obj (op (Over.mk q)) from
            frame.hom.val.app (op (Over.mk p))
              (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                (op (Over.mk p)))))) =
      (show ↑(R.obj.obj (op S)) from
        frame.inv.val.app (op (Over.mk (f ≫ q)))
          (show (E.over W).val.obj (op (Over.mk (f ≫ q))) from
            frame.hom.val.app (op (Over.mk (f ≫ p)))
              (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                (op (Over.mk (f ≫ p)))))))
    apply huniq (f ≫ q)
    exact (hnat_smul f p q).trans (heq (f ≫ p) (f ≫ q))
  · intro T p q r
    apply Units.ext
    change (show ↑(R.obj.obj (op T)) from
          frame.inv.val.app (op (Over.mk q))
            (show (E.over W).val.obj (op (Over.mk q)) from
              frame.hom.val.app (op (Over.mk p))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk p)))))) *
        (show ↑(R.obj.obj (op T)) from
          frame.inv.val.app (op (Over.mk r))
            (show (E.over W).val.obj (op (Over.mk r)) from
              frame.hom.val.app (op (Over.mk q))
                (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                  (op (Over.mk q)))))) =
      (show ↑(R.obj.obj (op T)) from
        frame.inv.val.app (op (Over.mk r))
          (show (E.over W).val.obj (op (Over.mk r)) from
            frame.hom.val.app (op (Over.mk p))
              (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                (op (Over.mk p))))))
    apply huniq r
    rw [mul_smul, ← heq q r, ← heq p q]
    exact heq p r
  · intro T p
    apply Units.ext
    change (show ↑(R.obj.obj (op T)) from
        frame.inv.val.app (op (Over.mk p))
          (show (E.over W).val.obj (op (Over.mk p)) from
            frame.hom.val.app (op (Over.mk p))
              (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj
                (op (Over.mk p)))))) = 1
    apply huniq p
    exact (heq p p).symm.trans (one_smul _ _).symm
  · intro T p q
    apply Units.ext
    rfl

end HodgeAtoms.Stack
