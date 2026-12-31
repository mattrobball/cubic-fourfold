module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiIsoOfLocalSections

public section
open CategoryTheory Opposite HomologicalComplex CochainComplex CochainComplex.mappingCone
namespace HodgeAtoms.Stack
universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B X Y Z : CochainComplex (SheafOfModules.{w} R) ℤ}

/-- A section lifting a relation and the negative of the relation form
a cycle of the mapping cone. -/
theorem coneRelation_cycle (v : A ⟶ B) (V : C)
    (x : (A.X 0).val.obj (op V)) (y : (B.X (-1)).val.obj (op V))
    (hx : (A.d 0 1).val.app (op V) x = 0)
    (hy : (B.d (-1) 0).val.app (op V) y = (v.f 0).val.app (op V) x) :
    ∃ z : ((mappingCone v).cycles (-1)).val.obj (op V),
      ((mappingCone v).iCycles (-1)).val.app (op V) z =
        ((inr v).f (-1)).val.app (op V) y - ((inl v).v 0 (-1) rfl).val.app (op V) x := by
  apply Stacks.SheafOfModules.exists_iCycles_section _ (-1) 0 (by decide)
  let D := ((mappingCone v).d (-1) 0).val.app (op V)
  let l := ((inl v).v 0 (-1) rfl).val.app (op V)
  let r := ((inr v).f (-1)).val.app (op V)
  refine (map_sub D.hom (r y) (l x)).trans (sub_eq_zero.mpr ?_)
  have hr := congrArg (fun f => f.val.app (op V) y) ((inr v).comm (-1) 0)
  have hl := congrArg (fun f => f.val.app (op V) x) (inl_v_d v 0 (-1) 1 rfl (by decide))
  refine hr.trans ((congrArg (((inr v).f 0).val.app (op V)) hy).trans (Eq.trans ?_ hl.symm))
  change _ = _ - ((inl v).v 1 0 (by decide)).val.app (op V) ((A.d 0 1).val.app (op V) x)
  rw [hx, map_zero]
  exact (sub_zero (((inr v).f 0).val.app (op V) ((v.f 0).val.app (op V) x))).symm

/-- The two maps of the common resolution send a lifted relation to the
class of the middle lift and to the positive shifted relation, provided
the homotopy accounts for the middle lift modulo boundaries. -/
theorem coneRelation_class (v : A ⟶ B) (u : X ⟶ Y)
    (q : mappingCone v ⟶ Z) (t : mappingCone v ⟶ mappingCone (-u))
    (a : A.X 0 ⟶ X.X 0) (b : B ⟶ Y) (c : B ⟶ Z) (h : A.X 0 ⟶ Y.X (-1))
    (ql : (inl v).v 0 (-1) rfl ≫ q.f (-1) = 0)
    (qr : (inr v).f (-1) ≫ q.f (-1) = c.f (-1))
    (tl : (inl v).v 0 (-1) rfl ≫ t.f (-1) =
      -(a ≫ (inl (-u)).v 0 (-1) rfl) + h ≫ (inr (-u)).f (-1))
    (tr : (inr v).f (-1) ≫ t.f (-1) = b.f (-1) ≫ (inr (-u)).f (-1))
    (V : C) (x : (A.X 0).val.obj (op V)) (y : (B.X (-1)).val.obj (op V))
    (hx : (A.d 0 1).val.app (op V) x = 0)
    (hy : (B.d (-1) 0).val.app (op V) y = (v.f 0).val.app (op V) x)
    (hc : (Y.pOpcycles (-1)).val.app (op V) (h.val.app (op V) x) =
      (Y.pOpcycles (-1)).val.app (op V) ((b.f (-1)).val.app (op V) y)) :
    let T := mappingCone (-u)
    ∃ w : ((mappingCone v).homology (-1)).val.obj (op V),
      (homologyMap q (-1) ≫ Z.homologyι (-1)).val.app (op V) w =
        (c.f (-1) ≫ Z.pOpcycles (-1)).val.app (op V) y ∧
      (homologyMap t (-1) ≫ T.homologyι (-1)).val.app (op V) w =
        (a ≫ (inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1)).val.app (op V) x := by
  intro T
  obtain ⟨z, hz⟩ := coneRelation_cycle v V x y hx hy
  let W := mappingCone v
  refine ⟨(W.homologyπ (-1)).val.app (op V) z, ?_⟩
  have hv {L : CochainComplex (SheafOfModules.{w} R) ℤ} (m : W ⟶ L) :
      (homologyMap m (-1) ≫ L.homologyι (-1)).val.app (op V)
          ((W.homologyπ (-1)).val.app (op V) z) =
        (((inr v).f (-1) ≫ m.f (-1)) ≫ L.pOpcycles (-1)).val.app (op V) y -
        (((inl v).v 0 (-1) rfl ≫ m.f (-1)) ≫ L.pOpcycles (-1)).val.app (op V) x := by
    have eq : W.homologyπ (-1) ≫ homologyMap m (-1) ≫ L.homologyι (-1) =
        W.iCycles (-1) ≫ m.f (-1) ≫ L.pOpcycles (-1) := by
      rw [homologyι_naturality, ← Category.assoc, homology_π_ι, Category.assoc, p_opcyclesMap]
    let d := (m.f (-1) ≫ L.pOpcycles (-1)).val.app (op V)
    refine (congrArg (fun p => p.val.app (op V) z) eq).trans ((congrArg d hz).trans ?_)
    exact map_sub d.hom _ _
  constructor
  · rw [hv, ql, qr, Limits.zero_comp]
    exact sub_zero _
  · rw [hv, tl, tr, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, Category.assoc, Category.assoc,
      ← p_opcyclesMap]
    let m := (opcyclesMap (inr (-u)) (-1)).val.app (op V)
    let p := (a ≫ (inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1)).val.app (op V) x
    let r := (Y.pOpcycles (-1)).val.app (op V)
    change m (r ((b.f (-1)).val.app (op V) y)) - (-p + m (r (h.val.app (op V) x))) = p
    rw [hc]
    abel
end HodgeAtoms.Stack
