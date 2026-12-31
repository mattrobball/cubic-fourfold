module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.field_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.ratfunc_frame_weight
import TauCeti.FieldTheory.RatFunc.Map
import TauCeti.FieldTheory.RatFunc.Mobius

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Q : StackInGroupoids.{u}}

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "fib" K:max => Q.toSchPseudofunctor.obj (LocallyDiscrete.mk (op (pt K)))
local notation "tot" => Q.toSchPseudofunctor.CoGrothendieck
local notation "ringQ" => TauCeti.SheafOfModules.ringCatSheaf
  (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)

/-- A translated frame separated by a line coordinate determines a nonzero
vector whose transition multiplier is an integral power of that coordinate. -/
theorem orbit_frame_leading_weight (P L : StackFiniteLocallyFreeModule Q)
    (hP : ∀ (x : tot) (t : x.base), (P.pullback x).rank t = 1)
    {K : Type u} [Field K] {x : fib K} {y : fib (RatFunc K)}
    (δ : (⟨pt (RatFunc K), y⟩ : tot) ⟶ ⟨pt K, x⟩)
    (hδ : δ.base = Spec.map (CommRingCat.ofHom (RatFunc.C : K →+* RatFunc K)))
    (s : P.carrier.val.obj (op (⟨pt K, x⟩ : tot)))
    (s' : P.carrier.val.obj (op (⟨pt (RatFunc K), y⟩ : tot)))
    (v : L.carrier.val.obj (op (⟨pt K, x⟩ : tot)))
    (v' : L.carrier.val.obj (op (⟨pt (RatFunc K), y⟩ : tot)))
    (hs' : s' ≠ 0)
    (hv : v' = specSectionScalar (Q := Q) y RatFunc.X • L.carrier.val.map δ.op v)
    (hn : ∀ (F : Type u) [Field F] (z : fib F) (p : (⟨pt F, z⟩ : tot) ⟶ ⟨pt K, x⟩),
      P.carrier.val.map p.op s ≠ 0)
    (he : ∀ (F : Type u) [Field F] (z : fib F)
      (p q : (⟨pt F, z⟩ : tot) ⟶ ⟨pt (RatFunc K), y⟩),
      L.carrier.val.map p.op v' = L.carrier.val.map q.op v' →
        P.carrier.val.map p.op s' = P.carrier.val.map q.op s') :
    ∃ (a : ℤ) (b : P.carrier.val.obj (op (⟨pt K, x⟩ : tot))), b ≠ 0 ∧
      ∀ (F : Type u) [Field F] (z : fib F) (f g : (⟨pt F, z⟩ : tot) ⟶ ⟨pt K, x⟩)
        (t : ((ringQ).obj.obj (op (⟨pt F, z⟩ : tot)))ˣ),
        L.carrier.val.map g.op v = t.val • L.carrier.val.map f.op v →
        P.carrier.val.map g.op b = (t ^ a).val • P.carrier.val.map f.op b := by
  obtain ⟨c,hc⟩ := stackLine_field_smul_surjective P y (hP _) _ (hn _ y δ) s'
  obtain ⟨b,rfl⟩ := (specSectionScalar (Q := Q) y).surjective c
  dsimp only at hc
  change specSectionScalar (Q := Q) y b • P.carrier.val.map δ.op s = s' at hc
  have hb : b ≠ 0 := by
    intro h
    apply hs'
    rw [← hc,h,map_zero,zero_smul]
    rfl
  have hlead := (ratFunc_frame_ratio_weight b hb (RingHom.id K) (RingHom.id K) 1 1
    one_ne_zero (RingHom.id _) (RingHom.id _) (fun _ => rfl) (by simp)
    (fun _ => rfl) rfl (by simp)).1
  refine ⟨b.intDegree, specSectionScalar (Q := Q) x (ratFuncLeadCoeff b) • s, ?_, ?_⟩
  · intro hz
    apply hlead
    apply specSectionScalar_smul_injective P s ?_
    · dsimp only
      rw [hz, map_zero, zero_smul]
    · intro hs
      exact hn K x (𝟙 _) ((ConcreteCategory.congr_hom
        (P.carrier.val.presheaf.map_id (op (⟨pt K,x⟩ : tot))) s).trans hs)
  intro F _ z f g t ht
  obtain ⟨l,hl⟩ := Spec.map_surjective f.base
  obtain ⟨r,hr⟩ := Spec.map_surjective g.base
  have emb (m : K →+* F) : ∃ i : RatFunc K →+* RatFunc F,
      (∀ c, i (RatFunc.C c) = RatFunc.C (m c)) ∧ i RatFunc.X = RatFunc.X := by
    let := m.toAlgebra
    exact ⟨TauCeti.ratFuncMapRingHom K F, TauCeti.ratFuncMapRingHom_C K F,
      TauCeti.ratFuncMapRingHom_X K F⟩
  obtain ⟨i,hi,hix⟩ := emb l.hom
  obtain ⟨j,hj,hjx⟩ := emb r.hom
  let e := specSectionScalar (Q := Q) z
  let T := Units.map e.symm.toMonoidHom t
  have hT : e T.val = t.val := e.apply_symm_apply _
  let I := (TauCeti.RatFunc.rescale T).toRingEquiv.toRingHom.comp i
  have hI : ∀ c, I (RatFunc.C c) = RatFunc.C (l.hom c) := by
    intro c
    change TauCeti.RatFunc.rescale T (i _) = _
    rw [hi,TauCeti.RatFunc.rescale_C]
  have hIx : I RatFunc.X = RatFunc.C T.val * RatFunc.X := by
    change TauCeti.RatFunc.rescale T (i _) = _
    rw [hix,TauCeti.RatFunc.rescale_X]
  obtain ⟨a,ha⟩ := stackLine_field_smul_surjective P z (hP _) _ (hn _ z f)
    (P.carrier.val.map g.op s)
  obtain ⟨u,rfl⟩ := e.surjective a
  have hratio := orbit_frame_overlap P L f g δ l.hom r.hom hl.symm hr.symm hδ
    I j hI hj T.val u hIx hjx s s' v v' b hc.symm hv ha.symm
    (ht.trans (congrArg (fun c => c • L.carrier.val.map f.op v) hT.symm)) (hn _) (he _)
  have hw := (ratFunc_frame_ratio_weight b hb l.hom r.hom T.val u T.ne_zero
    I j hI hIx hj hjx hratio).2
  have hp : e (T ^ b.intDegree).val = (t ^ b.intDegree).val := by
    dsimp only [T]
    rw [← map_zpow]
    exact e.apply_symm_apply _
  dsimp only at ha
  change specSectionScalar (Q := Q) z u • P.carrier.val.map f.op s = _ at ha
  rw [specSectionScalar_map P g r.hom hr.symm, specSectionScalar_map P f l.hom hl.symm,
    ← ha, ← hp]
  let w : P.carrier.val.obj (op (⟨pt F,z⟩ : tot)) := P.carrier.val.map f.op s
  change e (r.hom (ratFuncLeadCoeff b)) • e u • w =
    e (T ^ b.intDegree).val • e (l.hom (ratFuncLeadCoeff b)) • w
  rw [← mul_smul, ← mul_smul]
  have hsc : e (r.hom (ratFuncLeadCoeff b)) * e u =
      e (T ^ b.intDegree).val * e (l.hom (ratFuncLeadCoeff b)) := by
    rw [← map_mul, ← map_mul, ← hw, mul_comm, Units.val_zpow_eq_zpow_val]
  exact congrArg (fun c => c • w) hsc
end HodgeAtoms.Stack
