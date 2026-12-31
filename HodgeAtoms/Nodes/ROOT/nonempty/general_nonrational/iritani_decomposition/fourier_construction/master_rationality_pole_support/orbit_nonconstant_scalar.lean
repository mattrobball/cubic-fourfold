module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.field_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.ratfunc_nonconstant_overlap_weight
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

/-- A nonconstant coordinate on the orbit, invariant on overlaps that preserve
the translated character frame, makes a positive power of the transition scalar
a quotient of two images of a single coefficient. -/
theorem orbit_nonconstant_scalar (L : StackFiniteLocallyFreeModule Q)
    {K : Type u} [Field K] {x : fib K} {y : fib (RatFunc K)}
    (δ : (⟨pt (RatFunc K), y⟩ : tot) ⟶ ⟨pt K, x⟩)
    (hδ : δ.base = Spec.map (CommRingCat.ofHom (RatFunc.C : K →+* RatFunc K)))
    (v : L.carrier.val.obj (op (⟨pt K, x⟩ : tot)))
    (v' : L.carrier.val.obj (op (⟨pt (RatFunc K), y⟩ : tot)))
    (hv : v' = specSectionScalar (Q := Q) y RatFunc.X • L.carrier.val.map δ.op v)
    (hn : ∀ (F : Type u) [Field F] (z : fib F) (p : (⟨pt F, z⟩ : tot) ⟶ ⟨pt K, x⟩),
      L.carrier.val.map p.op v ≠ 0)
    (b : RatFunc K) (hb : ∀ c, b ≠ RatFunc.C c)
    (he : ∀ (F : Type u) [Field F] (z : fib F)
      (p q : (⟨pt F, z⟩ : tot) ⟶ ⟨pt (RatFunc K), y⟩),
      L.carrier.val.map p.op v' = L.carrier.val.map q.op v' →
        (ringQ).obj.map p.op (specSectionScalar (Q := Q) y b) =
          (ringQ).obj.map q.op (specSectionScalar (Q := Q) y b)) :
    ∃ (n : ℕ) (c : K), 0 < n ∧ c ≠ 0 ∧
      ∀ (F : Type u) [Field F] (z : fib F) (f g : (⟨pt F, z⟩ : tot) ⟶ ⟨pt K, x⟩)
        (t : ((ringQ).obj.obj (op (⟨pt F, z⟩ : tot)))ˣ),
        L.carrier.val.map g.op v = t.val • L.carrier.val.map f.op v →
        ∃ l r : K →+* F, ∃ T : Fˣ,
          f.base = Spec.map (CommRingCat.ofHom l) ∧ g.base = Spec.map (CommRingCat.ofHom r) ∧
          L.carrier.val.map g.op v = specSectionScalar (Q := Q) z T.val • L.carrier.val.map f.op v ∧
          l c * T.val ^ n = r c := by
  obtain ⟨n,c,hnpos,hc,hscale⟩ := ratFunc_nonconstant_overlap_weight.{u,u} b hb
  refine ⟨n,c,hnpos,hc,?_⟩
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
  have ht' := ht.trans (congrArg (fun c => c • L.carrier.val.map f.op v) hT.symm)
  refine ⟨l.hom, r.hom, T, hl.symm, hr.symm, ht', hscale F l.hom r.hom T.val T.ne_zero
    I j hI hIx hj hjx ?_⟩
  let s' := specSectionScalar (Q := Q) y b • v'
  have hs : s' = specSectionScalar (Q := Q) y (b * RatFunc.X) • L.carrier.val.map δ.op v := by
    unfold s'
    rw [map_mul, mul_smul, ← hv]
    rfl
  have hratio := orbit_frame_overlap L L f g δ l.hom r.hom hl.symm hr.symm hδ
    I j hI hj T.val T.val hIx hjx v s' v v' (b * RatFunc.X) hs hv ht' ht' (hn _) (by
      intro w p q h
      unfold s'
      rw [L.carrier.val.map_smul, L.carrier.val.map_smul, he _ w p q h, h]
      rfl)
  rw [map_mul, map_mul, hIx, hjx, mul_assoc (j b), mul_comm RatFunc.X] at hratio
  exact mul_right_cancel₀ (mul_ne_zero ((map_ne_zero RatFunc.C).mpr T.ne_zero) RatFunc.X_ne_zero) hratio

end HodgeAtoms.Stack
