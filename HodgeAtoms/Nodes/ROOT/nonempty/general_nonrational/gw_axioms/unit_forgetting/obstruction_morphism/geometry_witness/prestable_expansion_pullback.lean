module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.pullback_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pull an expansion back to a chart and identify the old pointed curve with
the chart's chosen model. The resulting stable map is the transported contraction. -/
theorem prestableExpansion_pullback {S T : Scheme.{u}} {n : ℕ}
    (Q : PointedPrestableFamily S n) (δ : S ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 S)
    (F : PrestableMap Q.toBase (n + 1)) (hF : GenusZero F.curve.toBase)
    (sF : F.IsStableMap) (h0 : F.curve.marking 0 ≫ F.map = δ)
    (hs : ∀ j : Fin n, F.curve.marking j.succ ≫ F.map = Q.marking j)
    (hc : IsForgottenMarkFiberContraction F
      (⟨Q, 𝟙 _, Category.id_comp _⟩ : PrestableMap Q.toBase n) 0 F.map F.w)
    (g : T ⟶ S) (R : PointedPrestableFamily T n)
    (b : pullback Q.toBase g ≅ R.total)
    (hb : b.hom ≫ R.toBase = pullback.snd Q.toBase g)
    (hm : ∀ j, (Q.pullback g).marking j ≫ b.hom = R.marking j) :
    let A := (F.pullback g).postcomp b.hom hb
    let d : T ⟶ pullback Q.toBase g := pullback.lift (g ≫ δ) (𝟙 _)
      (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
    GenusZero A.curve.toBase ∧ A.IsStableMap ∧
      A.map ≫ b.inv ≫ pullback.fst Q.toBase g = pullback.fst F.curve.toBase g ≫ F.map ∧
      A.curve.marking 0 ≫ A.map = d ≫ b.hom ∧
      (∀ j : Fin n, A.curve.marking j.succ ≫ A.map = R.marking j) ∧
      IsForgottenMarkFiberContraction A
        (⟨R, 𝟙 _, Category.id_comp _⟩ : PrestableMap R.toBase n) 0 A.map A.w := by
  intro A d
  let G : PrestableMap Q.toBase n := ⟨Q, 𝟙 _, Category.id_comp _⟩
  let B := (G.pullback g).postcomp b.hom hb
  let c := pullback.map F.curve.toBase g Q.toBase g F.map (𝟙 T) (𝟙 S)
    (by rw [Category.comp_id, F.w]) (by simp)
  have he : c = (F.pullback g).map := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (F.pullback_map_fst g).symm
    · exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).trans (F.pullback g).w.symm
  have hw : c ≫ B.curve.toBase = A.curve.toBase := by
    rw [he]
    exact (F.pullback g).w
  have hf : IsForgottenMarkFiberContraction A B 0 c hw :=
    isForgottenMarkFiberContraction_pullback_postcomp (F := F) (G := G)
      0 hc g b.hom hb (hρg := hw)
  have hmc : A.curve.marking 0 ≫ c = d ∧
      ∀ j : Fin n, A.curve.marking j.succ ≫ c = (Q.pullback g).marking j :=
    pullbackMarking_comp_pullbackMap F.curve Q g F.w hδ (forgotten := 0)
      (remaining := Fin.succ) h0 hs
  have hf' : IsForgottenMarkFiberContraction A B 0 (F.pullback g).map (F.pullback g).w := by
    clear_value c
    subst he
    exact hf
  refine ⟨GenusZero.of_isPullback (IsPullback.of_hasPullback F.curve.toBase g) hF,
    (PrestableMap.isStableMap_postcomp_iff _ b.hom hb).mpr (sF.pullback g), ?_, ?_, ?_, ?_⟩
  · change ((F.pullback g).map ≫ b.hom) ≫ b.inv ≫ pullback.fst Q.toBase g = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact F.pullback_map_fst g
  · have h := hmc.1
    rw [he] at h
    exact (Category.assoc (A.curve.marking 0) (F.pullback g).map b.hom).symm.trans
      (congrArg (· ≫ b.hom) h)
  · intro j
    have h := hmc.2 j
    rw [he] at h
    exact (Category.assoc (A.curve.marking j.succ) (F.pullback g).map b.hom).symm.trans
      ((congrArg (· ≫ b.hom) h).trans (hm j))
  · let b₀ : B.curve.total ≅ R.total := b
    exact isForgottenMarkFiberContraction_postcomp_iso (F := A) (G := B)
      (G' := (⟨R, 𝟙 _, Category.id_comp _⟩ : PrestableMap R.toBase n))
      0 b₀.hom hb hf' (hρ' := A.w)

end HodgeAtoms.Stack
