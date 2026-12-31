module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_rigidity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.prestable_expansion_pullback

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On a common refinement of two charts, the expanded curves are uniquely
isomorphic over the common old curve, respecting all markings. -/
theorem prestableExpansion_overlap {S S' T : Scheme.{u}} {n : ℕ}
    (Q : PointedPrestableFamily S n) (δ : S ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 S)
    (F : PrestableMap Q.toBase (n + 1)) (hF : GenusZero F.curve.toBase)
    (sF : F.IsStableMap) (h0 : F.curve.marking 0 ≫ F.map = δ)
    (hs : ∀ j : Fin n, F.curve.marking j.succ ≫ F.map = Q.marking j)
    (hc : IsForgottenMarkFiberContraction F
      (⟨Q, 𝟙 _, Category.id_comp _⟩ : PrestableMap Q.toBase n) 0 F.map F.w)
    (Q' : PointedPrestableFamily S' n) (δ' : S' ⟶ Q'.total) (hδ' : δ' ≫ Q'.toBase = 𝟙 S')
    (F' : PrestableMap Q'.toBase (n + 1)) (hF' : GenusZero F'.curve.toBase)
    (sF' : F'.IsStableMap) (h0' : F'.curve.marking 0 ≫ F'.map = δ')
    (hs' : ∀ j : Fin n, F'.curve.marking j.succ ≫ F'.map = Q'.marking j)
    (hc' : IsForgottenMarkFiberContraction F'
      (⟨Q', 𝟙 _, Category.id_comp _⟩ : PrestableMap Q'.toBase n) 0 F'.map F'.w)
    (g : T ⟶ S) (g' : T ⟶ S') (R : PointedPrestableFamily T n) (hR : GenusZero R.toBase)
    (b : pullback Q.toBase g ≅ R.total)
    (hb : b.hom ≫ R.toBase = pullback.snd Q.toBase g)
    (hm : ∀ j, (Q.pullback g).marking j ≫ b.hom = R.marking j)
    (b' : pullback Q'.toBase g' ≅ R.total)
    (hb' : b'.hom ≫ R.toBase = pullback.snd Q'.toBase g')
    (hm' : ∀ j, (Q'.pullback g').marking j ≫ b'.hom = R.marking j)
    (hd : pullback.lift (g ≫ δ) (𝟙 T)
        (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ≫ b.hom =
      pullback.lift (g' ≫ δ') (𝟙 T)
        (by rw [Category.assoc, hδ', Category.comp_id, Category.id_comp]) ≫ b'.hom) :
    ∃! e : (F.curve.pullback g).total ≅ (F'.curve.pullback g').total,
      e.hom ≫ (F'.pullback g').map ≫ b'.hom = (F.pullback g).map ≫ b.hom ∧
      ∀ i, (F.curve.pullback g).marking i ≫ e.hom = (F'.curve.pullback g').marking i := by
  let A := (F.pullback g).postcomp b.hom hb
  let A' := (F'.pullback g').postcomp b'.hom hb'
  obtain ⟨ha, sa, -, za, ma, ca⟩ :=
    prestableExpansion_pullback Q δ hδ F hF sF h0 hs hc g R b hb hm
  obtain ⟨ha', sa', -, za', ma', ca'⟩ :=
    prestableExpansion_pullback Q' δ' hδ' F' hF' sF' h0' hs' hc' g' R b' hb' hm'
  have hz : A'.curve.marking 0 ≫ A'.map = A.curve.marking 0 ≫ A.map :=
    za'.trans (hd.symm.trans za.symm)
  have hzbase : (A.curve.marking 0 ≫ A.map) ≫ R.toBase = 𝟙 T := by
    rw [Category.assoc, A.w, A.curve.marking_comp_toBase]
  obtain ⟨e, he, -, hj, -⟩ := qstab2ExpansionUniqueness ca ca'
    (Category.comp_id A.map) (Category.comp_id A'.map) ma ma' _ hzbase rfl hz ha ha' hR sa sa'
  change ∃! e : A.curve.total ≅ A'.curve.total, e.hom ≫ A'.map = A.map ∧
    ∀ i, A.curve.marking i ≫ e.hom = A'.curve.marking i
  refine ⟨e, ⟨he, hj⟩, ?_⟩
  rintro a ⟨h, m⟩
  have hu : a.hom ≫ e.inv = 𝟙 _ := by
    refine hom_eq_id_of_isForgottenMarkFiberContraction ca ha hR (a ≪≫ e.symm) ?_ ?_
    · change (a.hom ≫ e.inv) ≫ A.map = A.map
      rw [Category.assoc, (Iso.inv_comp_eq e).mpr he.symm, h]
    · intro i
      change A.curve.marking i ≫ a.hom ≫ e.inv = A.curve.marking i
      rw [← Category.assoc, m i]
      exact ((Iso.eq_comp_inv e).mpr (hj i)).symm
  apply Iso.ext
  exact ((Iso.eq_comp_inv e).mp hu.symm).symm.trans (Category.id_comp _)

end HodgeAtoms.Stack
