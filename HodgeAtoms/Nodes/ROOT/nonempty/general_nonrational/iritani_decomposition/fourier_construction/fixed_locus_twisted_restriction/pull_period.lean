module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_lift
public import Mathlib.GroupTheory.OrderOfElement

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A periodic lift stays periodic after arbitrary change of base.
Both projections are needed when the base map is not a monomorphism. -/
theorem bigJFixed_pull_period {S Y : Scheme.{0}} {f : Y ⟶ S}
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{0}} (A : TargetPresheafAction f G)
    {U V : Over S} {n : ℕ} (F : MarkedMapObject f U.hom n)
    (s : V ⟶ U) (g : G.obj (op U)) (e : F.of.obj.curve ≅ F.of.obj.curve)
    (ht : IsOfFinOrder (End.of e.hom.hom))
    (he : e.hom.hom ≫ F.of.obj.map = F.of.obj.map ≫ (A.act U g).hom) :
    let ξ := (markedMapPull f n s).obj F
    ∃ d : ξ.of.obj.curve ≅ ξ.of.obj.curve, IsOfFinOrder (End.of d.hom.hom) ∧
      d.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act V (G.map s.op g)).hom := by
  intro ξ
  obtain ⟨d,hd,hm⟩ := bigJFixed_pull_lift A F s g e he
  refine ⟨d,?_,hm⟩
  let p := pullback.fst F.of.obj.curve.toBase s.left
  let q := pullback.snd F.of.obj.curve.toBase s.left
  have hq : d.hom.hom ≫ q = q := d.hom.hom_comp_toBase
  have pow (r : ℕ) : (End.of d.hom.hom ^ r).asHom ≫ p =
      p ≫ (End.of e.hom.hom ^ r).asHom ∧ (End.of d.hom.hom ^ r).asHom ≫ q = q := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,pow_succ,End.mul_asHom,End.mul_asHom,Category.assoc,ih.1,
        ← Category.assoc,hd,Category.assoc,Category.assoc,ih.2,hq]
      exact ⟨rfl,rfl⟩
  obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,End.ext ?_⟩
  apply (IsPullback.of_hasPullback F.of.obj.curve.toBase s.left).hom_ext
  · exact (pow k).1.trans (by rw [he,End.one_asHom,End.one_asHom,Category.comp_id,Category.id_comp])
  · exact (pow k).2.trans (Category.id_comp q).symm
end HodgeAtoms
