module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.iso_contraction_compare
public section
open CategoryTheory
universe u v
namespace HodgeAtoms
theorem iso_contraction_four_squares {C : Type u} [Category.{v} C]
    {X Y P Q A B U V : C} (a : X ≅ P) (b : Y ≅ Q) (d : P ≅ Q)
    (s0 : X ≅ A) (qmap : A ≅ B) (t : Y ≅ B) (src : A ≅ U) (dst : B ≅ V)
    (i : P ⟶ U) (j : Q ⟶ V) (v : U ⟶ V)
    (hsource : a.inv ≫ s0.hom ≫ src.hom = i)
    (htarget : b.inv ≫ t.hom ≫ dst.hom = j)
    (hquotient : src.hom ≫ v = qmap.hom ≫ dst.hom)
    (hdetEval : i ≫ v = d.hom ≫ j) :
    a ≪≫ d ≪≫ b.symm = (s0 ≪≫ qmap) ≪≫ t.symm := by
  refine iso_contraction_compare a b d (s0 ≪≫ qmap) t dst j ?_ htarget
  simp only [Iso.trans_hom, Category.assoc]
  rw [← hquotient, ← Category.assoc s0.hom src.hom v,
    ← Category.assoc a.inv (s0.hom ≫ src.hom) v, hsource, hdetEval]
end HodgeAtoms
