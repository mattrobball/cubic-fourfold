module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_pushout
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_square_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_square_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_square_pair

public section
open AlgebraicGeometry CategoryTheory Limits Opposite HodgeAtoms.Stack
open scoped AlgebraicGeometry
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Over a field, points of the two affine normal cones over a common test scheme lift together to a point of the product normal cone with the given evaluations on conormal sections. -/
theorem bigJFixed_cone_spectrum {U V W P Q R S : Scheme.{0}} [IsAffine S] (field : IsField Γ(S, ⊤))
    (i : U ⟶ P) (j : V ⟶ Q) (k : W ⟶ R)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion j]
    [AlgebraicGeometry.IsClosedImmersion k]
    (h : IsAffineOpen (⊤ : P.Opens)) (s : IsAffineOpen (⊤ : Q.Opens))
    (t : IsAffineOpen (⊤ : R.Opens))
    (l : R ⟶ P) (r : R ⟶ Q) (a : P ⟶ S) (b : Q ⟶ S) (p : W ⟶ U) (q : W ⟶ V)
    (e : k ≫ l = p ≫ i) (e' : k ≫ r = q ≫ j)
    (sq : IsPullback l r a b) (sq' : IsPullback p q (i ≫ a) (j ≫ b)) (T : Over W)
    (c : (Over.map p).obj T ⟶ Over.mk i.normalConeToBase)
    (d : (Over.map q).obj T ⟶ Over.mk j.normalConeToBase) :
    ∃ z : T ⟶ Over.mk k.normalConeToBase,
      (∀ w : Γ(i.conormal.obj, ⊤), normalConeSectionValue i ((Over.map p).obj T) c w =
        normalConeSectionValue k T z
          (Scheme.Modules.Hom.app (conormalSquareMap e) ⊤ (p.pullbackSections i.conormal.obj ⊤ w))) ∧
      (∀ w : Γ(j.conormal.obj, ⊤), normalConeSectionValue j ((Over.map q).obj T) d w =
        normalConeSectionValue k T z
          (Scheme.Modules.Hom.app (conormalSquareMap e') ⊤ (q.pullbackSections j.conormal.obj ⊤ w))) := by
  have eq := bigJFixed_cone_square_ideal i j k h s t l r a b p q e e' sq sq'
  dsimp only at eq
  have hl : i.ker.ideal ⟨⊤,h⟩ ≤ (k.ker.ideal ⟨⊤,t⟩).comap l.appTop.hom :=
    Ideal.map_le_iff_le_comap.mp (eq.symm ▸ le_sup_left)
  have hr : j.ker.ideal ⟨⊤,s⟩ ≤ (k.ker.ideal ⟨⊤,t⟩).comap r.appTop.hom :=
    Ideal.map_le_iff_le_comap.mp (eq.symm ▸ le_sup_right)
  obtain ⟨f,hf,hc⟩ := bigJFixed_cone_point i h _ c
  obtain ⟨g,hg,hd⟩ := bigJFixed_cone_point j s _ d
  obtain ⟨φ,hφ,hψ,hz⟩ := bigJFixed_cone_square_pair field i j k h s t l r a b p q e e'
    sq sq' T hl hr eq f g hf hg
  obtain ⟨z,he⟩ := bigJFixed_cone_lift k t T φ hz
  exact ⟨z, bigJFixed_cone_square_value i k h t l p e T c z hl f φ hφ hc he,
    bigJFixed_cone_square_value j k s t r q e' T d z hr g φ hψ hd he⟩

end HodgeAtoms
