module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_pushout
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

public section
open AlgebraicGeometry CategoryTheory Limits Opposite HodgeAtoms.Stack
open scoped AlgebraicGeometry
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Graded points over two affine factors can be paired over the prescribed point of the product. -/
theorem bigJFixed_cone_square_pair {U V W P Q R S : Scheme.{0}} [IsAffine S] (field : IsField Γ(S, ⊤))
    (i : U ⟶ P) (j : V ⟶ Q) (k : W ⟶ R)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion j]
    [AlgebraicGeometry.IsClosedImmersion k]
    (h : IsAffineOpen (⊤ : P.Opens)) (s : IsAffineOpen (⊤ : Q.Opens))
    (t : IsAffineOpen (⊤ : R.Opens))
    (l : R ⟶ P) (r : R ⟶ Q) (a : P ⟶ S) (b : Q ⟶ S) (p : W ⟶ U) (q : W ⟶ V)
    (e : k ≫ l = p ≫ i) (e' : k ≫ r = q ≫ j)
    (sq : IsPullback l r a b) (sq' : IsPullback p q (i ≫ a) (j ≫ b)) (T : Over W) :
    let I := i.ker.ideal ⟨⊤,h⟩
    let J := j.ker.ideal ⟨⊤,s⟩
    let L := k.ker.ideal ⟨⊤,t⟩
    ∀ (hl : I ≤ L.comap l.appTop.hom) (hr : J ≤ L.comap r.appTop.hom),
    L = I.map l.appTop.hom ⊔ J.map r.appTop.hom →
    ∀ (f : I.AssociatedGraded →+* Γ(T.left, ⊤)) (g : J.AssociatedGraded →+* Γ(T.left, ⊤)),
    (∀ x, f (algebraMap Γ(P, ⊤) _ x) = (((Over.map p).obj T).hom ≫ i).appTop x) →
    (∀ y, g (algebraMap Γ(Q, ⊤) _ y) = (((Over.map q).obj T).hom ≫ j).appTop y) →
    ∃ φ : L.AssociatedGraded →+* Γ(T.left, ⊤),
      φ.comp (Ideal.AssociatedGraded.map l.appTop.hom hl) = f ∧
      φ.comp (Ideal.AssociatedGraded.map r.appTop.hom hr) = g ∧
      ∀ x, φ (algebraMap Γ(R, ⊤) _ x) = (T.hom ≫ k).appTop x := by
  intro I J L hl hr hL f g hf hg
  letI : Field Γ(S, ⊤) := field.toField
  haveI : IsAffine ((⊤ : P.Opens) : Scheme.{0}) := h
  haveI : IsAffine ((⊤ : Q.Opens) : Scheme.{0}) := s
  haveI : IsAffine P := IsAffine.of_isIso P.topIso.inv
  haveI : IsAffine Q := IsAffine.of_isIso Q.topIso.inv
  have hsq : IsPushout (CommRingCat.ofHom a.appTop.hom) (CommRingCat.ofHom b.appTop.hom)
      (CommRingCat.ofHom l.appTop.hom) (CommRingCat.ofHom r.appTop.hom) := by
    simpa using isPushout_appTop_of_isPullback sq
  have hf' : ∀ x, f (algebraMap Γ(P, ⊤) _ x) = (T.hom ≫ k).appTop.hom (l.appTop.hom x) := by
    intro x
    rw [hf x]
    have hcomp : (((Over.map p).obj T).hom ≫ i) = (T.hom ≫ k) ≫ l := by
      calc (((Over.map p).obj T).hom ≫ i) = T.hom ≫ p ≫ i := by
            rw [Over.map_obj_hom, Category.assoc]
        _ = T.hom ≫ k ≫ l := by rw [← e]
        _ = (T.hom ≫ k) ≫ l := (Category.assoc _ _ _).symm
    rw [hcomp, Scheme.Hom.comp_appTop]
    rfl
  have hg' : ∀ y, g (algebraMap Γ(Q, ⊤) _ y) = (T.hom ≫ k).appTop.hom (r.appTop.hom y) := by
    intro y
    rw [hg y]
    have hcomp : (((Over.map q).obj T).hom ≫ j) = (T.hom ≫ k) ≫ r := by
      calc (((Over.map q).obj T).hom ≫ j) = T.hom ≫ q ≫ j := by
            rw [Over.map_obj_hom, Category.assoc]
        _ = T.hom ≫ k ≫ r := by rw [← e']
        _ = (T.hom ≫ k) ≫ r := (Category.assoc _ _ _).symm
    rw [hcomp, Scheme.Hom.comp_appTop]
    rfl
  obtain ⟨φ, hφf, hφg, hφz⟩ := bigJFixed_graded_pushout a.appTop.hom b.appTop.hom
    l.appTop.hom r.appTop.hom hsq I J L hL hl hr (T.hom ≫ k).appTop.hom f g hf' hg'
  refine ⟨φ, hφf, hφg, ?_⟩
  intro x
  have hx := RingHom.congr_fun hφz x
  exact hx

end HodgeAtoms
