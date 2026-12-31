module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In a square over a scheme stack, two pairs of section pairs whose maps of algebraic spaces
have the same composite paste to section pairs which differ by the 2-cell of the square. -/
theorem etaleCompositeSectionPair_eq_of_schemeStack_base
    {X Z P : StackInGroupoids.{u}} {S : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S)) (z : StackInGroupoids.Hom Z (schemeStack S))
    (p : StackInGroupoids.Hom P X) (q : StackInGroupoids.Hom P Z)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford (schemeStack S))
    (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P)
    (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (p.vcomp f) (q.vcomp z))
    (V' : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (sf : (sectionPairPresheaf f V' hS hX).obj (op U))
    (sa : (sectionPairPresheaf z V' hS hZ).obj (op V))
    (tp : (sectionPairPresheaf p U hX hP).obj (op W))
    (sq : (sectionPairPresheaf q V hZ hP).obj (op W))
    (h : tp.1 ≫ sf.1 = sq.1 ≫ sa.1) :
    etaleCompositeSectionPair f p hS hX hP V' U W sf tp =
      ⟨(etaleCompositeSectionPair z q hS hZ hP V' V W sa sq).1,
        (etaleCompositeSectionPair z q hS hZ hP V' V W sa sq).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v γ.symm⟩ := by
  have h1 : (etaleCompositeSectionPair f p hS hX hP V' U W sf tp).1 =
      (etaleCompositeSectionPair z q hS hZ hP V' V W sa sq).1 := by
    rw [etaleCompositeSectionPair_fst, etaleCompositeSectionPair_fst]
    exact h
  have iso_eq : ∀ {Wp : SchPseudofunctor.{u}}
      {m1 n1 : Wp.StrongTrans (schemeStack S).toSchPseudofunctor}
      (i j : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Wp) (G := (schemeStack S).toSchPseudofunctor)) m1 n1), i = j := by
    intro Wp m1 n1 i j
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro b
    ext x
    exact Discrete.hom_eq
  refine Sigma.ext h1 ?_
  generalize etaleCompositeSectionPair f p hS hX hP V' U W sf tp = k₁ at h1 ⊢
  generalize etaleCompositeSectionPair z q hS hZ hP V' V W sa sq = k₂ at h1 ⊢
  obtain ⟨φ₁, i₁⟩ := k₁
  obtain ⟨φ₂, i₂⟩ := k₂
  dsimp only at h1 ⊢
  subst h1
  exact heq_of_eq (iso_eq _ _)

end HodgeAtoms.Stack
