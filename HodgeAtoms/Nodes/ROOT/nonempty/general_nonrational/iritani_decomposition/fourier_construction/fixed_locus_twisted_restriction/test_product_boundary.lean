module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_domain_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_product_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_domain_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_domain_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prescribed_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_ground
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prescribed_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_transitivity
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

/-- On one test stack over a product of two smooth bases the shifted
domain term is the sum of the two component terms, compatibly with the
transitivity arrows and the shifted absolute boundary maps. -/
theorem bigJFixed_test_product_boundary {a b : ℤ} {Q : StackInGroupoids.{0}}
    {A B D : StackOver (Spec (CommRingCat.of ℂ))}
    (hQ : IsDeligneMumford Q)
    (hA : SmoothAlgebraicStackOfDimension A a) (hB : SmoothAlgebraicStackOfDimension B b)
    (hD : SmoothAlgebraicStackOfDimension D (a+b))
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : St Q ⟶ St A.X) (q : St Q ⟶ St B.X) (k : St Q ⟶ St D.X)
    (e : 𝟙 _ ≫ p ≅ k ≫ u.left) (f : 𝟙 _ ≫ q ≅ k ≫ v.left)
    (P : RelativeDmCotangentPresentation p) (Q' : RelativeDmCotangentPresentation q)
    (L : RelativeDmCotangentPresentation k)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (F : RelativeDmCotangentPresentation (p ≫ A.toBase))
    (G : RelativeDmCotangentPresentation (q ≫ B.toBase))
    (H : RelativeDmCotangentPresentation (k ≫ D.toBase))
    (T : StackCotangentTransitivityForComposite p A.toBase hQ hA.1 hS P F)
    (U : StackCotangentTransitivityForComposite q B.toBase hQ hB.1 hS Q' G)
    (V : StackCotangentTransitivityForComposite k D.toBase hQ hD.1 hS L H)
    (hF : F.base = schemeStackSmoothAtlas _) (hG : G.base = schemeStackSmoothAtlas _)
    (_hH : H.base = schemeStackSmoothAtlas _)
    (e₀ : 𝟙 _ ≫ (p ≫ A.toBase) ≅ (k ≫ D.toBase) ≫ 𝟙 _)
    (f₀ : 𝟙 _ ≫ (q ≫ B.toBase) ≅ (k ≫ D.toBase) ≫ 𝟙 _) :
    ∃ j : T.pullback⟦(1 : ℤ)⟧ ⊞ U.pullback⟦(1 : ℤ)⟧ ≅ V.pullback⟦(1 : ℤ)⟧,
      biprod.map T.transitivity U.transitivity ≫ j.hom =
        biprod.desc (bigJFixed_loop_map hQ hA.1 hD.1 u.left e P L)
          (bigJFixed_loop_map hQ hB.1 hD.1 v.left f Q' L) ≫ V.transitivity ∧
      j.hom ≫ V.middle = biprod.desc
        (T.middle ≫ (bigJFixed_loop_map hQ hS hS (𝟙 _) e₀ F H)⟦(1 : ℤ)⟧')
        (U.middle ≫ (bigJFixed_loop_map hQ hS hS (𝟙 _) f₀ G H)⟦(1 : ℤ)⟧') := by
  obtain ⟨W,hW,x,y,m,δ,xy,a₁,a₂,c,⟨θ,β,hθ⟩,⟨θ',β',hθ'⟩⟩ :=
    bigJFixed_test_product_cells hQ u v uv p q k e f
  have base {A : StackOver (Spec (CommRingCat.of ℂ))} (p : St Q ⟶ St A.X)
      (x : St W.X ⟶ St Q) (u : StackOver.Hom D A)
      (a : x ≫ p ≅ m.left ≫ u.left) : x ≫ (p ≫ A.toBase) = W.toBase := by
    have h : x ≫ (p ≫ A.toBase) = m.left ≫ (u.left ≫ A.toBase) :=
      hom_schemeStack_eq_of_iso (X := W.X)
        ((Bicategory.associator x p A.toBase).symm ≪≫ Bicategory.whiskerRightIso a A.toBase ≪≫
          Bicategory.associator _ _ _)
    exact h.trans ((congrArg (fun t => m.left.vcomp t) (Over.w u)).trans (Over.w m))
  let X : StackOver (Spec (CommRingCat.of ℂ)) := ⟨Q,p ≫ A.toBase⟩
  let Y : StackOver (Spec (CommRingCat.of ℂ)) := ⟨Q,q ≫ B.toBase⟩
  let x₀ : StackOver.Hom W X := Over.homMk x (base p x u a₁)
  let y₀ : StackOver.Hom W Y := Over.homMk y (base q y v a₂)
  let p₀ : StackOver.Hom X A := Over.homMk p rfl
  let q₀ : StackOver.Hom Y B := Over.homMk q rfl
  let R := RelativeDmCotangentPresentation.ofSmoothAtlas (f := m.left) hW hD.1 L.base
  obtain ⟨J,hJ,⟨Z⟩⟩ := bigJFixed_evaluation_transitivity hW hD.1 hS m.left D.toBase L.base
  obtain ⟨cx,cy,a₀,b₀,j,hj,hj',tx,ty⟩ := bigJFixed_product_boundary hW (X := X) (Y := Y) hQ hQ hA hB hD
    x₀ y₀ xy u v uv p₀ q₀ m a₁ a₂ P Q' R hS F G J T U Z hF hG hJ
  obtain ⟨ch,c₀,l,th,hl,hl'⟩ := bigJFixed_prescribed_boundary D.toBase hW hQ hD.1 hS hD.2.1 δ Z V hJ c
  obtain ⟨i,hi,hi₀⟩ := bigJFixed_test_ground hQ hW hA.1 hD.1 x δ u.left p m.left k
    a₁ c e θ β hθ P R L hS a₀ c₀ e₀ F J H
  obtain ⟨i',hi',hi₀'⟩ := bigJFixed_test_ground hQ hW hB.1 hD.1 y δ v.left q m.left k
    a₂ c f θ' β' hθ' Q' R L hS b₀ c₀ f₀ G J H
  have := dmStackDerivedPullback_additive δ hW hQ
  exact @bigJFixed_test_boundary _ _ _ _ _ _ _ _ (dmStackDerivedPullback x hQ hW) (dmStackDerivedPullback y hQ hW)
    (dmStackDerivedPullback δ hW hQ) cx tx cy ty ch th ‹_› i i'
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bigJFixed_transitivity_distinguished T)
    (bigJFixed_transitivity_distinguished U) V.transitivity V.middle Z.transitivity Z.middle
    _ _ _ _ _ _ _ _ _ _ j l hj hj' hl hl' hi hi' hi₀ hi₀'

end HodgeAtoms.Stack

