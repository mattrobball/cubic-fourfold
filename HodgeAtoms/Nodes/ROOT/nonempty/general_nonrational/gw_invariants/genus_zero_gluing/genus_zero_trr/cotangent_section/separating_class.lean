module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.separating_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.section_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.two_nodes

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The point of the universal curve is a node that separates the first mark from the next two marks. -/
local notation "Sep(" Y "," s "," e "," β "," V "," k "," ν ")" =>
  ∃ (I : Finset (Fin s)) (δ₁ δ₂ : H₂(Y))
    (x : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(I.card + 2),δ₁))
    (y : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(Iᶜ.card + 3),δ₂))
    (g : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(s + 3),β))
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g),
    G.IsNode V ν

/-- **The first cotangent class of the stable maps to projective space.** On the smooth stack of stable maps to a
projective space, the first Chern class of the cotangent line at the first mark is represented by the nodes that
separate the first mark from the next two marks. -/
theorem firstCotangent_eq_push_separatingNodes (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hP : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) S₀))) {s : ℕ} (d : H₂(A))
    (e : ∀ I : Finset (Fin s), OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (el : ∀ (I : Finset (Fin s)) (t : Fin (I.card + 1)),
      e I (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
        (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) : Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ (I : Finset (Fin s)) (t : Fin (Iᶜ.card + 2)),
      e I (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
        (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
          Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    (hA : IsSeparatedDMFiniteType M(A,(s + 3),d)) (W : StableMapMarkedCotangentPresentation A (s + 3) d hA.1)
    (ρ : StackOver.Hom U(W,M(A,(s + 3),d)) M(A,(s + 3),d)) (hρ : ρ.left = W.π)
    {S : StackOver S₀} (hS : IsSeparatedDMFiniteType S) {b : ℤ} (dA : SmoothAlgebraicStackOfDimension M(A,(s + 3),d) b)
    (dS : SmoothAlgebraicStackOfDimension S (b - 1)) (i : StackOver.Hom S U(W,M(A,(s + 3),d)))
    (hi : IsStackRegularClosedImmersionOfCodimension 2 i.left)
    (sep : ∀ (K : Type) [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S₀)
      (μ : StackOver.Hom (schemeOverStack (Over.mk k)) U(W,M(A,(s + 3),d))),
      (∃ w : StackOver.Hom (schemeOverStack (Over.mk k)) S,
        Cell((schemeOverStack (Over.mk k)),U(W,M(A,(s + 3),d)); w.left.vcomp i.left, μ.left)) ↔
          Sep(A,s,e,d,W,k,μ.left))
    (hp : IsProperMorphismDMStacks hS hA cmp(i,ρ;S,M(A,(s + 3),d))) (zA : rationalChowGroup M(A,(s + 3),d).X b)
    (fA : IsFundamentalRationalClass M(A,(s + 3),d) hA b zA) (zS : rationalChowGroup S.X (b - 1))
    (fS : IsFundamentalRationalClass S hS (b - 1) zS) :
    firstChernChowOperation M(A,(s + 3),d) hA (stableMapPsiPowerCotangentModule A (s + 3) d hA.1
        (chosenStableMapMarkedCotangentPresentation A (s + 3) d hA.1) 0) b zA =
      chowProperPushforward ℂ (b - 1) hS hA _ hp zS := by
  obtain ⟨R,hR,hone⟩ := exists_two_node_locus A m hP d hA dA
  obtain ⟨hc,hs⟩ := separatingNodes_closedImmersion_off_two_nodes A m hP d e el er hA W ρ hρ hS dA dS i hi sep hp R hone
  obtain ⟨E,u,hE,⟨l⟩,hu⟩ := exists_crossSection hA.1
    (chosenStableMapMarkedCotangentPresentation A (s + 3) d hA.1)
  refine firstChern_eq_push_of_section hA hS dA dS _ hp E hE u _ l R hR hc ?_ zA fA zS fS
  exact fun T x => (hs T x).trans (hu T _).symm

end HodgeAtoms
