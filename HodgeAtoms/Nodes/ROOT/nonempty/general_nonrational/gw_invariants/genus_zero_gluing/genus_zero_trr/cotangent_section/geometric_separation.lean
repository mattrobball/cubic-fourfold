module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.separating_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.glued_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.mark_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.glued_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.vanishing_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.separating_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.node_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_puncture
open CategoryTheory.Pseudofunctor (CoGrothendieck)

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

local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x

/-- On a geometric stable map with at most one singular point, a node separating the first mark from the second and third exists exactly when the normalized pole at the first mark vanishes at the third. -/
theorem separatingNode_iff_normalPole (A : SmoothProjectiveComplexVariety) (m : ℕ)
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
    (hp : IsProperMorphismDMStacks hS hA cmp(i,ρ;S,M(A,(s + 3),d)))
    (K : Type) [Field K] [IsAlgClosed K]
    (x : M(A,(s + 3),d).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (hone : ∀ p q : (stableMapCurve A (s + 3) d).obj (CoGrothendieck.mk (Spec (.of K)) x),
      p ∉ (stableMapCurveBase (CoGrothendieck.mk (Spec (.of K)) x)).smoothLocus →
      q ∉ (stableMapCurveBase (CoGrothendieck.mk (Spec (.of K)) x)).smoothLocus → p = q) :
    let v := cmp(i,ρ;S,M(A,(s + 3),d))
    (∃ y : S.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
      Nonempty (val(v.left,Spec (.of K),y) ≅ x)) ↔
      crossVanishing (stableMapPointedFamily (Y := A) (β := d) (CoGrothendieck.mk (Spec (.of K)) x)) := by
  refine (separatingNode_lift_iff e W ρ hρ i sep K x).trans ?_
  let T := Spec (.of K)
  let z := CoGrothendieck.mk T x
  let P := stableMapPointedFamily (Y := A) (β := d) z
  constructor
  · rintro ⟨k, I, a, b, l, r, g, G, ⟨θ⟩⟩
    let o : (schemeOverStack (Over.mk k)).X.toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
    let t : Fin (I.card + 1) := 0
    let u : Fin (Iᶜ.card + 2) := 0
    let v := (0 : Fin (Iᶜ.card + 1)).succ
    have hv := G.crossVanishing ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩
      ⟨u.succ, Fin.succ_ne_zero u⟩ ⟨v.succ, Fin.succ_ne_zero v⟩
      (el I t) (er I u) (by rw [er]; simp [v]) (CoGrothendieck.mk T o)
    let f := (CoGrothendieck.ι M(A,(s+3),d).X.toSchPseudofunctor T).map θ.inv
    exact crossVanishing_baseChange (P := stableMapPointedFamily ((CoGrothendieck.map g.left).obj
      (CoGrothendieck.mk T o))) (Q := P) (stableMapCurve_isPullback f)
        (fun j => stableMapCurveMark_natural j f) hv
  · intro hv
    have pre := crossVanishing_not_preconnected P (stableMapPointedFamily_genusZero z) hv
    have hn : ∃ p, p ∉ P.toBase.smoothLocus := by
      by_contra! h
      obtain ⟨hc, hd⟩ := qrrPuncturedConnected P 0
      have hall := hc.closure
      rw [hd] at hall
      exact (pre (IsLocalRing.closedPoint K) (E := Set.univ) (fun p _ => h p)
        hall (Set.mem_univ _)).1 (Set.mem_univ _)
    obtain ⟨p,hp'⟩ := hn
    let D := (stableMapFamily A (s+3) d).obj z
    let C := D.fiber.of.obj.curve
    have hD : D.base.left = T := stableMapFamily_base z
    have sm (q : C.total) : q ∈ P.toBase.smoothLocus ↔ q ∈ C.toBase.smoothLocus :=
      mem_smoothLocus_comp_iso C.toBase (eqToHom hD) q
    have marks (o : D.base.left) (j : Fin (s+3)) :
        P.marking j ((eqToHom hD) o) = C.marking j o := by
      change (eqToHom hD ≫ eqToHom hD.symm ≫ C.marking j) o = _
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    obtain ⟨I, L, R, gl, hL, hR⟩ := exists_separating_split_of_family e el er D hD
      (degreeStableMapProperty_stable x.1.fiber.property) p (fun h => hp' ((sm p).mpr h))
      (fun q h => hone q p (fun h' => h ((sm q).mp h')) hp') (by
        intro o E hs he h0
        rw [← marks] at h0
        rw [← marks, ← marks]
        exact pre _ (fun q h => (sm q).mpr (hs h)) he h0)
    obtain ⟨k, a, b, l, r, g, G, h⟩ := exists_gluing_of_glued (Y := A) (β := d) x hL hR gl
    exact ⟨k, I, a, b, l, r, g, G, h⟩

end HodgeAtoms
