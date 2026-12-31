module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.«def».chow.stack_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_match
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.stack_points.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- Stable maps glued from pieces of classes `β₁` and `β₂` have the class `β₁ + β₂`. -/
theorem OneNodeCutGluing.class_add {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver S₀}
    {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}
    (G : OneNodeCutGluing Y i₁ i₂ e x y g) (T : Scheme.{0}) [Nonempty T]
    (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩) : β₁ + β₂ = β := by
  have hb : ((stableMapFamily Y k β).obj ((Pseudofunctor.CoGrothendieck.map g.left).obj ⟨T, z⟩)).base.left = T :=
    stableMapFamily_base _
  have : Nonempty (((Pseudofunctor.CoGrothendieck.map g.left ⋙ stableMapFamily Y k β).obj ⟨T, z⟩).base.left) :=
    ‹Nonempty T›.map (eqToHom hb.symm)
  exact (G.glue ⟨T, z⟩).class_add (stableMapFamily_degree x ⟨T, z⟩) (stableMapFamily_degree y ⟨T, z⟩)
    (stableMapFamily_degree g ⟨T, z⟩)

/-- **The cuts cover the separating nodes.** Every separating node over an algebraically closed field lies on the
image of a cut stack whose two moduli stacks have points. -/
theorem TrrSeparatingAmbient.exists_cut_point {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {s : ℕ}
    {e : ∀ I : Finset (Fin s),
      OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3)}
    {hM : IsSeparatedDMFiniteType M(Y,(s + 3),β)} (A : TrrSeparatingAmbient Y β s e hM) :
    let j := cmp(A.σ,A.ambient.inc;A.S,A.ambient.total)
    let Z := StackOver.twoFibreProduct A.ambient.toTotal j
    let f := StackOver.twoFibreProductFst A.ambient.toTotal j
    ∀ (_ : ∀ T : Scheme.{0}, at(f.left,T).Faithful ∧ at(f.left,T).Full) (K : Type) [Field K] [IsAlgClosed K]
      (z : Z.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      ∃ (δ : H₂(Y)) (I : Finset (Fin s)), Nonempty (StackPoints M(Y,(I.card + 2),δ).X) ∧
        Nonempty (StackPoints M(Y,(Iᶜ.card + 3),(β - δ)).X) ∧
        ∀ (C : OneNodeCut Y δ (β - δ) β (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I))
          (u : StackOver.Hom (StackOver.twoFibreProduct C.test C.ι) Z),
          C.glue.IsNode A.pres (u.left.vcomp f.left) →
            ∃ q, Nonempty (at(u.left,(Spec (.of K))).obj q ≅ z) := by
  intro j Z f hf K _ _ z
  obtain ⟨k, τ, ⟨i⟩⟩ := exists_schemeOverStack_hom z
  let P := schemeOverStack (Over.mk k)
  let ν : StackOver.Hom P ⟨A.pres.U, A.pres.π.vcomp M(Y,(s + 3),β).toBase⟩ :=
    (show P.toOver ⟶ StackOver.toOver _ from τ ≫ f)
  let w : StackOver.Hom P A.S :=
    (show P.toOver ⟶ A.S.toOver from τ ≫ StackOver.twoFibreProductSnd A.ambient.toTotal j)
  obtain ⟨c⟩ := nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian A.ambient.toTotal j)
  obtain ⟨I, δ₁, δ₂, x, y, g, G, hG⟩ := (A.separating K k ν).1 ⟨w,
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) τ.left
        (StackOver.twoFibreProductSnd A.ambient.toTotal j).left j.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) τ.left c.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) τ.left f.left A.ambient.toTotal.left).symm⟩⟩
  let o : P.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩ := ⟨⟨𝟙 _⟩⟩
  obtain rfl : δ₂ = β - δ₁ := eq_sub_of_add_eq' (G.class_add (Spec (.of K)) o)
  have hK : IsSpecOfField (Spec (.of K)) := ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩
  refine ⟨δ₁, I, ⟨StackPoints.mk ⟨_, hK, at(x.left,(Spec (.of K))).obj o⟩⟩,
    ⟨StackPoints.mk ⟨_, hK, at(y.left,(Spec (.of K))).obj o⟩⟩, fun C u h => ?_⟩
  obtain ⟨q, ⟨i₁⟩⟩ := C.exists_point_of_gluing h hG (Spec (.of K)) o
  obtain ⟨_, _⟩ := hf (Spec (.of K))
  exact ⟨q, ⟨at(f.left,(Spec (.of K))).preimageIso i₁ ≪≫ i⟩⟩

end HodgeAtoms
