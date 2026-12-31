module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_dense
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_scalar
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option quotPrecheck false
variable (k : Type u) [Field k]
local notation "σ" => ULift (Fin 1)
local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k σ
local notation "BT" => quotientStackOver (T).X (Over.mk (𝟙 S))
local notation "BG" => quotientSlice (T).X (Over.mk (𝟙 S))
local notation "sp" => (splitTorusOverSpecIso k σ).symm
local notation "wt" => Finsupp.single (⟨0⟩ : σ)

local notation "M" => Pseudofunctor.CoGrothendieck.map
local notation "P" => stackFiniteLocallyFree_pullback
variable (F : FppfSliceStack (Spec (CommRingCat.of k)))

set_option backward.isDefEq.respectTransparency false in
/-- Descent of a specified weight along a covering section, including
the untwisted descent when the exponent is zero. -/
theorem bigJFixed_weight_descent {A B₀ C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom A B₀) (q : StackInGroupoids.Hom A C)
    (j : StackInGroupoids.Hom B₀ A)
    (r : StackInGroupoids.Hom B₀ (schemeStack S))
    (t : StackInGroupoids.Hom (schemeStack S) C)
    (secIso : (show B₀.toSchPseudofunctor ⟶ B₀.toSchPseudofunctor from j.vcomp p) ≅
      Pseudofunctor.StrongTrans.id _)
    (baseIso : (show B₀.toSchPseudofunctor ⟶ C.toSchPseudofunctor from j.vcomp q) ≅ r.vcomp t)
    (hc : (inducedFunctor (M j).obj).IsCoverDense
      ((Pseudofunctor.CoGrothendieck.forget A.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology))
    (L : StackFiniteLocallyFreeModule A) (N : ℤ → StackFiniteLocallyFreeModule C)
    (n : ℤ) (hN : ∀ z, ∀ s : z.base, ((N n).pullback z).rank s = 1)
    (units : ∀ x, let z := (M q).obj ((M j).obj x)
      ∀ a : z ⟶ z, ∀ ha : a.base = 𝟙 _, ∃ u : Γ(z.base, ⊤)ˣ,
        bigJFixed_scalar_action (N 1) a ha u.val ∧
        ∀ m, bigJFixed_scalar_action (N m) a ha (u ^ m).val)
    (hn : ∀ x, let w := (M j).obj x
      ∀ (a : w ⟶ w) (ha : a.base = 𝟙 w.base), (M p).map a = 𝟙 _ →
        ∀ u : Γ(w.base, ⊤)ˣ, bigJFixed_scalar_action (N 1) ((M q).map a) ha u.val →
          bigJFixed_scalar_action L a ha (u ^ n).val) :
    let B := P j L
    (n = 0 → Nonempty (L.carrier ≅ (P p B).carrier)) ∧
    Nonempty (L.carrier ≅ (stackFiniteLocallyFree_tensor (P p B) (P q (N n))).carrier) := by
  intro B
  obtain ⟨⟨v⟩, ⟨w⟩⟩ := bigJFixed_section_iso (j := j) (p := p) (q := q)
    r t secIso baseIso B (N n) hN
  have hB (x) (a : (M j).obj x ⟶ (M j).obj x) (ha : a.base = 𝟙 _)
      (hp : (M p).map a = 𝟙 _) : bigJFixed_scalar_action (P p B) a ha 1 := by
    apply bigJFixed_pull_scalar
    suffices ∀ b : (M p).obj ((M j).obj x) ⟶ (M p).obj ((M j).obj x),
        ∀ hb : b.base = 𝟙 _, b = 𝟙 _ → bigJFixed_scalar_action B b hb 1 from this _ ha hp
    intro b hb he
    subst b
    unfold bigJFixed_scalar_action
    rw [Scheme.Modules.globalSectionsSmul_one, Category.comp_id]
  constructor
  · intro hn0
    apply bigJFixed_section_descent p j secIso hc L (P p B) v
    intro x a ha hp
    obtain ⟨u, hu, -⟩ := units x ((M q).map a) ha
    refine ⟨1, ?_, hB x a ha hp⟩
    simpa only [hn0, zpow_zero, Units.val_one] using hn x a ha hp u hu
  · apply bigJFixed_section_descent p j secIso hc L _ w
    intro x a ha hp
    obtain ⟨u, hu, hu'⟩ := units x ((M q).map a) ha
    exact ⟨_, hn x a ha hp u hu, bigJFixed_twist_scalar _ _ a ha _ (hB x a ha hp)
      (bigJFixed_pull_scalar q (N n) a ha _ (hu' n))⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
/-- A product with the classifying stack of the one-dimensional torus
has only ordinary lines twisted by characters. -/
theorem bigJFixed_product_line {X Y : StackOver S} (hF : IsSeparatedDMFiniteType X)
    [ConnectedSpace (StackPoints X.X)]
    (p : StackInGroupoids.Hom Y.X X.X) (q : StackInGroupoids.Hom Y.X (BT).X)
    (prod : IsTwoCartesian p q X.toBase (BT).toBase)
    (t : StackInGroupoids.Hom (schemeStack S) (BT).X)
    (j : StackInGroupoids.Hom X.X Y.X)
    (ht : ∀ (U : Scheme.{u}) (x : U ⟶ S),
      ∃ e : (sliceExtensionTotalComparison BG).obj
        ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
      ∃ h, (totalProj BG).map e.hom = eqToHom h)
    (secIso : (show X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from j.vcomp p) ≅ Pseudofunctor.StrongTrans.id _)
    (baseIso : (show X.X.toSchPseudofunctor ⟶ (BT).X.toSchPseudofunctor from j.vcomp q) ≅ X.toBase.vcomp t)
    (sq : IsTwoCartesian X.toBase j t q)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ z, ∀ t : z.base, (L.pullback z).rank t = 1) :
    ∃ (B : StackFiniteLocallyFreeModule X.X) (χ : ULift.{u} (Fin 1) →₀ ℤ),
      (∀ z, ∀ t : z.base, (B.pullback z).rank t = 1) ∧
      (χ = 0 → Nonempty (L.carrier ≅ (P p B).carrier)) ∧
      Nonempty (L.carrier ≅ (stackFiniteLocallyFree_tensor (P p B)
        (P q (torusCharacterLine sp χ))).carrier) := by
  let B := P j L
  let N := fun n : ℤ => torusCharacterLine sp (wt n)
  have hN (n : ℤ) : ∀ z, ∀ s : z.base, ((N n).pullback z).rank s = 1 :=
    fun z s => torusCharacterLine_rank (wt n) z s
  let z := fun x => (M q).obj ((M j).obj x)
  have units (x : X.X.toSchPseudofunctor.CoGrothendieck) :
      (∀ a : z x ⟶ z x, ∀ ha : a.base = 𝟙 _, ∃ u : Γ((z x).base, ⊤)ˣ,
        bigJFixed_scalar_action (N 1) a ha u.val ∧
        ∀ n, bigJFixed_scalar_action (N n) a ha (u ^ n).val) ∧
      ∀ u : Γ((z x).base, ⊤)ˣ, ∃! a : z x ⟶ z x, ∃ ha : a.base = 𝟙 _,
        bigJFixed_scalar_action (N 1) a ha u.val := by
    obtain ⟨b, e, he⟩ := bigJFixed_section_mark k (j := j) (q := q) X.toBase t baseIso ht x
    exact bigJFixed_BT_units k (z x) b e he
  obtain ⟨n, hn⟩ := bigJFixed_quotient_weight prod
    (X := X) hF.2.2 j (N 1) (hN 1) L hL (fun x => (units x).2)
  let : Smooth (T).X.hom := splitTorus_smooth 1
  obtain ⟨hs, hu⟩ := trivialTorsorMap_isRepresentableWith T t ht
  have hc := bigJFixed_cover_dense (A := Y) j hF.1
    (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap sq) hs)
    (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap sq) hu)
  obtain ⟨zero, twist⟩ := bigJFixed_weight_descent k p q j
    X.toBase t secIso baseIso hc L N n
    (hN n) (fun x => (units x).1) hn
  exact ⟨B, wt n, stackFiniteLocallyFree_pullback_rank j L 1 hL,
    fun h => zero (Finsupp.single_eq_zero.mp h), twist⟩

/-- Every line over a connected fixed component with trivial torus
action is the character twist of an ordinary line. At weight zero
the original line is pulled back from the component. -/
theorem bigJFixed_line_decomposition (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    [instConn : ConnectedSpace (StackPoints (StackOver.ofSlice F.val F.property.1 F.property.2).X)] {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) desc)
    (L : StackFiniteLocallyFreeModule (stackActionQuotient T F (trivialCoherentAction (yonedaGrp.obj T) F.val)).X)
    (hL : ∀ z, ∀ t : z.base, (L.pullback z).rank t = 1) :
    let p := (trivialActionQuotientProjection T F desc hd).left
    let q := (stackActionQuotientForget T F (trivialCoherentAction (yonedaGrp.obj T) F.val)).left
    ∃ (B : StackFiniteLocallyFreeModule (StackOver.ofSlice F.val F.property.1 F.property.2).X) (χ : ULift.{u} (Fin 1) →₀ ℤ),
      (∀ z, ∀ t : z.base, (B.pullback z).rank t = 1) ∧
      (χ = 0 → Nonempty (L.carrier ≅ (P p B).carrier)) ∧
      Nonempty (L.carrier ≅ (stackFiniteLocallyFree_tensor (P p B)
        (P q (torusCharacterLine sp χ))).carrier) := by
  intro p q
  obtain ⟨t, j, ht, ⟨secIso⟩, ⟨baseIso⟩, sq⟩ := bigJFixed_trivial_section T F hd
  exact bigJFixed_product_line k (X := StackOver.ofSlice F.val F.property.1 F.property.2)
    (Y := stackActionQuotient T F (trivialCoherentAction (yonedaGrp.obj T) F.val))
    hF p q (trivialActionQuotientSquare T F hd) t j ht secIso baseIso sq L hL

end HodgeAtoms
