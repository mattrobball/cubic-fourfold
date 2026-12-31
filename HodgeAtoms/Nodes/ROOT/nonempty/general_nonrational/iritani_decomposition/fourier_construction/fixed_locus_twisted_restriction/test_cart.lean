module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_normalize
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.space_pullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
set_option backward.isDefEq.respectTransparency false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- The curve of a test of the node atlas carries a Cartesian comparison
and identifications of its section and the image of that section. -/
theorem bigJFixed_test_cart {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) {X D : Scheme.{0}} (a : X ⟶ A.locus)
    (d : D ⟶ A.chart.curve) (s : D ⟶ X) (δ : X ⟶ D)
    (hd : IsPullback d s A.chart.family ((a ≫ A.inclusion) ≫ A.chart.family))
    (hδ : δ ≫ s = 𝟙 _) (he : δ ≫ d = a ≫ A.inclusion) :
    let w : St[schemeStack X] ⟶ St[A.total.X] := (sm(a;X,A.locus) ≫ (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes)) ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)
    let v : St[schemeStack D] ⟶ St[A.total.X] := sm(d;D,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)
    ∃ (_ : sm(δ;X,D) ≫ sm(s;D,X) ≅ 𝟙 _) (_ : sm(δ;X,D) ≫ v ≅ w)
      (l : St[schemeStack X] ⟶ St[A.base.X])
      (χ : v ≫ (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅ sm(s;D,X) ≫ l),
      IsTwoCartesianWithCell (F := A.total.X) (X := A.base.X) (F' := schemeStack D)
        (X' := schemeStack X) A.family.left l v sm(s;D,X) χ := by
  intro w v
  have aux {E F G H : StackInGroupoids.{0}} {e : St[E] ⟶ St[F]} {f : St[E] ⟶ St[G]}
      {g : St[F] ⟶ St[H]} {h : St[G] ⟶ St[H]} (k : IsTwoCartesian e f g h) :
      ∃ c : e ≫ g ≅ f ≫ h, IsTwoCartesianWithCell (F := F) (X := H) (F' := E) (X' := G) g h e f c := by
    obtain ⟨⟨b₁, b₂, b₃, P, j, m, β, b⟩, hP, hj, hm⟩ := k
    change P = E.toSchPseudofunctor at hP
    subst hP
    cases eq_of_heq (show HEq j e from hj)
    cases eq_of_heq (show HEq m f from hm)
    exact ⟨β,IsTwoCartesianWithCell.of_square ⟨b₁,b₂,b₃,_,e,f,β,b⟩ rfl HEq.rfl HEq.rfl HEq.rfl⟩
  obtain ⟨c,hc⟩ := aux (show IsTwoCartesian (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) (schemeStackMap A.chart.family)
      (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase) from ⟨A.chart.cartesian.square, A.chart.cartesian.apex_eq,
      A.chart.cartesian.fst_heq, A.chart.cartesian.snd_heq⟩)
  let r := (a ≫ A.inclusion) ≫ A.chart.family
  let b : sm(d;D,A.chart.curve) ≫ sm(A.chart.family;A.chart.curve,A.chart.base) ≅ sm(s;D,X) ≫ sm(r;X,A.chart.base) := eqToIso (by
    change (schemeStackMap d).vcomp (schemeStackMap A.chart.family) = (schemeStackMap s).vcomp (schemeStackMap r)
    rw [← schemeStackMap_comp_eq,← schemeStackMap_comp_eq,hd.w])
  have hp : IsPullback (AlgSpace.ofScheme.map s) (AlgSpace.ofScheme.map d)
      (AlgSpace.ofScheme.map r) (AlgSpace.ofScheme.map A.chart.family) := by
    apply IsPullback.of_map (ObjectProperty.ι (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{0}))
    · rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,hd.w]
    · exact hd.flip.map yoneda
  have hb : IsTwoCartesianWithCell sm(A.chart.family;A.chart.curve,A.chart.base) sm(r;X,A.chart.base) sm(d;D,A.chart.curve) sm(s;D,X) b :=
    traceKernel_twoCartesian_of_pullback hp _ _ (Iso.refl _) (Iso.refl _) b
  obtain ⟨_,h,_⟩ := bigJFixed_test_paste hc hb
  let q : sm(δ;X,D) ≫ sm(s;D,X) ≅ 𝟙 _ := eqToIso (by
    change (schemeStackMap δ).vcomp (schemeStackMap s) = _
    rw [← schemeStackMap_comp_eq,hδ,schemeStackMap_id_eq]; rfl)
  have η : Nonempty (sm(δ;X,D) ≫ v ≅ w) := by
    let e := (nonempty_iso_of_isTwoCartesian A.nodeSquare).some
    have E : sm(δ;X,D) ≫ sm(d;D,A.chart.curve) = sm(a;X,A.locus) ≫ sm(A.inclusion;A.locus,A.chart.curve) := by
      change (schemeStackMap δ).vcomp (schemeStackMap d) = (schemeStackMap a).vcomp (schemeStackMap A.inclusion)
      rw [← schemeStackMap_comp_eq,← schemeStackMap_comp_eq,he]
    exact ⟨(α_ sm(δ;X,D) sm(d;D,A.chart.curve) (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)).symm ≪≫ (eqToIso E ▷ᵢ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)) ≪≫
      (α_ sm(a;X,A.locus) sm(A.inclusion;A.locus,A.chart.curve) (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)) ≪≫ (sm(a;X,A.locus) ◁ᵢ e.symm) ≪≫
      (α_ sm(a;X,A.locus) (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)).symm⟩
  exact ⟨q,η.some,_,_,h⟩
end HodgeAtoms.Stack
