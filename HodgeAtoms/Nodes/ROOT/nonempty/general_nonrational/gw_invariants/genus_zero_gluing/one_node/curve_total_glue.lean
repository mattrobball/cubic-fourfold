module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.is_sheaf

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- A map from a piece of a sheaf that agrees over a cover with the local maps agrees with the glued map. -/
theorem curveTotal_piece {T T' : Scheme.{u}} (t : T ⟶ T') {ι : Type u} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (cover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T) {A A' B : SchemePresheaf.{u}} {π : A ⟶ yoneda.obj T}
    {π' : A' ⟶ yoneda.obj T'} {ρ : B ⟶ yoneda.obj T} (hA' : Presheaf.IsSheaf Scheme.fppfTopology A') {l : B ⟶ A}
    {m : B ⟶ A'} (hl : l ≫ π = ρ) (hm : m ≫ π' = ρ ≫ yoneda.map t) {θ : A ⟶ A'} (hθ : θ ≫ π' = π ≫ yoneda.map t)
    {Φ : ∀ i, pullback π (yoneda.map (f i)) ⟶ A'} (hΦ : ∀ i, pullback.fst π (yoneda.map (f i)) ≫ θ = Φ i)
    (h : ∀ i, ∀ p : pullback ρ (yoneda.map (f i)) ⟶ pullback π (yoneda.map (f i)),
      p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ l → p ≫ pullback.snd _ _ = pullback.snd _ _ →
      p ≫ Φ i = pullback.fst _ _ ≫ m) : l ≫ θ = m := by
  refine curveTotal_eq_of_local t f cover hA' ρ π' (by rw [Category.assoc, hθ, ← Category.assoc, hl]) hm
    (fun i => ?_)
  have c : (pullback.fst ρ (yoneda.map (f i)) ≫ l) ≫ π = pullback.snd ρ (yoneda.map (f i)) ≫ yoneda.map (f i) := by
    rw [Category.assoc, hl, pullback.condition]
  have e : pullback.lift _ _ c ≫ pullback.fst π (yoneda.map (f i)) = pullback.fst ρ (yoneda.map (f i)) ≫ l :=
    pullback.lift_fst _ _ c
  rw [← h i (pullback.lift _ _ c) e (pullback.lift_snd _ _ c), ← hΦ i, ← Category.assoc, ← Category.assoc, e]

/-- Maps of sheaves over a map of schemes, with given restrictions to two pieces, exist and are unique if this holds
over every scheme that maps to a member of a cover. -/
theorem curveTotal_existsUnique_of_cover {T T' : Scheme.{u}} (t : T ⟶ T') {ι : Type u} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T) (cover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T) {A A' B C : SchemePresheaf.{u}}
    {π : A ⟶ yoneda.obj T} {π' : A' ⟶ yoneda.obj T'} {ρ : B ⟶ yoneda.obj T} {σ : C ⟶ yoneda.obj T}
    (hA' : Presheaf.IsSheaf Scheme.fppfTopology A') {l : B ⟶ A} {r : C ⟶ A} {m : B ⟶ A'} {n : C ⟶ A'}
    (hl : l ≫ π = ρ) (hr : r ≫ π = σ) (hm : m ≫ π' = ρ ≫ yoneda.map t) (hn : n ≫ π' = σ ≫ yoneda.map t)
    (loc : ∀ (W : Scheme.{u}) (w : W ⟶ T) (i : ι) (g : W ⟶ U i), g ≫ f i = w →
      ∃! Φ : pullback π (yoneda.map w) ⟶ pullback π' (yoneda.map t),
        Φ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yoneda.map w ∧
        (∀ p : pullback ρ (yoneda.map w) ⟶ pullback π (yoneda.map w), p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ l →
          p ≫ pullback.snd _ _ = pullback.snd _ _ → p ≫ Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m) ∧
        ∀ p : pullback σ (yoneda.map w) ⟶ pullback π (yoneda.map w), p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r →
          p ≫ pullback.snd _ _ = pullback.snd _ _ → p ≫ Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ n) :
    ∃! θ : A ⟶ A', θ ≫ π' = π ≫ yoneda.map t ∧ l ≫ θ = m ∧ r ≫ θ = n := by
  have hT : ∀ S : Scheme.{u}, Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj S) := fun S =>
    (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S))
  choose Φ hΦ using fun i => (loc (U i) (f i) i (𝟙 _) (Category.id_comp _)).exists
  obtain ⟨θ₀, ⟨hθ₀, hθf⟩, uθ⟩ := sheafHomGlue f cover (isSheaf_pullback _ _ _ hA' (hT T) (hT T')) π
    (pullback.snd π' (yoneda.map t)) Φ (fun i => (hΦ i).1)
    (fun V q i k g h hg hh => by
      refine (loc V q i g hg).unique ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
      · rw [Category.assoc, (hΦ i).1, ← Category.assoc, pullback.lift_snd, Category.assoc, ← yoneda.map_comp, hg]
      · exact curveTotal_restrict hg hl (hΦ i).2.1 _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      · exact curveTotal_restrict hg hr (hΦ i).2.2 _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      · rw [Category.assoc, (hΦ k).1, ← Category.assoc, pullback.lift_snd, Category.assoc, ← yoneda.map_comp, hh]
      · exact curveTotal_restrict hh hl (hΦ k).2.1 _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      · exact curveTotal_restrict hh hr (hΦ k).2.2 _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  have over : (θ₀ ≫ pullback.fst _ _) ≫ π' = π ≫ yoneda.map t := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hθ₀]
  have hθ' : ∀ i, pullback.fst π (yoneda.map (f i)) ≫ θ₀ ≫ pullback.fst _ _ = Φ i ≫ pullback.fst _ _ := fun i => by
    rw [← Category.assoc, hθf i]
  refine ⟨θ₀ ≫ pullback.fst _ _, ⟨over, curveTotal_piece t f cover hA' hl hm over hθ' fun i => (hΦ i).2.1,
    curveTotal_piece t f cover hA' hr hn over hθ' fun i => (hΦ i).2.2⟩, fun θ' h' => ?_⟩
  have e : pullback.lift θ' π h'.1 = θ₀ := by
    refine uθ _ ⟨pullback.lift_snd _ _ _, fun i =>
      (loc _ _ i (𝟙 _) (Category.id_comp _)).unique ⟨?_, fun p hp _ => ?_, fun p hp _ => ?_⟩ (hΦ i)⟩
    · rw [Category.assoc, pullback.lift_snd, pullback.condition]
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hp, Category.assoc, h'.2.1]
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hp, Category.assoc, h'.2.2]
  rw [← e, pullback.lift_fst]

end HodgeAtoms
